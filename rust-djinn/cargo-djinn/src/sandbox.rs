//! The sandbox the proofs' Lean runs in during `verify` (and `status`): `lake build` elaborates the
//! implementer's Lean files, and elaboration runs code (tactics, elaborators, `#eval`), so that code
//! must not reach anything the verdict rests on.
//!
//! The sandbox is Landlock (Linux 5.13 and later, unprivileged, and usable inside another sandbox
//! such as bubblewrap): the whole file system readable, writable only where a step must write (the
//! proof project's `.lake/build` for a build, nothing for the axiom audit; and a private temporary
//! directory), no TCP (Landlock ABI 4), no abstract Unix sockets and no signals to processes outside
//! it (ABI 6), and nothing it starts outlives it: the command runs under a reaper (this binary,
//! `REAPER_ARG`), sandboxed too, that is its descendants' subreaper and kills whatever is left
//! once the command ends. The generated modules (the specification, the translated
//! code, the obligations' statements) are built first, before any implementer file is elaborated;
//! their outputs are fingerprinted (SHA-256) and must be unchanged, with no file added beside
//! them and nothing above the crate's namespace in the build directory, after the proofs' build
//! (`TrustedOutputs`).
//!
//! Without Landlock (an older kernel, or Landlock disabled) the step fails with an explanation
//! rather than run unconfined. On other systems (macOS) there is no sandbox: a warning says so
//! once, and the verdict holds only for proofs one trusts not to attack the verifier.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

#[cfg(target_os = "linux")]
mod landlock {
    use std::os::fd::{AsRawFd, FromRawFd, OwnedFd};
    use std::path::Path;

    const CREATE_RULESET_VERSION: u32 = 1;
    const RULE_PATH_BENEATH: u32 = 1;
    // filesystem rights, by ABI version
    const FS_EXECUTE: u64 = 1 << 0;
    const FS_WRITE_FILE: u64 = 1 << 1;
    const FS_READ_FILE: u64 = 1 << 2;
    const FS_READ_DIR: u64 = 1 << 3;
    const FS_ALL_V1: u64 = (1 << 13) - 1;
    const FS_REFER: u64 = 1 << 13; // ABI 2
    const FS_TRUNCATE: u64 = 1 << 14; // ABI 3
    const FS_IOCTL_DEV: u64 = 1 << 15; // ABI 5
    const NET_BIND_TCP: u64 = 1 << 0; // ABI 4
    const NET_CONNECT_TCP: u64 = 1 << 1;
    const SCOPE_ABSTRACT_UNIX_SOCKET: u64 = 1 << 0; // ABI 6
    const SCOPE_SIGNAL: u64 = 1 << 1;

    #[repr(C)]
    struct RulesetAttr {
        handled_access_fs: u64,
        handled_access_net: u64,
        scoped: u64,
    }

    #[repr(C, packed)]
    struct PathBeneathAttr {
        allowed_access: u64,
        parent_fd: i32,
    }

    /// The Landlock ABI version the kernel offers (0: none).
    pub fn abi() -> i64 {
        // SAFETY: the version query takes no attribute (null, size 0) and only returns a number
        let v = unsafe { libc::syscall(libc::SYS_landlock_create_ruleset, std::ptr::null::<RulesetAttr>(), 0usize, CREATE_RULESET_VERSION) };
        v.max(0)
    }

    /// A ruleset: everything readable and executable, `writable` writable (directories, or single
    /// files such as `/dev/null`), TCP and (ABI 6) abstract sockets and signals out of reach. Built in
    /// the parent; the child only enforces it (`enforce`).
    pub fn ruleset(writable: &[&Path]) -> Result<OwnedFd, String> {
        let abi = abi();
        if abi < 1 {
            return Err("Landlock is not available (Linux 5.13 or later with Landlock enabled in the kernel's `lsm=` list)".into());
        }
        let mut fs_all = FS_ALL_V1;
        if abi >= 2 {
            fs_all |= FS_REFER;
        }
        if abi >= 3 {
            fs_all |= FS_TRUNCATE;
        }
        if abi >= 5 {
            fs_all |= FS_IOCTL_DEV;
        }
        let attr = RulesetAttr {
            handled_access_fs: fs_all,
            handled_access_net: if abi >= 4 { NET_BIND_TCP | NET_CONNECT_TCP } else { 0 },
            scoped: if abi >= 6 { SCOPE_ABSTRACT_UNIX_SOCKET | SCOPE_SIGNAL } else { 0 },
        };
        let size = if abi >= 6 { 24usize } else if abi >= 4 { 16 } else { 8 };
        // SAFETY: `attr` outlives the call and `size` covers only fields the kernel's ABI knows
        let fd = unsafe { libc::syscall(libc::SYS_landlock_create_ruleset, &attr as *const RulesetAttr, size, 0u32) };
        if fd < 0 {
            return Err(format!("landlock_create_ruleset: {}", std::io::Error::last_os_error()));
        }
        // SAFETY: a fresh descriptor the kernel just returned, owned from here on
        let ruleset = unsafe { OwnedFd::from_raw_fd(fd as i32) };
        let add = |p: &Path, access: u64| -> Result<(), String> {
            use std::os::unix::fs::OpenOptionsExt;
            let f = std::fs::OpenOptions::new().read(true).custom_flags(libc::O_PATH | libc::O_CLOEXEC).open(p).map_err(|e| format!("{}: {e}", p.display()))?;
            // a file takes only the rights that apply to files
            let access = if f.metadata().map(|m| m.is_dir()).unwrap_or(false) { access } else { access & (FS_EXECUTE | FS_WRITE_FILE | FS_READ_FILE | FS_TRUNCATE | FS_IOCTL_DEV) & fs_all };
            let rule = PathBeneathAttr { allowed_access: access, parent_fd: f.as_raw_fd() };
            // SAFETY: `rule` and both descriptors outlive the call
            let r = unsafe { libc::syscall(libc::SYS_landlock_add_rule, ruleset.as_raw_fd(), RULE_PATH_BENEATH, &rule as *const PathBeneathAttr, 0u32) };
            if r < 0 {
                return Err(format!("landlock_add_rule {}: {}", p.display(), std::io::Error::last_os_error()));
            }
            Ok(())
        };
        add(Path::new("/"), FS_EXECUTE | FS_READ_FILE | FS_READ_DIR)?;
        for w in writable {
            add(w, fs_all)?;
        }
        Ok(ruleset)
    }

    /// In the child, between fork and exec: no new privileges, then the ruleset. Only system
    /// calls (async-signal-safe).
    pub fn enforce(ruleset: i32) -> std::io::Result<()> {
        // SAFETY: plain system calls on integers
        unsafe {
            if libc::prctl(libc::PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0) != 0 {
                return Err(std::io::Error::last_os_error());
            }
            if libc::syscall(libc::SYS_landlock_restrict_self, ruleset, 0u32) != 0 {
                return Err(std::io::Error::last_os_error());
            }
        }
        Ok(())
    }

    /// The reaper's own part: become the subreaper of our descendants, run `program`, and once it
    /// has ended kill every process left under us (re-parented here when orphaned, a daemon
    /// included). Its exit code, or 128 + the signal that ended it.
    pub fn reap(program: &str, args: &[String]) -> i32 {
        // SAFETY: a process attribute, no memory involved
        unsafe {
            libc::prctl(libc::PR_SET_CHILD_SUBREAPER, 1, 0, 0, 0);
        }
        let status = std::process::Command::new(program).args(args).status();
        let me = std::process::id();
        loop {
            let mut found = false;
            for e in std::fs::read_dir("/proc").into_iter().flatten().flatten() {
                let Some(pid) = e.file_name().to_str().and_then(|s| s.parse::<u32>().ok()) else { continue };
                let Ok(stat) = std::fs::read_to_string(format!("/proc/{pid}/stat")) else { continue };
                // `pid (comm) state ppid …`: comm may hold spaces and parentheses
                let ppid = stat.rsplit_once(')').and_then(|(_, r)| r.split_whitespace().nth(1)).and_then(|p| p.parse::<u32>().ok());
                if ppid == Some(me) {
                    found = true;
                    // SAFETY: a signal to, and a wait on, our own child
                    unsafe {
                        libc::kill(pid as i32, libc::SIGKILL);
                        libc::waitpid(pid as i32, std::ptr::null_mut(), 0);
                    }
                }
            }
            if !found {
                break;
            }
        }
        match status {
            Ok(s) => {
                use std::os::unix::process::ExitStatusExt;
                s.code().unwrap_or_else(|| 128 + s.signal().unwrap_or(0))
            }
            Err(e) => {
                eprintln!("sandbox: cannot run {program}: {e}");
                127
            }
        }
    }
}

/// The first argument that makes this binary the sandbox's reaper (`reaper_main`).
pub const REAPER_ARG: &str = "__djinn-sandbox-reaper";

/// `lake` in the proof project `proofs`, sandboxed: `writable` (directories, created if missing)
/// may be written, besides a private temporary directory under `tmp_parent` and Lake's
/// configuration cache `.lake/config`. That cache (the elaborated lakefile, which Lake runs) is
/// removed first: an earlier sandboxed run could write it, so each run elaborates the lakefile
/// (checked by `leancheck::check_lakefile`) afresh.
pub(crate) fn lake(proofs: &Path, writable: &[PathBuf], tmp_parent: &Path) -> Result<Command, String> {
    let exe = std::env::current_exe().map_err(|e| format!("the sandbox's reaper (this program): {e}"))?;
    let config = proofs.join(".lake").join("config");
    match fs::remove_dir_all(&config) {
        Err(e) if e.kind() != std::io::ErrorKind::NotFound => return Err(format!("{}: {e}", config.display())),
        _ => {}
    }
    let mut w = writable.to_vec();
    w.push(config);
    sandboxed(&exe, "lake", proofs, &w, tmp_parent)
}

/// `program`, run in `cwd` in the sandbox (see `lake`) under the reaper `reaper` (this binary, as
/// `reaper REAPER_ARG program ARGS…`: arguments added to the command go to `program`).
pub fn sandboxed(reaper: &Path, program: &str, cwd: &Path, writable: &[PathBuf], tmp_parent: &Path) -> Result<Command, String> {
    for w in writable {
        fs::create_dir_all(w).map_err(|e| format!("{}: {e}", w.display()))?;
    }
    #[cfg(not(target_os = "linux"))]
    let _ = reaper;
    #[cfg(target_os = "linux")]
    let mut cmd = {
        let mut c = Command::new(reaper);
        c.args([REAPER_ARG, program]);
        c
    };
    #[cfg(not(target_os = "linux"))]
    let mut cmd = Command::new(program);
    cmd.current_dir(cwd);
    #[cfg(target_os = "linux")]
    {
        use std::os::fd::AsRawFd;
        use std::os::unix::process::CommandExt;
        let tmp = tmp_parent.join("sandbox-tmp");
        let _ = fs::remove_dir_all(&tmp);
        fs::create_dir_all(&tmp).map_err(|e| format!("{}: {e}", tmp.display()))?;
        let mut w: Vec<&Path> = writable.iter().map(|p| p.as_path()).collect();
        w.push(&tmp);
        w.push(Path::new("/dev/null"));
        let ruleset = landlock::ruleset(&w).map_err(|e| format!("the Lean sandbox cannot be made: {e}; verify runs the proofs' Lean only under Landlock"))?;
        cmd.env("TMPDIR", &tmp);
        let fd = ruleset.as_raw_fd();
        // SAFETY: the closure makes only system calls (`landlock::enforce`); `ruleset` is moved
        // into it, so the descriptor stays open until the command is dropped
        unsafe {
            cmd.pre_exec(move || {
                let _keep = &ruleset;
                landlock::enforce(fd)
            });
        }
    }
    #[cfg(not(target_os = "linux"))]
    {
        let _ = tmp_parent;
        static WARNED: std::sync::Once = std::sync::Once::new();
        WARNED.call_once(|| eprintln!("warning: no Lean sandbox on this platform: `lake` runs the proofs' Lean unconfined (only Linux has one, through Landlock)"));
    }
    Ok(cmd)
}

/// The reaper (`cargo-djinn __djinn-sandbox-reaper PROGRAM ARGS…`, already inside the sandbox):
/// runs `PROGRAM ARGS…` and, once it ends, kills whatever it left running. Its exit code.
pub fn reaper_main(args: &[String]) -> i32 {
    let Some((program, rest)) = args.split_first() else {
        eprintln!("sandbox: no program to run");
        return 2;
    };
    #[cfg(target_os = "linux")]
    {
        landlock::reap(program, rest)
    }
    #[cfg(not(target_os = "linux"))]
    {
        match Command::new(program).args(rest).status() {
            Ok(s) => s.code().unwrap_or(1),
            Err(_) => 127,
        }
    }
}

/// The modules `root` imports within the namespace `ns`, transitively, `root` included: read
/// from the `import` lines heading each module's file under `proofs`. These are generated
/// files (Statements, Spec, Code, Vocab, Tables, Deps); a module of the closure whose file is
/// missing is an error.
pub(crate) fn import_closure(proofs: &Path, ns: &str, root: &str) -> Result<BTreeSet<String>, String> {
    let mut seen = BTreeSet::new();
    let mut todo = vec![root.to_string()];
    while let Some(m) = todo.pop() {
        if !seen.insert(m.clone()) {
            continue;
        }
        let file = proofs.join(format!("{}.lean", m.replace('.', "/")));
        let text = fs::read_to_string(&file).map_err(|e| format!("{}: {e}", file.display()))?;
        for l in text.lines() {
            let t = l.trim();
            if t.is_empty() || t.starts_with("--") || t == "module" {
                continue;
            }
            let words: Vec<&str> = t.split_whitespace().collect();
            let Some(k) = words.iter().position(|w| *w == "import") else { break };
            if !words[..k].iter().all(|w| matches!(*w, "public" | "private" | "meta")) {
                break;
            }
            for w in &words[k + 1..] {
                if *w == "all" {
                    continue;
                }
                if *w == ns || w.starts_with(&format!("{ns}.")) {
                    todo.push(w.to_string());
                }
            }
        }
    }
    Ok(seen)
}

/// The build outputs of the generated modules, fingerprinted right after they were built, before
/// any implementer file was elaborated.
pub(crate) struct TrustedOutputs {
    modules: BTreeSet<String>,
    files: BTreeMap<PathBuf, [u8; 32]>,
}

impl TrustedOutputs {
    /// Every file `lib/lean/<path>.*` and `ir/<path>.*` of each module in `build` (`.lake/build`).
    fn list(build: &Path, modules: &BTreeSet<String>) -> Vec<PathBuf> {
        let mut out = Vec::new();
        for m in modules {
            let rel = m.replace('.', "/");
            let (dir, base) = match rel.rsplit_once('/') {
                Some((d, b)) => (d.to_string(), b.to_string()),
                None => (String::new(), rel.clone()),
            };
            for top in ["lib/lean", "ir"] {
                for e in fs::read_dir(build.join(top).join(&dir)).into_iter().flatten().flatten() {
                    let n = e.file_name().to_string_lossy().into_owned();
                    if n.strip_prefix(&base).is_some_and(|r| r.starts_with('.')) {
                        out.push(e.path());
                    }
                }
            }
        }
        out.sort();
        out
    }

    pub(crate) fn take(build: &Path, modules: BTreeSet<String>) -> Result<TrustedOutputs, String> {
        let mut files = BTreeMap::new();
        for f in Self::list(build, &modules) {
            let bytes = fs::read(&f).map_err(|e| format!("{}: {e}", f.display()))?;
            files.insert(f, sha256(&bytes));
        }
        Ok(TrustedOutputs { modules, files })
    }

    /// The outputs are as fingerprinted (none changed, added or removed), and nothing in
    /// `lib/lean` lies outside the crate's namespace `ns` (a module there could stand in for one
    /// of the dependencies').
    pub(crate) fn check(&self, build: &Path, ns: &str) -> Result<(), String> {
        let now = Self::take(build, self.modules.clone())?;
        let mut bad: Vec<String> = Vec::new();
        for (f, h) in &now.files {
            match self.files.get(f) {
                None => bad.push(format!("added: {}", f.display())),
                Some(h0) if h0 != h => bad.push(format!("changed: {}", f.display())),
                _ => {}
            }
        }
        bad.extend(self.files.keys().filter(|f| !now.files.contains_key(*f)).map(|f| format!("removed: {}", f.display())));
        if !bad.is_empty() {
            return Err(format!("FAIL: the generated modules' build output changed while the proofs were built ({}); the proofs' Lean may not touch it", bad.join(", ")));
        }
        let mut stray = Vec::new();
        for e in fs::read_dir(build.join("lib").join("lean")).into_iter().flatten().flatten() {
            let n = e.file_name().to_string_lossy().into_owned();
            if !(n == ns || n.strip_prefix(ns).is_some_and(|r| r.starts_with('.'))) {
                stray.push(e.path().display().to_string());
            }
        }
        if !stray.is_empty() {
            return Err(format!("FAIL: the build output holds modules outside the namespace `{ns}`: {}", stray.join(", ")));
        }
        Ok(())
    }
}

/// SHA-256 (FIPS 180-4).
pub(crate) fn sha256(data: &[u8]) -> [u8; 32] {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
        0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
        0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
        0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3, 0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
    ];
    let mut h: [u32; 8] = [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19];
    let mut tail = data[data.len() - data.len() % 64..].to_vec();
    tail.push(0x80);
    while tail.len() % 64 != 56 {
        tail.push(0);
    }
    tail.extend_from_slice(&((data.len() as u64).wrapping_mul(8)).to_be_bytes());
    let blocks = data[..data.len() - data.len() % 64].chunks_exact(64).chain(tail.chunks_exact(64));
    for b in blocks {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([b[4 * i], b[4 * i + 1], b[4 * i + 2], b[4 * i + 3]]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
        }
        let [mut a, mut bb, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ (!e & g);
            let t1 = hh.wrapping_add(s1).wrapping_add(ch).wrapping_add(K[i]).wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & bb) ^ (a & c) ^ (bb & c);
            let t2 = s0.wrapping_add(maj);
            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = bb;
            bb = a;
            a = t1.wrapping_add(t2);
        }
        for (x, y) in h.iter_mut().zip([a, bb, c, d, e, f, g, hh]) {
            *x = x.wrapping_add(y);
        }
    }
    let mut out = [0u8; 32];
    for (i, x) in h.iter().enumerate() {
        out[4 * i..4 * i + 4].copy_from_slice(&x.to_be_bytes());
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn hex(b: &[u8]) -> String {
        b.iter().map(|x| format!("{x:02x}")).collect()
    }

    #[test]
    fn sha256_vectors() {
        assert_eq!(hex(&sha256(b"")), "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855");
        assert_eq!(hex(&sha256(b"abc")), "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
        assert_eq!(hex(&sha256(b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq")), "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1");
        assert_eq!(hex(&sha256(&[b'a'; 1000])), "41edece42d63e8d9bf515a9ba6932e1c20cbc9f5a5d134645adb5db1b9737ea3");
    }

    #[test]
    fn closure_and_outputs() {
        let d = std::env::temp_dir().join(format!("djinn-sandbox-{}", std::process::id()));
        let _ = fs::remove_dir_all(&d);
        fs::create_dir_all(d.join("NS/Code")).unwrap();
        fs::write(d.join("NS/Statements.lean"), "import NS.Spec\nimport NS.Code.Funs\n\ntheorem x : True := trivial\nimport NS.Proofs\n").unwrap();
        fs::write(d.join("NS/Spec.lean"), "-- c\nimport Aeneas\nimport NS.Code.Funs\n").unwrap();
        fs::write(d.join("NS/Code/Funs.lean"), "module\npublic import Aeneas\npublic import NS.Code.Types\n").unwrap();
        fs::write(d.join("NS/Code/Types.lean"), "module\npublic import Aeneas\n").unwrap();
        let c = import_closure(&d, "NS", "NS.Statements").unwrap();
        assert_eq!(c.iter().cloned().collect::<Vec<_>>(), ["NS.Code.Funs", "NS.Code.Types", "NS.Spec", "NS.Statements"]);
        let b = d.join("build");
        fs::create_dir_all(b.join("lib/lean/NS/Code")).unwrap();
        for f in ["NS/Spec.olean", "NS/Spec.trace", "NS/SpecX.olean", "NS/Proofs.olean", "NS/Code/Funs.olean", "NS.olean"] {
            fs::write(b.join("lib/lean").join(f), "o").unwrap();
        }
        let mods: BTreeSet<String> = ["NS.Spec", "NS.Code.Funs"].iter().map(|s| s.to_string()).collect();
        let t = TrustedOutputs::take(&b, mods).unwrap();
        assert_eq!(t.files.len(), 3);
        assert!(t.check(&b, "NS").is_ok());
        // an agent's module may change
        fs::write(b.join("lib/lean/NS/Proofs.olean"), "p").unwrap();
        assert!(t.check(&b, "NS").is_ok());
        fs::write(b.join("lib/lean/NS/Spec.olean.private"), "forged").unwrap();
        assert!(t.check(&b, "NS").unwrap_err().contains("added: "));
        fs::remove_file(b.join("lib/lean/NS/Spec.olean.private")).unwrap();
        fs::write(b.join("lib/lean/NS/Code/Funs.olean"), "forged").unwrap();
        assert!(t.check(&b, "NS").unwrap_err().contains("changed: "));
        fs::write(b.join("lib/lean/NS/Code/Funs.olean"), "o").unwrap();
        fs::create_dir_all(b.join("lib/lean/Aeneas")).unwrap();
        assert!(t.check(&b, "NS").unwrap_err().contains("outside the namespace"));
        let _ = fs::remove_dir_all(&d);
    }
}
