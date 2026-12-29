//! The sandbox the proofs' Lean runs in during `verify` (and `status`): `lake build` elaborates the
//! implementer's Lean files, and elaboration runs code (tactics, elaborators, `#eval`), so that code
//! must not reach anything the verdict rests on.
//!
//! The sandbox is Landlock and a seccomp filter (Linux 5.13 and later, unprivileged, usable inside
//! another sandbox such as bubblewrap). Files: readable only the system's directories (`/usr`,
//! `/etc`, `/proc`, ...), the Lean toolchain (`~/.elan`), git's configuration, the proof project,
//! its package cache and the Aeneas backend (`lean_reads`, `system_reads`): not the crate's sources,
//! its benchmark data or anything else in the home directory; writable only where a step must write
//! (the proof project's `.lake/build` and `.lake/config` for a build, `.lake/config` for the axiom
//! audit; and a private temporary directory). Network: no TCP connect or bind (Landlock ABI 4), and
//! no socket of any family but `AF_UNIX` (the seccomp filter: no UDP, so no DNS, no ICMP, raw,
//! packet or netlink sockets, no `io_uring`); Unix-domain sockets stay usable, abstract ones only
//! within the sandbox (ABI 6). No signals to processes outside it (ABI 6), and nothing it starts
//! outlives it: the command runs under a reaper (this binary,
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
    pub fn ruleset(readable: &[&Path], writable: &[&Path]) -> Result<OwnedFd, String> {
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
        for r in readable {
            // a directory the host lacks (`/lib32`, say) is simply not there to read
            if r.exists() {
                add(r, FS_EXECUTE | FS_READ_FILE | FS_READ_DIR)?;
            }
        }
        for w in writable {
            add(w, fs_all)?;
        }
        Ok(ruleset)
    }

    /// The seccomp filter (classic BPF): `socket` and `socketpair` only for `AF_UNIX`, no
    /// `io_uring` (whose operations open sockets past the filter), no x32 system calls, nothing
    /// for another architecture; everything else allowed. A refused call fails with `EACCES`.
    /// Landlock (ABI 4) refuses TCP; this refuses every other network socket: UDP (DNS),
    /// ICMP, raw and packet sockets, netlink.
    pub fn socket_filter() -> Vec<libc::sock_filter> {
        #[cfg(target_arch = "x86_64")]
        const ARCH: u32 = 0xc000_003e; // AUDIT_ARCH_X86_64
        #[cfg(target_arch = "aarch64")]
        const ARCH: u32 = 0xc000_00b7; // AUDIT_ARCH_AARCH64
        const LD_W_ABS: u16 = 0x20;
        const JEQ_K: u16 = 0x15;
        const JGE_K: u16 = 0x35;
        const RET_K: u16 = 0x06;
        const ALLOW: u32 = 0x7fff_0000;
        const KILL_PROCESS: u32 = 0x8000_0000;
        const ERRNO: u32 = 0x0005_0000 | libc::EACCES as u32;
        // `struct seccomp_data`: nr at 0, arch at 4, args[0] (low half, little-endian) at 16
        let f = |code: u16, jt: u8, jf: u8, k: u32| libc::sock_filter { code, jt, jf, k };
        vec![
            f(LD_W_ABS, 0, 0, 4),                                // 0: arch
            f(JEQ_K, 1, 0, ARCH),                                // 1
            f(RET_K, 0, 0, KILL_PROCESS),                        // 2: another architecture's calls
            f(LD_W_ABS, 0, 0, 0),                                // 3: nr
            f(JGE_K, 6, 0, 0x4000_0000),                         // 4: x32 -> 11
            f(JEQ_K, 5, 0, libc::SYS_io_uring_setup as u32),     // 5: -> 11
            f(JEQ_K, 2, 0, libc::SYS_socket as u32),             // 6: -> 9
            f(JEQ_K, 1, 0, libc::SYS_socketpair as u32),         // 7: -> 9
            f(RET_K, 0, 0, ALLOW),                               // 8
            f(LD_W_ABS, 0, 0, 16),                               // 9: the domain
            f(JEQ_K, 1, 0, libc::AF_UNIX as u32),                // 10: -> 12
            f(RET_K, 0, 0, ERRNO),                               // 11
            f(RET_K, 0, 0, ALLOW),                               // 12
        ]
    }

    /// In the child, between fork and exec: no new privileges, the seccomp filter `filter`, then
    /// the ruleset. Only system calls (async-signal-safe).
    pub fn enforce(ruleset: i32, filter: &libc::sock_fprog) -> std::io::Result<()> {
        const PR_SET_SECCOMP: libc::c_int = 22;
        const SECCOMP_MODE_FILTER: libc::c_ulong = 2;
        // SAFETY: plain system calls; `filter` points at a program that outlives the call
        unsafe {
            if libc::prctl(libc::PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0) != 0 {
                return Err(std::io::Error::last_os_error());
            }
            if libc::prctl(PR_SET_SECCOMP, SECCOMP_MODE_FILTER, filter as *const libc::sock_fprog) != 0 {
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
    sandboxed(&exe, "lake", proofs, &lean_reads(proofs), &w, tmp_parent)
}

/// What a Lean build of the project `proofs` reads besides the system: the project itself, its
/// package cache (`.lake/packages`, a link to the shared cache) and the Aeneas backend its
/// lakefile requires (and the Anneal backend's library), each as the real directories behind any link (and the links among their
/// packages), and git's configuration (Lake asks git about the packages).
fn lean_reads(proofs: &Path) -> Vec<PathBuf> {
    let mut out = vec![proofs.to_path_buf()];
    // the project's Lake directory and its build output may be links to another volume:
    // Landlock judges the real directory, so the real ones are named too
    let lake = proofs.join(".lake");
    for p in [lake.clone(), lake.join("build"), lake.join("config")] {
        out.extend(p.canonicalize().ok());
    }
    let mut roots = vec![proofs.join(".lake").join("packages")];
    if let Some(req) = fs::read_to_string(proofs.join("lakefile.lean")).ok().and_then(|t| {
        t.lines().find_map(|l| l.trim_start().strip_prefix("require aeneas from \"").and_then(|r| r.split('"').next()).map(|r| r.to_string()))
    }) {
        let backend = proofs.join(req);
        roots.push(backend.join(".lake").join("packages"));
        roots.push(backend);
    }
    // Anneal's library (`crate::anneal`): a link, checked by `leancheck::check_lakefile`
    roots.push(proofs.join(crate::anneal::LINK));
    for r in roots {
        let Ok(c) = r.canonicalize() else { continue };
        for e in fs::read_dir(&c).into_iter().flatten().flatten() {
            if e.file_type().is_ok_and(|t| t.is_symlink()) {
                out.extend(e.path().canonicalize().ok());
            }
        }
        out.push(c);
    }
    out
}

/// The system's directories and the toolchain, readable by every sandboxed program.
#[cfg(target_os = "linux")]
fn system_reads(reaper: &Path) -> Vec<PathBuf> {
    let mut out: Vec<PathBuf> = ["/usr", "/bin", "/sbin", "/lib", "/lib32", "/lib64", "/libx32", "/etc", "/proc", "/sys", "/dev", "/opt"].iter().map(PathBuf::from).collect();
    out.extend(reaper.canonicalize().ok());
    let home = std::env::var_os("HOME").map(PathBuf::from);
    let elan = std::env::var_os("ELAN_HOME").map(PathBuf::from).or_else(|| home.as_ref().map(|h| h.join(".elan")));
    out.extend(elan.and_then(|e| e.canonicalize().ok()));
    if let Some(h) = home {
        out.extend([h.join(".gitconfig"), h.join(".config").join("git")].into_iter().filter(|p| p.exists()));
    }
    out
}

/// `program`, run in `cwd` in the sandbox (see `lake`) under the reaper `reaper` (this binary, as
/// `reaper REAPER_ARG program ARGS…`: arguments added to the command go to `program`). It may
/// read the system's directories (`system_reads`) and `readable`, and write `writable`.
pub fn sandboxed(reaper: &Path, program: &str, cwd: &Path, readable: &[PathBuf], writable: &[PathBuf], tmp_parent: &Path) -> Result<Command, String> {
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
        let mut r = system_reads(reaper);
        r.extend(readable.iter().cloned());
        let r: Vec<&Path> = r.iter().map(|p| p.as_path()).collect();
        let ruleset = landlock::ruleset(&r, &w).map_err(|e| format!("the Lean sandbox cannot be made: {e}; verify runs the proofs' Lean only under Landlock"))?;
        cmd.env("TMPDIR", &tmp);
        let fd = ruleset.as_raw_fd();
        let filter = landlock::socket_filter();
        // SAFETY: the closure makes only system calls (`landlock::enforce`); `ruleset` and the
        // filter are moved into it, so the descriptor and the program stay alive until the
        // command is dropped
        unsafe {
            cmd.pre_exec(move || {
                let _keep = &ruleset;
                let prog = libc::sock_fprog { len: filter.len() as u16, filter: filter.as_ptr() as *mut libc::sock_filter };
                landlock::enforce(fd, &prog)
            });
        }
    }
    #[cfg(not(target_os = "linux"))]
    {
        let _ = (tmp_parent, readable);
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
            files.insert(f, djinn_syntax::sha256::sha256(&bytes));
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_linked_lake_directory_is_readable() {
        let d = std::env::temp_dir().join(format!("djinn-sandbox-lake-{}", std::process::id()));
        let _ = fs::remove_dir_all(&d);
        fs::create_dir_all(d.join("proofs")).unwrap();
        fs::create_dir_all(d.join("elsewhere/lake/build")).unwrap();
        std::os::unix::fs::symlink(d.join("elsewhere/lake"), d.join("proofs/.lake")).unwrap();
        let r = lean_reads(&d.join("proofs"));
        let real = d.join("elsewhere/lake").canonicalize().unwrap();
        assert!(r.contains(&real) && r.contains(&real.join("build")), "{r:?}");
        let _ = fs::remove_dir_all(&d);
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
