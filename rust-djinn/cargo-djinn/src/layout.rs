//! Layout-randomised paired measurement (`DJINN_LAYOUT_VARIANTS=K`).
//!
//! Where a function or a table lands in the binary moves a hot loop across cache lines, pages and the decoded-µop
//! cache's windows, and that alone can move a point's time by several percent (by 20% on some points). A fixed
//! layout can therefore be tuned for: code or data added, renamed or reordered only to move the code after it. With
//! K > 0 a paired measurement does not time one layout but K: the candidate and the yardstick are each linked K
//! times with the linker's input sections shuffled (`ld.lld --shuffle-sections=*=SEED`; every function and every
//! table is its own input section, as rustc emits them), one fresh random seed per variant and measurement (both
//! sides of a variant share it, so identical code gives identical binaries), and each variant is one paired job of
//! ⌈rounds / K⌉ rounds. The variants' rounds are pooled (`bench::pool`): per point and machine type the judge sees
//! rounds from K layouts, so the layout's own spread is part of the measurement's noise, and no fixed layout exists
//! to tune for.
//!
//! The relinks are cheap: the runner is built once by cargo as usual, with `-C linker=<slot>/runner/djinn-link`, a
//! script that runs `cargo djinn djinn-link ARGS` — the real linker (`cc`, rustc's own arguments: rust-lld through
//! `-fuse-ld=lld`), and with DJINN_LINK_KIT set, a copy of the link's inputs (rustc's temporary objects and the
//! crate's rlibs; the toolchain's own files stay where they are) and arguments in that directory, the link kit,
//! kept beside the runner. `relink` replays a kit with a seed.
//!
//! Each variant's paired job goes to the bench wrapper on its own, concurrently, with DJINN_BENCH_VARIANT=`i/K` in
//! its environment (a wrapper may run once-per-measurement work, such as checks, for variant 1 only). The
//! measurement records the seeds (`Measurement::layout`). DJINN_LAYOUT_SEEDS=`s1,s2,..` fixes the seeds (for
//! calibration: the same source linked under two seeds is an A/A' pair). Seed 0 is the unshuffled link.

use serde::{Deserialize, Serialize};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

pub const VARIANTS_ENV: &str = "DJINN_LAYOUT_VARIANTS";
pub const SEEDS_ENV: &str = "DJINN_LAYOUT_SEEDS";
/// calibration only: the candidate's seeds, when they are to differ from the yardstick's (an A/A' measurement of the
/// same code under two layouts)
pub const CAND_SEEDS_ENV: &str = "DJINN_LAYOUT_CAND_SEEDS";
pub const KIT_ENV: &str = "DJINN_LINK_KIT";
pub const VARIANT_ENV: &str = "DJINN_BENCH_VARIANT";
/// the linker `djinn-link` runs (default `cc`, what rustc runs on x86_64-unknown-linux-gnu)
pub const REAL_LINKER_ENV: &str = "DJINN_REAL_LINKER";
/// the most variants a measurement takes
pub const MAX_VARIANTS: usize = 16;

/// How a measurement's layouts were made.
#[derive(Serialize, Deserialize, Clone, Debug, Default, PartialEq)]
pub struct LayoutInfo {
    pub variants: usize,
    pub seeds: Vec<u64>,
    /// calibration only (DJINN_LAYOUT_CAND_SEEDS): the candidate's seeds where they differ from `seeds`
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub cand_seeds: Vec<u64>,
    pub rounds_per_variant: usize,
}

/// DJINN_LAYOUT_VARIANTS (0, the default: one layout, the link as cargo makes it). A malformed value is an error.
pub fn variants() -> Result<usize, String> {
    match std::env::var(VARIANTS_ENV) {
        Err(_) => Ok(0),
        Ok(v) if v.trim().is_empty() => Ok(0),
        Ok(v) => match v.trim().parse::<usize>() {
            Ok(k) if k <= MAX_VARIANTS => Ok(k),
            _ => Err(format!("{VARIANTS_ENV}={v:?}: a number of layouts from 0 to {MAX_VARIANTS}")),
        },
    }
}

/// `k` seeds: DJINN_LAYOUT_SEEDS (cycled when shorter), else fresh random ones (never 0).
pub fn seeds(k: usize) -> Result<Vec<u64>, String> {
    seeds_from(SEEDS_ENV, k)
}

/// The candidate's seeds: DJINN_LAYOUT_CAND_SEEDS when set (calibration), else `yard`'s.
pub fn cand_seeds(yard: &[u64]) -> Result<Vec<u64>, String> {
    match std::env::var(CAND_SEEDS_ENV) {
        Ok(v) if !v.trim().is_empty() => seeds_from(CAND_SEEDS_ENV, yard.len()),
        _ => Ok(yard.to_vec()),
    }
}

fn seeds_from(var: &str, k: usize) -> Result<Vec<u64>, String> {
    if let Ok(v) = std::env::var(var) {
        let given: Vec<u64> = v.split(',').map(|s| s.trim()).filter(|s| !s.is_empty()).map(|s| s.parse().map_err(|_| format!("{var}: {s:?} is not a seed"))).collect::<Result<_, _>>()?;
        if !given.is_empty() {
            return Ok((0..k).map(|i| given[i % given.len()]).collect());
        }
    }
    let mut b = vec![0u8; 8 * k];
    fs::File::open("/dev/urandom").and_then(|mut f| std::io::Read::read_exact(&mut f, &mut b)).map_err(|e| format!("/dev/urandom: {e}"))?;
    Ok(b.chunks(8).map(|c| (u64::from_le_bytes(c.try_into().unwrap()) >> 1).max(1)).collect())
}

/// The linker script a slot's runner builds use (`-C linker=`): this cargo-djinn as `djinn-link`.
pub fn linker_script(dir: &Path) -> Result<PathBuf, String> {
    let exe = std::env::current_exe().map_err(|e| format!("current_exe: {e}"))?;
    let p = dir.join("djinn-link");
    let text = format!("#!/bin/sh\n# written by cargo-djinn (layout variants): link, and keep the link's inputs when DJINN_LINK_KIT is set\nexec '{}' djinn-link \"$@\"\n", exe.display().to_string().replace('\'', "'\\''"));
    if fs::read_to_string(&p).ok().as_deref() != Some(text.as_str()) {
        fs::write(&p, &text).map_err(|e| format!("{}: {e}", p.display()))?;
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&p, fs::Permissions::from_mode(0o755)).map_err(|e| e.to_string())?;
    }
    Ok(p)
}

fn real_linker() -> String {
    std::env::var(REAL_LINKER_ENV).ok().filter(|s| !s.trim().is_empty()).unwrap_or_else(|| "cc".into())
}

/// A response file's arguments (`@file`), as rustc writes them for a cc-style linker: one per line, `\` escaping.
fn read_response(p: &Path) -> Result<Vec<String>, String> {
    let t = fs::read_to_string(p).map_err(|e| format!("{}: {e}", p.display()))?;
    Ok(t.lines()
        .map(|l| {
            let mut out = String::new();
            let mut it = l.chars();
            while let Some(c) = it.next() {
                if c == '\\' {
                    if let Some(n) = it.next() {
                        out.push(n);
                    }
                } else {
                    out.push(c);
                }
            }
            out
        })
        .collect())
}

fn expand(args: &[String]) -> Result<Vec<String>, String> {
    let mut out = Vec::new();
    for a in args {
        match a.strip_prefix('@') {
            Some(f) if Path::new(f).is_file() => out.extend(read_response(Path::new(f))?),
            _ => out.push(a.clone()),
        }
    }
    Ok(out)
}

fn sysroot() -> Option<PathBuf> {
    let rustc = std::env::var("RUSTC").unwrap_or_else(|_| "rustc".into());
    let o = Command::new(rustc).args(["--print", "sysroot"]).output().ok()?;
    o.status.success().then(|| PathBuf::from(String::from_utf8_lossy(&o.stdout).trim()))
}

pub fn file_hash(p: &Path) -> Result<String, String> {
    let b = fs::read(p).map_err(|e| format!("{}: {e}", p.display()))?;
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for x in b {
        h ^= x as u64;
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    Ok(format!("{h:016x}"))
}

/// What a kit holds: the link's arguments (`{KIT}` for the kit's directory), the output's hash.
#[derive(Serialize, Deserialize, Clone, Debug, Default, PartialEq)]
pub struct Kit {
    pub args: Vec<String>,
    pub output_hash: String,
}

/// Save the inputs and arguments of the link `args` (just run, successfully) in `kit`: every input file outside the
/// toolchain and the system is copied, `-o` is dropped.
/// Whether a link is one whose inputs make the kit: not a build script's, not a shared object's (proc macro).
pub fn keeps_kit(args: &[String]) -> bool {
    let out = args.iter().position(|a| a == "-o").and_then(|i| args.get(i + 1));
    let build_script = out.and_then(|o| Path::new(o).file_name()).is_some_and(|n| n.to_string_lossy().starts_with("build_script_"));
    !build_script && !args.iter().any(|a| a == "-shared")
}

/// Write the kit beside `kit` and move it into place, so a link that fails half way (or another link at the same
/// time) never leaves a partial kit.
pub fn save_kit(kit: &Path, args: &[String], cwd: &Path) -> Result<(), String> {
    let tmp = kit.with_file_name(format!("{}.tmp{}", kit.file_name().map(|n| n.to_string_lossy().into_owned()).unwrap_or_default(), std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    let r = save_kit_into(&tmp, args, cwd).and_then(|()| {
        let _ = fs::remove_dir_all(kit);
        fs::rename(&tmp, kit).map_err(|e| format!("{} -> {}: {e}", tmp.display(), kit.display()))
    });
    if r.is_err() {
        let _ = fs::remove_dir_all(&tmp);
    }
    r
}

fn save_kit_into(kit: &Path, args: &[String], cwd: &Path) -> Result<(), String> {
    let args = expand(args)?;
    let root = sysroot();
    fs::create_dir_all(kit.join("inputs")).map_err(|e| format!("{}: {e}", kit.display()))?;
    let mut out_args = Vec::new();
    let mut output = None;
    let mut i = 0;
    while i < args.len() {
        let a = &args[i];
        if a == "-o" && i + 1 < args.len() {
            output = Some(cwd.join(&args[i + 1]));
            i += 2;
            continue;
        }
        let p = cwd.join(a);
        let system = ["/usr/", "/lib/", "/lib64/", "/etc/"].iter().any(|s| p.starts_with(s)) || root.as_ref().is_some_and(|r| p.starts_with(r));
        if !a.starts_with('-') && p.is_file() && !system {
            let name = format!("{i}-{}", p.file_name().map(|n| n.to_string_lossy().into_owned()).unwrap_or_default());
            fs::copy(&p, kit.join("inputs").join(&name)).map_err(|e| format!("{}: {e}", p.display()))?;
            out_args.push(format!("{{KIT}}/inputs/{name}"));
        } else {
            out_args.push(a.clone());
        }
        i += 1;
    }
    let output = output.ok_or("the link names no output (-o)")?;
    let k = Kit { args: out_args, output_hash: file_hash(&output)? };
    fs::write(kit.join("kit.json"), serde_json::to_string_pretty(&k).map_err(|e| e.to_string())?).map_err(|e| e.to_string())
}

/// `cargo djinn djinn-link ARGS`: the real link, then the kit when DJINN_LINK_KIT names a directory.
pub fn link_main(args: &[String]) -> i32 {
    let st = match Command::new(real_linker()).args(args).status() {
        Ok(s) => s,
        Err(e) => {
            eprintln!("djinn-link: {}: {e}", real_linker());
            return 1;
        }
    };
    if !st.success() {
        return st.code().unwrap_or(1);
    }
    if let Some(kit) = std::env::var_os(KIT_ENV).filter(|v| !v.is_empty()) {
        let cwd = std::env::current_dir().unwrap_or_default();
        // the linker is set for every link of the build, and cargo links build scripts and proc macros
        // (in parallel) too: only the binary's own link is the kit
        if !keeps_kit(args) {
            return 0;
        }
        if let Err(e) = save_kit(Path::new(&kit), args, &cwd) {
            eprintln!("djinn-link: the link kit: {e}");
            return 1;
        }
    }
    0
}

pub fn read_kit(kit: &Path) -> Result<Kit, String> {
    let f = kit.join("kit.json");
    serde_json::from_str(&fs::read_to_string(&f).map_err(|e| format!("{}: {e}", f.display()))?).map_err(|e| format!("{}: {e}", f.display()))
}

/// Link the kit again into `out`, its input sections shuffled by `seed` (0: as linked first).
pub fn relink(kit: &Path, seed: u64, out: &Path) -> Result<(), String> {
    let k = read_kit(kit)?;
    let dir = kit.display().to_string();
    let mut args: Vec<String> = k.args.iter().map(|a| a.replace("{KIT}", &dir)).collect();
    if seed != 0 {
        args.push(format!("-Wl,--shuffle-sections=*={seed}"));
    }
    if let Some(p) = out.parent() {
        fs::create_dir_all(p).map_err(|e| format!("{}: {e}", p.display()))?;
    }
    let tmp = out.with_extension("tmp-link");
    args.push("-o".into());
    args.push(tmp.display().to_string());
    let o = Command::new(real_linker()).args(&args).current_dir(kit).output().map_err(|e| format!("{}: {e}", real_linker()))?;
    if !o.status.success() {
        return Err(format!("relinking {} (seed {seed}) failed: {}", kit.display(), String::from_utf8_lossy(&o.stderr).lines().take(20).collect::<Vec<_>>().join("\n")));
    }
    fs::rename(&tmp, out).map_err(|e| format!("{}: {e}", out.display()))
}

#[cfg(test)]
mod tests {
    #[test]
    fn only_the_binary_link_keeps_a_kit() {
        let v = |a: &[&str]| a.iter().map(|s| s.to_string()).collect::<Vec<_>>();
        assert!(keeps_kit(&v(&["-m64", "a.o", "-o", "/t/release/deps/djinn_bench_runner-1a2b", "-pie"])));
        assert!(!keeps_kit(&v(&["-m64", "a.o", "-o", "/t/release/build/serde_json-82b8/build_script_build-82b8"])));
        assert!(!keeps_kit(&v(&["-m64", "a.o", "-shared", "-o", "/t/release/deps/libserde_derive-1.so"])));
    }
    #[test]
    fn a_kit_is_moved_into_place_whole() {
        let d = std::env::temp_dir().join(format!("kit-move-{}", std::process::id()));
        let _ = fs::remove_dir_all(&d);
        fs::create_dir_all(&d).unwrap();
        fs::write(d.join("in.o"), b"obj").unwrap();
        fs::write(d.join("out"), b"bin").unwrap();
        let kit = d.join("linkkit");
        fs::create_dir_all(kit.join("stale")).unwrap();
        save_kit(&kit, &["in.o".into(), "-o".into(), "out".into()], &d).unwrap();
        assert!(!kit.join("stale").exists());
        assert!(read_kit(&kit).unwrap().args.iter().any(|a| a.starts_with("{KIT}/inputs/")));
        assert!(fs::read_dir(&d).unwrap().all(|e| !e.unwrap().file_name().to_string_lossy().contains(".tmp")));
        fs::remove_dir_all(&d).unwrap();
    }
    use super::*;
    #[test]
    fn response_files_unescape() {
        let d = std::env::temp_dir().join(format!("djinn-layout-rsp-{}", std::process::id()));
        fs::create_dir_all(&d).unwrap();
        let f = d.join("args");
        fs::write(&f, "-m64\n/tmp/a\\ b/x.o\n-Wl,--as-needed\nC:\\\\x\n").unwrap();
        assert_eq!(expand(&[format!("@{}", f.display()), "-o".into()]).unwrap(), vec!["-m64", "/tmp/a b/x.o", "-Wl,--as-needed", "C:\\x", "-o"]);
        let _ = fs::remove_dir_all(&d);
    }
    #[test]
    fn seeds_from_the_environment_or_random() {
        // (no environment changes in tests: random seeds only)
        let s = seeds(3).unwrap();
        assert_eq!(s.len(), 3);
        assert!(s.iter().all(|&x| x != 0));
    }
    /// A C program linked through a kit under two seeds: the same code, its functions at other addresses.
    #[test]
    fn a_kit_relinks_with_shuffled_sections() {
        // rustc's own lld, as rustc links: `-fuse-ld=lld -B <sysroot>/lib/rustlib/<host>/bin/gcc-ld`
        let Some(gccld) = sysroot().map(|r| r.join("lib/rustlib/x86_64-unknown-linux-gnu/bin/gcc-ld")).filter(|p| p.is_dir()) else { return };
        let b = format!("-B{}", gccld.display());
        let lld = Command::new("cc").args(["-fuse-ld=lld", &b, "-x", "c", "-", "-o", "/dev/null"]).stdin(std::process::Stdio::piped()).spawn().and_then(|mut c| {
            use std::io::Write;
            c.stdin.take().unwrap().write_all(b"int main(void){return 0;}")?;
            c.wait()
        });
        if !lld.map(|s| s.success()).unwrap_or(false) {
            eprintln!("no cc with lld here: skipped");
            return;
        }
        let d = std::env::temp_dir().join(format!("djinn-layout-kit-{}", std::process::id()));
        let _ = fs::remove_dir_all(&d);
        fs::create_dir_all(&d).unwrap();
        let mut src = String::new();
        for i in 0..40 {
            src.push_str(&format!("__attribute__((noinline)) int f{i}(int x) {{ return x * {i} + {}; }}\n", i * 7));
        }
        src.push_str("int main(int c, char **v) { (void)v; int s = 0;");
        for i in 0..40 {
            src.push_str(&format!(" s += f{i}(c);"));
        }
        src.push_str(" return s & 1; }\n");
        fs::write(d.join("m.c"), src).unwrap();
        assert!(Command::new("cc").current_dir(&d).args(["-O2", "-ffunction-sections", "-c", "m.c", "-o", "m.o"]).status().unwrap().success());
        let kit = d.join("kit");
        let args: Vec<String> = ["-fuse-ld=lld", &b, "m.o", "-o", "a.out"].iter().map(|s| s.to_string()).collect();
        assert!(Command::new("cc").current_dir(&d).args(&args).status().unwrap().success());
        save_kit(&kit, &args, &d).unwrap();
        let addr = |exe: &Path| -> String {
            let o = Command::new("nm").arg(exe).output().unwrap();
            String::from_utf8_lossy(&o.stdout).lines().filter(|l| l.ends_with(" f3") || l.ends_with(" f17")).collect::<Vec<_>>().join(";")
        };
        relink(&kit, 0, &d.join("s0")).unwrap();
        relink(&kit, 1, &d.join("s1")).unwrap();
        relink(&kit, 2, &d.join("s2")).unwrap();
        assert_eq!(file_hash(&d.join("s0")).unwrap(), file_hash(&d.join("a.out")).unwrap(), "seed 0 is the first link");
        assert_ne!(addr(&d.join("s1")), addr(&d.join("s2")), "the functions move");
        let _ = fs::remove_dir_all(&d);
    }
}
