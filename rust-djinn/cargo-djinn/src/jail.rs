//! The jail: a working copy of the crate for an agent, in which only the
//! LLM-owned paths are ever taken back into the real crate.
//!
//! Owned paths: `<work_dir>/solution/**`, the implementer's proof file and
//! helper directory (`<proofs>/<NS>/Proofs.lean` and `<proofs>/<NS>/Proofs/**`
//! for Lean; `<verus>/src/proofs.rs` and `<verus>/src/proofs/**` for Verus).
//! The jail mirrors the crate's layout (so that
//! `#[path = "../djinn/solution/mod.rs"]` resolves in it too). Everything
//! else in the jail is a convenience copy;
//! the verifier regenerates the trusted files from the real specification and
//! pushes them into the jail after every run.

use crate::config::*;
use std::fs;
use std::path::{Path, PathBuf};

/// Set (to the jail's directory) in the environment of an agent and of the jail's scripts: a
/// command run there is jailed whatever manifest it is given (`jailed`).
pub const JAIL_ENV: &str = "DJINN_JAIL";

/// Does this process run for a jail: an agent's environment (`JAIL_ENV`), a jail's manifest
/// (`in_jail`), or a manifest or working directory inside a crate's jails?
pub fn jailed(cfg_in_jail: bool, manifest: &Path) -> bool {
    let in_jails = |p: &Path| {
        let p = p.canonicalize().unwrap_or_else(|_| p.to_path_buf());
        let c: Vec<_> = p.components().map(|c| c.as_os_str().to_owned()).collect();
        c.iter().position(|x| x == ".djinnscratch").is_some_and(|i| c[i + 1..].iter().any(|x| x == "jails"))
    };
    cfg_in_jail || std::env::var_os(JAIL_ENV).is_some_and(|v| !v.is_empty()) || in_jails(manifest) || std::env::current_dir().is_ok_and(|d| in_jails(&d))
}

pub fn jails_dir(cfg: &Config) -> PathBuf {
    cfg.state_dir().join("jails")
}

/// The jail's copy of the solution directory (same relative path as in the crate).
pub fn sol_in(cfg: &Config, jail: &Path) -> PathBuf {
    jail.join(cfg.sol_rel())
}

/// The jail's copy of the proof project (the Lean project, or the Verus crate).
pub fn proofs_in(cfg: &Config, jail: &Path) -> PathBuf {
    jail.join(cfg.proof_root_rel())
}

/// `copying SRC -> DST: err` (both paths: a full disk shows on the destination's filesystem, not the source's).
fn copy_err(src: &Path, dst: &Path, e: std::io::Error) -> String {
    format!("copying {} -> {}: {e}", src.display(), dst.display())
}

fn copy_dir(src: &Path, dst: &Path) -> Result<(), String> {
    copy_dir_except(src, dst, &[])
}

/// `copy_dir`, leaving out the paths in `skip` (absolute, under `src`).
fn copy_dir_except(src: &Path, dst: &Path, skip: &[PathBuf]) -> Result<(), String> {
    fs::create_dir_all(dst).map_err(|e| format!("copying {} -> {}: creating the destination: {e}", src.display(), dst.display()))?;
    for e in fs::read_dir(src).map_err(|e| format!("copying {} -> {}: reading the source: {e}", src.display(), dst.display()))?.flatten() {
        let p = e.path();
        let name = e.file_name();
        if name == ".lake" || name == "target" || name == ".djinn" || name == ".verus-log" {
            continue;
        }
        if skip.iter().any(|s| *s == p) {
            continue;
        }
        let d = dst.join(&name);
        if p.is_dir() {
            copy_dir_except(&p, &d, skip)?;
        } else {
            fs::copy(&p, &d).map_err(|e| copy_err(&p, &d, e))?;
        }
    }
    Ok(())
}

/// Hand backups under `src/`: `NAME.before-...`, `*.bak`, `*.orig`, `*~` (never compiled).
fn src_backups(src: &Path) -> Vec<PathBuf> {
    let mut v = Vec::new();
    for e in fs::read_dir(src).into_iter().flatten().flatten() {
        let p = e.path();
        let n = e.file_name().to_string_lossy().into_owned();
        if p.is_dir() {
            v.extend(src_backups(&p));
        } else if n.contains(".before-") || n.ends_with(".bak") || n.ends_with(".orig") || n.ends_with('~') {
            v.push(p);
        }
    }
    v
}

/// The crate's `heldout_paths`, absolute.
pub fn heldout_abs(cfg: &Config) -> Vec<PathBuf> {
    cfg.heldout_paths.iter().map(|p| cfg.crate_dir.join(p)).collect()
}

/// `dst` as a directory of links to `real`'s entries, without `hidden` (absolute paths under `real`): a directory
/// holding a hidden path is mirrored the same way, one level down; everything else is one link.
fn mirror_without(real: &Path, dst: &Path, hidden: &[PathBuf]) -> Result<(), String> {
    fs::create_dir_all(dst).map_err(|e| format!("{}: {e}", dst.display()))?;
    for e in fs::read_dir(real).map_err(|e| format!("{}: {e}", real.display()))?.flatten() {
        let p = real.join(e.file_name());
        if hidden.iter().any(|h| *h == p) {
            continue;
        }
        let d = dst.join(e.file_name());
        if hidden.iter().any(|h| h.starts_with(&p)) {
            let to = p.canonicalize().map_err(|e| format!("{}: {e}", p.display()))?;
            let under: Vec<PathBuf> = hidden.iter().filter_map(|h| h.strip_prefix(&p).ok()).map(|r| to.join(r)).collect();
            mirror_without(&to, &d, &under)?;
        } else {
            let to = p.canonicalize().unwrap_or(p.clone());
            std::os::unix::fs::symlink(&to, &d).map_err(|e| format!("{}: {e}", d.display()))?;
        }
    }
    Ok(())
}

fn set_readonly(p: &Path, ro: bool) {
    if let Ok(md) = fs::metadata(p) {
        let mut perm = md.permissions();
        perm.set_readonly(ro);
        let _ = fs::set_permissions(p, perm);
    }
}

/// Every `.rs` file under `d`.
fn rs_tree(d: &Path, out: &mut Vec<PathBuf>) {
    for e in fs::read_dir(d).into_iter().flatten().flatten() {
        let p = e.path();
        if p.is_dir() {
            rs_tree(&p, out);
        } else if p.extension().is_some_and(|x| x == "rs") {
            out.push(p);
        }
    }
}

fn set_readonly_tree(p: &Path, ro: bool) {
    if p.is_dir() {
        for e in fs::read_dir(p).into_iter().flatten().flatten() {
            set_readonly_tree(&e.path(), ro);
        }
    } else {
        set_readonly(p, ro);
    }
}

/// Cargo.toml for the jail: path dependencies and tool paths made absolute.
pub(crate) fn jail_cargo_toml(cfg: &Config) -> Result<String, String> {
    let text = fs::read_to_string(cfg.crate_dir.join("Cargo.toml")).map_err(|e| e.to_string())?;
    let mut doc: toml::Value = toml::from_str(&text).map_err(|e| e.to_string())?;
    fn absolutize(v: &mut toml::Value, base: &Path) {
        if let Some(s) = v.as_str() {
            if !s.starts_with('/') {
                if let Ok(p) = base.join(s).canonicalize() {
                    *v = toml::Value::String(p.to_string_lossy().into_owned());
                }
            }
        } else if let Some(a) = v.as_array_mut() {
            // `spec = ["src/a.rs", …]`
            a.iter_mut().for_each(|x| absolutize(x, base));
        }
    }
    for sec in ["dependencies", "dev-dependencies", "build-dependencies"] {
        if let Some(deps) = doc.get_mut(sec).and_then(|d| d.as_table_mut()) {
            for (_, dep) in deps.iter_mut() {
                if let Some(p) = dep.get_mut("path") {
                    absolutize(p, &cfg.crate_dir);
                }
            }
        }
    }
    if let Some(meta) = doc.get_mut("package").and_then(|p| p.get_mut("metadata")).and_then(|m| m.get_mut("djinn")).and_then(|d| d.as_table_mut()) {
        for k in ["charon", "aeneas", "spec", "lake_packages", "verus", "expand", "rocq", "rocq_libs"] {
            if let Some(v) = meta.get_mut(k) {
                absolutize(v, &cfg.crate_dir);
            }
        }
        if let Some(v) = meta.get_mut("aeneas_lean") {
            absolutize(v, &cfg.proofs);
        }
        // the agent's own `cargo build` is exempt from the compile-time gate
        meta.insert("in_jail".into(), toml::Value::Boolean(true));
    }
    toml::to_string(&doc).map_err(|e| e.to_string())
}

/// What an `optimize` jail gets beyond the crate: the toolbox and the
/// previous round's hand-over.
#[derive(Default, Clone, Debug)]
pub struct JailExtras {
    /// the persistent toolbox (`toolbox::tools_dir`), copied to `tools/`
    pub tools_dir: Option<PathBuf>,
    /// the previous round's `ANALYSIS.md`, written as `PREVIOUS_ANALYSIS.md`
    pub previous_analysis: Option<String>,
}

/// Create a fresh jail for an agent run. Returns its directory.
pub fn create(cfg: &Config, id: &str, bin: &Path) -> Result<PathBuf, String> {
    create_with(cfg, id, bin, &JailExtras::default())
}

/// `create`, with an optimize round's extras.
pub fn create_with(cfg: &Config, id: &str, bin: &Path, extras: &JailExtras) -> Result<PathBuf, String> {
    let dir = jails_dir(cfg).join(id);
    if dir.exists() {
        return Err(format!("jail {} already exists", dir.display()));
    }
    fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    // Rust side: the crate's layout, with the solution directory in place
    fs::write(dir.join("Cargo.toml"), jail_cargo_toml(cfg)?).map_err(|e| e.to_string())?;
    // the held-out workload's code and data never reach a jail (`heldout_paths`)
    // and neither do hand backups beside the sources (`bench.rs.before-...`: never compiled, often an older copy of
    // the held-out tables)
    let mut held = heldout_abs(cfg);
    held.extend(src_backups(&cfg.crate_dir.join("src")));
    copy_dir_except(&cfg.crate_dir.join("src"), &dir.join("src"), &held)?;
    // the benchmark data (`<crate>/bench-data`, mostly links into the shortlist's
    // corpora) is shared, not copied, so that `env!("CARGO_MANIFEST_DIR")/bench-data`
    // resolves in the jail too; with held-out paths under it, a tree of links to everything else
    if let Ok(real) = cfg.crate_dir.join("bench-data").canonicalize() {
        let bd = cfg.crate_dir.join("bench-data");
        let hidden: Vec<PathBuf> = held.iter().filter_map(|h| h.strip_prefix(&bd).ok()).map(|r| real.join(r)).collect();
        if hidden.is_empty() {
            let _ = std::os::unix::fs::symlink(&real, dir.join("bench-data"));
        } else {
            mirror_without(&real, &dir.join("bench-data"), &hidden)?;
        }
    }
    let jsol = sol_in(cfg, &dir);
    if cfg.solution_dir().is_dir() {
        copy_dir(&cfg.solution_dir(), &jsol)?;
    }
    fs::create_dir_all(&jsol).map_err(|e| e.to_string())?;
    // the proof project (without its build cache)
    let jproofs = proofs_in(cfg, &dir);
    if cfg.proof_root().is_dir() {
        copy_dir(&cfg.proof_root(), &jproofs)?;
    }
    if cfg.is_rocq() {
        // the load paths, absolute (the project file's are relative to the crate's copy)
        let flags = cfg.rocq_lib_flags()?;
        let mut rp = format!("# written for this jail by `cargo djinn`: for editors (`rocq` LSPs read it)\n-R . {}\n", cfg.ns);
        for c in flags.chunks(3) {
            rp.push_str(&c.join(" "));
            rp.push('\n');
        }
        fs::create_dir_all(&jproofs).map_err(|e| e.to_string())?;
        fs::write(jproofs.join("_RocqProject"), rp).map_err(|e| e.to_string())?;
    }
    if !cfg.is_verus() && !cfg.is_rocq() {
        // Lean: packages shared read-only through a symlink
        let pk = cfg.proofs.join(".lake").join("packages");
        if let Ok(real) = pk.canonicalize() {
            let jl = jproofs.join(".lake");
            fs::create_dir_all(&jl).map_err(|e| e.to_string())?;
            let _ = std::os::unix::fs::symlink(&real, jl.join("packages"));
        }
        // the project's own build artifacts (Spec, Code, Obligations oleans), so
        // that `lake env lean` works before the first `lake build`; Lake's trace
        // hashes make it rebuild whatever differs
        let bd = cfg.proofs.join(".lake").join("build");
        if bd.is_dir() {
            copy_dir(&bd, &jproofs.join(".lake").join("build"))?;
        }
        // the lakefile's `require aeneas from "<relative>"` (and the manifest's copy
        // of that path) must resolve from the jail
        if let Some(al) = &cfg.aeneas_lean {
            if let Ok(abs) = cfg.proofs.join(al).canonicalize() {
                for f in ["lakefile.lean", "lake-manifest.json"] {
                    let lf = jproofs.join(f);
                    if let Ok(t) = fs::read_to_string(&lf) {
                        let _ = fs::write(&lf, t.replace(&format!("\"{al}\""), &format!("\"{}\"", abs.display())));
                    }
                }
            }
        }
    }
    // the guide and Aeneas's name table, at the jail's root
    if cfg.guide_path().exists() {
        fs::copy(cfg.guide_path(), dir.join("GUIDE.md")).map_err(|e| copy_err(&cfg.guide_path(), &dir.join("GUIDE.md"), e))?;
    }
    if cfg.translation_path().exists() {
        let _ = fs::copy(cfg.translation_path(), dir.join("translation.json"));
    }
    // tools for the agent
    let bin = bin.canonicalize().map_err(|e| e.to_string())?;
    let manifest = cfg.crate_dir.join("Cargo.toml");
    let feat_cli = cfg.cargo_feature_args();
    let feat_sh = if feat_cli.is_empty() {
        String::new()
    } else {
        format!(" {}", feat_cli.iter().map(|a| format!("'{}'", a.replace('\'', "'\\''"))).collect::<Vec<_>>().join(" "))
    };
    // the Lean parallelism knobs of the process that made the jail (verify::lean_threads), as
    // defaults the caller's own environment overrides: the agent's shell may not pass them on
    // and the macro expansion driver this process uses (docs/implementation-notes/MACROS.md): the
    // agent's `./verify` must read the same specification as the harness
    let mut env_defaults: Vec<(String, String)> = crate::verify::lake_knobs().iter().map(|(k, v)| (k.to_string(), v.to_string())).collect();
    if let Some(d) = crate::expand::driver(cfg) {
        env_defaults.push(("DJINN_EXPAND".into(), d.to_string_lossy().into_owned()));
    }
    let mut knobs: String = env_defaults.iter().map(|(k, v)| format!("{k}=\"${{{k}:-{v}}}\" ")).collect();
    // the jail's scripts run jailed, whatever `--manifest-path` they are given (`jailed`)
    knobs.push_str(&format!("{JAIL_ENV}='{}' ", dir.display().to_string().replace('\'', "'\\''")));
    let script = |cmd: &str| {
        if cmd == "expand" {
            return format!(
                "#!/bin/sh\n# the specification as the crate's macros expand it (`--show NAME`: one declaration's text); also in expanded/\n{knobs}exec '{}' expand --backend {}{} --manifest-path '{}' \"$@\"\n",
                bin.display(),
                cfg.backend.name(),
                feat_sh,
                manifest.display()
            );
        }
        format!(
            "#!/bin/sh\n# {cmd} the real crate from this jail (only the solution directory and {} are taken back).\n{knobs}exec '{}' {cmd} --backend {}{} --jail '{}' --manifest-path '{}' \"$@\"\n",
            cfg.proof_main_rel(),
            bin.display(),
            cfg.backend.name(),
            feat_sh,
            dir.display(),
            manifest.display()
        )
    };
    let expands = crate::expand::driver(cfg).is_some();
    let scripts: &[(&str, &str)] = if expands { &[("verify", "verify"), ("status", "status"), ("expand", "expand")] } else { &[("verify", "verify"), ("status", "status")] };
    for &(name, cmd) in scripts {
        let p = dir.join(name);
        fs::write(&p, script(cmd)).map_err(|e| e.to_string())?;
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let _ = fs::set_permissions(&p, fs::Permissions::from_mode(0o755));
        }
    }
    // `./bench` times the jail's own copy (its Cargo.toml has absolute paths)
    // the optimizer's DJINN_BENCH_TIMEOUT holds for the agent's runs too
    let limit = crate::bench::timeout().map(|l| format!("DJINN_BENCH_TIMEOUT={l} ")).unwrap_or_default();
    let bench = format!("#!/bin/sh\n# time the performance workload of this jail's copy of the crate\n{limit}{JAIL_ENV}='{}' exec '{}' bench --backend {}{} --manifest-path '{}/Cargo.toml' \"$@\"\n", dir.display().to_string().replace('\'', "'\\''"), bin.display(), cfg.backend.name(), feat_sh, dir.display());
    fs::write(dir.join("bench"), bench).map_err(|e| e.to_string())?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let _ = fs::set_permissions(dir.join("bench"), fs::Permissions::from_mode(0o755));
    }
    if cfg.is_verus() {
        // `./verus-check`: Verus on the jail's copy of the verification crate, as it is
        let check = format!(
            "#!/bin/sh\n# run Verus on this jail's copy of the verification crate (nothing synced, nothing compiled); 1-5 min on a large spec; narrow with --verify-only-module proofs [--verify-function 'lemma_*']\nexport PATH=\"$HOME/.cargo/bin:$PATH\"\ncd '{}' && exec '{}' --crate-type=lib src/lib.rs --edition={} --no-cheating --multiple-errors 4 --triggers-mode silent --smt-option memory_max_size=6144 \"$@\"\n",
            jproofs.display(),
            cfg.verus,
            cfg.edition
        );
        fs::write(dir.join("verus-check"), check).map_err(|e| e.to_string())?;
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let _ = fs::set_permissions(dir.join("verus-check"), fs::Permissions::from_mode(0o755));
        }
    }
    if cfg.is_rocq() {
        // `./rocq-check`: the implementer's files compiled in the jail, against the
        // trusted files' compiled form that each verify refreshes
        let q = |s: &str| format!("'{}'", s.replace('\'', "'\\''"));
        let mut flags = vec!["-R".to_string(), ".".into(), q(&cfg.ns)];
        flags.extend(cfg.rocq_lib_flags()?.iter().map(|f| q(f)));
        let flags = flags.join(" ");
        let check = format!(
            "#!/bin/sh\n# compile your proof files in this jail (nothing synced, nothing regenerated; each verify refreshes the trusted files and their .vo):\n# no arguments: the files under {h}/ in dependency order, then {m}; or the files named, relative to {p}/\ncd {dir} || exit 1\nR={rocq}\nif [ $# -eq 0 ]; then\n  mine=\" $(find Proofs -name '*.v' 2>/dev/null | sort | tr '\\n' ' ') Proofs.v \"\n  order=\n  # (rocq dep lists the whole closure: keep your files)\n  for f in $(\"$R\" dep -sort {flags} $mine); do\n    f=${{f#./}}; f=${{f%.vo}}; f=${{f%.v}}.v\n    case \"$mine\" in *\" $f \"*) order=\"$order $f\";; esac\n  done\n  set -- $order\nfi\nfor f in \"$@\"; do\n  f=${{f#./}}; f=${{f%.vo}}; f=${{f%.v}}.v\n  case \"$f\" in /*|*..*) echo \"$f: not a file of this project; skipped\"; continue;; esac\n  echo \"== rocq compile $f\"\n  \"$R\" compile {flags} \"$f\" || exit 1\ndone\n",
            h = cfg.proof_helpers_rel(),
            m = cfg.proof_main_rel(),
            p = cfg.proof_root_rel(),
            dir = q(&jproofs.to_string_lossy()),
            rocq = q(&cfg.rocq),
        );
        fs::write(dir.join("rocq-check"), check).map_err(|e| e.to_string())?;
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let _ = fs::set_permissions(dir.join("rocq-check"), fs::Permissions::from_mode(0o755));
        }
    }
    let mut mcp_args: Vec<String> = vec!["mcp".into(), "--backend".into(), cfg.backend.name().into()];
    mcp_args.extend(feat_cli.iter().cloned());
    mcp_args.extend(["--jail".into(), dir.to_string_lossy().into_owned(), "--manifest-path".into(), manifest.to_string_lossy().into_owned()]);
    let mcp = serde_json::json!({
        "mcpServers": {
            "djinn": {
                "command": bin.to_string_lossy(),
                "args": mcp_args
            }
        }
    });
    let mut mcp = mcp;
    let knob_env: serde_json::Map<String, serde_json::Value> = env_defaults.iter().map(|(k, v)| (k.clone(), v.clone().into())).collect();
    if !knob_env.is_empty() {
        mcp["mcpServers"]["djinn"]["env"] = knob_env.into();
    }
    fs::write(dir.join(".mcp.json"), serde_json::to_string_pretty(&mcp).unwrap()).map_err(|e| e.to_string())?;
    // the toolbox and the previous round's hand-over
    if let Some(t) = &extras.tools_dir {
        crate::toolbox::copy_into(t, &dir)?;
    }
    if let Some(a) = &extras.previous_analysis {
        fs::write(dir.join("PREVIOUS_ANALYSIS.md"), a).map_err(|e| e.to_string())?;
    }
    let mut pointer = format!(
        "# Djinn jail\n\nRead `GUIDE.md` (this directory) before doing anything else. You may edit only\n`{sol}/` and `{p}` (plus helper files under\n`{h}/`). Everything else is regenerated by the verifier and\nedits to it are discarded. Judge your work with the `verify` tool\n(MCP server `djinn`), or `./verify` from this directory.\n",
        sol = cfg.sol_rel(),
        p = cfg.proof_main_rel(),
        h = cfg.proof_helpers_rel()
    );
    if crate::agent::no_local_runs() {
        pointer.push_str(&no_local_runs_note());
    } else if extras.tools_dir.is_some() {
        pointer.push_str(
            "\nThis is an OPTIMIZE round (`PROMPT.md` has the brief). `tools/` is the shared toolbox (`--help` on each); \
a script worth keeping goes into `newtools/` with a module docstring. Before your final message, write `ANALYSIS.md` \
(this directory) as the brief describes: it is handed to the next round.\n",
        );
    }
    if copy_expansion(cfg, &dir)? {
        pointer.push_str(
            "\nPart of this specification is produced by macros (docs/implementation-notes/MACROS.md): what the verifier reads is its \
expansion, in `expanded/` (read-only, refreshed by every verify), not only the files under `src/`. `./expand` \
says what the macros add, `./expand --show NAME` prints one declaration as verified. `src/` is the \
specification's: changes there are ignored and restored.\n",
        );
    }
    fs::write(dir.join("CLAUDE.md"), &pointer).map_err(|e| e.to_string())?;
    fs::write(dir.join("AGENTS.md"), &pointer).map_err(|e| e.to_string())?;
    protect(cfg, &dir);
    Ok(dir)
}

/// Copy the specification as the verifier reads it from the crate's
/// expansion (`crate::expand`: its synthetic files, its dependencies') into
/// `<jail>/expanded/`, read-only. `false` when nothing of the specification
/// is macro-produced (then there is no such directory).
pub fn copy_expansion(cfg: &Config, jail: &Path) -> Result<bool, String> {
    let out = jail.join("expanded");
    let base = crate::expand::dir(cfg);
    // without the expansion (no driver in this process, or the crate does not
    // expand) the jail keeps what it has
    let Ok(Some(syn)) = crate::expand::synthetic(cfg) else { return Ok(out.is_dir()) };
    let mut files: Vec<PathBuf> = syn.layouts.keys().cloned().collect();
    fn walk(ds: &[djinn_syntax::project::Dep], out: &mut Vec<PathBuf>) {
        for d in ds {
            out.extend(d.specs.iter().map(|f| f.path.clone()));
            walk(&d.deps, out);
        }
    }
    let mut dep_files = Vec::new();
    walk(&crate::expand::deps(cfg).unwrap_or_default(), &mut dep_files);
    files.extend(dep_files.into_iter().filter(|p| p.starts_with(&base)));
    files.sort();
    files.dedup();
    if out.exists() {
        set_readonly_tree(&out, false);
        let _ = fs::remove_dir_all(&out);
    }
    if files.is_empty() {
        return Ok(false);
    }
    for f in files {
        let rel = f.strip_prefix(&base).unwrap_or(&f);
        let dst = out.join(rel);
        if let Some(d) = dst.parent() {
            fs::create_dir_all(d).map_err(|e| e.to_string())?;
        }
        fs::copy(&f, &dst).map_err(|e| copy_err(&f, &dst, e))?;
    }
    set_readonly_tree(&out, true);
    Ok(true)
}

/// The jail's note under `DJINN_NO_LOCAL_RUNS`: what runs where. It supersedes the shell list in
/// `GUIDE.md` and the brief's invitation to leave scripts in `newtools/`.
pub fn no_local_runs_note() -> String {
    let shell: Vec<String> = crate::agent::NO_LOCAL_RUNS_TOOLS.iter().filter_map(|t| t.strip_prefix("Bash(").and_then(|x| x.strip_suffix(')'))).map(|x| x.to_string()).collect();
    format!(
        "\nThis is an OPTIMIZE round (`PROMPT.md` has the brief). Before your final message, write `ANALYSIS.md` \
(this directory) as the brief describes: it is handed to the next round.\n\n\
## What runs where (this run)\n\n\
Nothing of yours runs on this machine: no `cargo run`/`test`/`bench`, no built binaries or examples, no \
`python3`, `timeout`, `perf`, samplers or other programs you write; the permission list blocks them (and \
`newtools/` is not adopted). This machine edits, compiles (`cargo build`/`check`/`rustc`, `objdump`), verifies \
(`./verify`, the MCP `verify` tool, `./status`, `lake build`) and sends work to the benchmark fleet:\n\n\
- `./bench --points LIST`: a quick timing of your code at those points on the fleet; \
`./bench --paired --rounds 1 [--points LIST]`: paired timing against the round's starting code.\n\
- `./tools/profile --points LIST [--asm FUNC]`: perf record + perf stat of your code on a whole Intel and AMD \
instance: hottest functions, source lines, instructions, counters (`--help`).\n\
- `./tools/request-tool \"what you need and why\"`: when a tool you need is missing, ask for it there instead \
of working around the block; the humans read the requests.\n\n\
Shell commands allowed (by prefix; this list supersedes the one in `GUIDE.md`): `{}`.\n",
        shell.join("`, `")
    )
}
/// Mark the non-owned files read-only (a reminder, not a security boundary).
fn protect(cfg: &Config, jail: &Path) {
    for f in cfg.spec_sources() {
        set_readonly_tree(&jail.join(cfg.rel(&f.path)), true);
    }
    let jp = proofs_in(cfg, jail);
    if cfg.is_verus() {
        for f in generated_verus(&jp) {
            set_readonly(&f, true);
        }
    } else if cfg.is_rocq() {
        for f in generated_rocq(&jp) {
            if f.extension().is_some_and(|x| x == "v") {
                set_readonly(&f, true);
            }
        }
    } else {
        let ld = jp.join(&cfg.ns);
        for f in ["Spec.lean", "Obligations.lean", "Audit.lean"] {
            set_readonly(&ld.join(f), true);
        }
        set_readonly_tree(&ld.join("Code"), true);
    }
    set_readonly(&jail.join("GUIDE.md"), true);
}

/// The generated files of a Verus project: everything under `src/` except the
/// implementer's `proofs.rs` and `proofs/`.
fn generated_verus(root: &Path) -> Vec<PathBuf> {
    let src = root.join("src");
    let mut v = Vec::new();
    fn walk(d: &Path, skip: &Path, skip_dir: &Path, v: &mut Vec<PathBuf>) {
        for e in fs::read_dir(d).into_iter().flatten().flatten() {
            let p = e.path();
            if p == skip || p.starts_with(skip_dir) {
                continue;
            }
            if p.is_dir() {
                walk(&p, skip, skip_dir, v);
            } else {
                v.push(p);
            }
        }
    }
    walk(&src, &src.join("proofs.rs"), &src.join("proofs"), &mut v);
    v
}

/// The files of a Rocq project that are not the implementer's: the generated
/// files, the specification's `Defs/`, and their compiled form. Everything but
/// `Proofs.v` (and its outputs), `Proofs/`, `_RocqProject` and the agent's
/// `Scratch*.v` experiments.
fn generated_rocq(root: &Path) -> Vec<PathBuf> {
    let mut v = Vec::new();
    fn walk(d: &Path, top: bool, v: &mut Vec<PathBuf>) {
        for e in fs::read_dir(d).into_iter().flatten().flatten() {
            let p = e.path();
            let name = e.file_name().to_string_lossy().into_owned();
            if top && (name == "Proofs" || name.starts_with("Proofs.") || name.starts_with(".Proofs.") || name.starts_with("Scratch") || name.starts_with(".Scratch") || name == "_RocqProject") {
                continue;
            }
            if p.is_dir() {
                walk(&p, false, v);
            } else {
                v.push(p);
            }
        }
    }
    walk(root, true, &mut v);
    v
}

/// Take the LLM-owned paths from the jail into the real crate.
pub fn sync_back(cfg: &Config, jail: &Path) -> Result<Vec<String>, String> {
    let mut notes = Vec::new();
    // the solution directory: mirror
    let js = sol_in(cfg, jail);
    let rs = cfg.solution_dir();
    if js.exists() {
        let _ = fs::remove_dir_all(&rs);
        copy_dir(&js, &rs)?;
        notes.push(format!("synced {} from the jail", cfg.sol_rel()));
    }
    // the implementer's proof file and helper directory
    let jmain = jail.join(cfg.proof_main_rel());
    let jhelpers = jail.join(cfg.proof_helpers_rel());
    if let Some(d) = cfg.proof_main().parent() {
        fs::create_dir_all(d).map_err(|e| e.to_string())?;
    }
    if jmain.exists() {
        fs::copy(&jmain, cfg.proof_main()).map_err(|e| copy_err(&jmain, &cfg.proof_main(), e))?;
        notes.push(format!("synced {} from the jail", cfg.proof_main_rel()));
    }
    if jhelpers.is_dir() {
        let _ = fs::remove_dir_all(cfg.proof_helpers());
        copy_dir(&jhelpers, &cfg.proof_helpers())?;
        notes.push(format!("synced {}/ from the jail", cfg.proof_helpers_rel()));
    }
    // anything else the agent touched is ignored; say so for the spec — and,
    // when macros produce part of it, for any file under `src/` (a macro the
    // specification uses may be defined anywhere there)
    if jail.join("expanded").is_dir() {
        let mut ours = Vec::new();
        rs_tree(&cfg.crate_dir.join("src"), &mut ours);
        for f in ours {
            let rel = cfg.rel(&f);
            if fs::read(jail.join(&rel)).ok() != fs::read(&f).ok() {
                notes.push(format!("WARNING: {rel} in the jail was modified; the specification is the crate's (its macros included), so the change is ignored and the file restored"));
            }
        }
    }
    let specs = cfg.spec_sources();
    for f in &specs {
        if let (Ok(a), Ok(b)) = (fs::read(jail.join(cfg.rel(&f.path))), fs::read(&f.path)) {
            if a != b {
                notes.push(format!("WARNING: the specification file {} in the jail was modified; the change is ignored and the file restored", cfg.rel(&f.path)));
            }
        }
    }
    let rels: Vec<String> = specs.iter().map(|f| cfg.rel(&f.path)).collect();
    for f in djinn_syntax::project::spec_files(jail, cfg.spec_manual.as_deref()) {
        let rel = f.path.strip_prefix(jail).unwrap_or(&f.path).to_string_lossy().into_owned();
        if !rels.contains(&rel) {
            notes.push(format!("WARNING: {rel} in the jail gained a `djinn!` block; the change is ignored"));
        }
    }
    Ok(notes)
}

/// Push the trusted, regenerated files into the jail.
pub fn sync_forward(cfg: &Config, jail: &Path) -> Result<(), String> {
    let ld = cfg.lean_dir();
    let jproofs = proofs_in(cfg, jail);
    let jd = jproofs.join(&cfg.ns);
    let unprotect_copy = |src: &Path, dst: &Path| -> Result<(), String> {
        if let Some(d) = dst.parent() {
            fs::create_dir_all(d).map_err(|e| e.to_string())?;
        }
        set_readonly(dst, false);
        fs::copy(src, dst).map(|_| ()).map_err(|e| copy_err(src, dst, e))?;
        set_readonly(dst, true);
        Ok(())
    };
    if cfg.is_verus() {
        // every generated file of the verification crate, at the same relative path
        for f in generated_verus(&cfg.proof_root()) {
            let rel = f.strip_prefix(&cfg.proof_root()).unwrap_or(&f);
            unprotect_copy(&f, &jproofs.join(rel))?;
        }
    } else if cfg.is_rocq() {
        // the generated files and `Defs/`, compiled form included; what the real
        // project no longer has goes
        let root = cfg.proof_root();
        let theirs = generated_rocq(&root);
        for f in generated_rocq(&jproofs) {
            let rel = f.strip_prefix(&jproofs).unwrap_or(&f);
            if !root.join(rel).exists() {
                set_readonly(&f, false);
                let _ = fs::remove_file(&f);
            }
        }
        for f in &theirs {
            let rel = f.strip_prefix(&root).unwrap_or(f);
            let dst = jproofs.join(rel);
            if let Some(d) = dst.parent() {
                fs::create_dir_all(d).map_err(|e| e.to_string())?;
            }
            set_readonly(&dst, false);
            fs::copy(f, &dst).map_err(|e| copy_err(f, &dst, e))?;
            if f.extension().is_some_and(|x| x == "v") {
                set_readonly(&dst, true);
            }
        }
    } else {
        fs::create_dir_all(&jd).map_err(|e| e.to_string())?;
        for f in ["Spec.lean", "Obligations.lean", "Audit.lean"] {
            if ld.join(f).exists() {
                unprotect_copy(&ld.join(f), &jd.join(f))?;
            }
        }
        if ld.join("Code").is_dir() {
            set_readonly_tree(&jd.join("Code"), false);
            let _ = fs::remove_dir_all(jd.join("Code"));
            copy_dir(&ld.join("Code"), &jd.join("Code"))?;
            set_readonly_tree(&jd.join("Code"), true);
        }
    }
    // a crate whose specification macros produce: the jail's `src/` restored,
    // and the expansion refreshed
    if jail.join("expanded").is_dir() {
        let mut ours = Vec::new();
        rs_tree(&cfg.crate_dir.join("src"), &mut ours);
        for f in ours {
            let dst = jail.join(cfg.rel(&f));
            if fs::read(&dst).ok() != fs::read(&f).ok() {
                if let Some(d) = dst.parent() {
                    fs::create_dir_all(d).map_err(|e| e.to_string())?;
                }
                set_readonly(&dst, false);
                fs::copy(&f, &dst).map_err(|e| copy_err(&f, &dst, e))?;
            }
        }
        copy_expansion(cfg, jail)?;
    }
    // the guide and Aeneas's name table live at the jail's root, not in the Lean project
    if cfg.guide_path().exists() {
        unprotect_copy(&cfg.guide_path(), &jail.join("GUIDE.md"))?;
    }
    if cfg.translation_path().exists() {
        let _ = fs::copy(cfg.translation_path(), jail.join("translation.json"));
    } else {
        let _ = fs::remove_file(jail.join("translation.json"));
    }
    // the build artifacts of the trusted modules, so that the agent's next
    // `lake env lean` does not have to recompile Spec/Code/Obligations
    let bd = cfg.proofs.join(".lake").join("build");
    if !cfg.is_verus() && !cfg.is_rocq() && bd.is_dir() {
        let _ = copy_dir(&bd, &jproofs.join(".lake").join("build"));
    }
    // the specification, restored
    for f in cfg.spec_sources() {
        unprotect_copy(&f.path, &jail.join(cfg.rel(&f.path)))?;
    }
    Ok(())
}

// ------------------------------------------------------------- pruning finished jails' build output

/// How many of the newest jails keep their build output (`DJINN_KEEP_JAIL_BUILDS`, default 2).
pub fn keep_jail_builds() -> usize {
    std::env::var("DJINN_KEEP_JAIL_BUILDS").ok().and_then(|v| v.trim().parse().ok()).unwrap_or(2)
}

/// The jails (by directory name) whose build output may be pruned: every jail except the `keep` newest
/// (jail names start with their `YYYYMMDD-HHMMSS` stamp, so name order is age order) and the protected ones
/// (a running job's). Pure, for the tests.
pub fn select_prunable(names: &[String], protected: &std::collections::HashSet<String>, keep: usize) -> Vec<String> {
    let mut v: Vec<&String> = names.iter().collect();
    v.sort();
    let cut = v.len().saturating_sub(keep);
    v[..cut].iter().filter(|n| !protected.contains(n.as_str())).map(|n| n.to_string()).collect()
}

/// A jail's rebuildable build output: the Lean project's `.lake/build`, and every Cargo target directory
/// (a directory holding `CACHEDIR.TAG`) at the jail's root or the proof project's root (`target`, `target-head`, ...).
/// Sources, the solution, proofs, logs and analyses are never in it.
pub fn build_output_dirs(cfg: &Config, jail: &Path) -> Vec<PathBuf> {
    let mut v = Vec::new();
    let proofs = proofs_in(cfg, jail);
    let lb = proofs.join(".lake").join("build");
    if lb.symlink_metadata().is_ok_and(|m| m.is_dir()) {
        v.push(lb);
    }
    for root in [jail.to_path_buf(), proofs] {
        for e in fs::read_dir(&root).into_iter().flatten().flatten() {
            let p = e.path();
            let is_dir = e.file_type().is_ok_and(|t| t.is_dir());
            if is_dir && e.file_name().to_string_lossy().starts_with("target") && p.join("CACHEDIR.TAG").is_file() && !v.contains(&p) {
                v.push(p);
            }
        }
    }
    v
}

/// Bytes under `p` (symbolic links not followed).
fn tree_bytes(p: &Path) -> u64 {
    let Ok(md) = p.symlink_metadata() else { return 0 };
    if md.is_dir() {
        fs::read_dir(p).into_iter().flatten().flatten().map(|e| tree_bytes(&e.path())).sum()
    } else {
        md.len()
    }
}

/// Remove the build output (`build_output_dirs`) of every finished jail but the `keep` newest and the
/// `protected` ones (directory names). Best effort: errors are logged and skipped. Returns
/// (jails pruned, bytes freed).
pub fn prune_build_outputs(cfg: &Config, protected: &std::collections::HashSet<String>, keep: usize) -> (usize, u64) {
    let dir = jails_dir(cfg);
    let names: Vec<String> = fs::read_dir(&dir)
        .into_iter()
        .flatten()
        .flatten()
        .filter(|e| e.path().is_dir())
        .map(|e| e.file_name().to_string_lossy().into_owned())
        .collect();
    let (mut pruned, mut freed) = (0usize, 0u64);
    for name in select_prunable(&names, protected, keep) {
        let jail = dir.join(&name);
        let mut any = false;
        for d in build_output_dirs(cfg, &jail) {
            let b = tree_bytes(&d);
            match fs::remove_dir_all(&d) {
                Ok(()) => {
                    freed += b;
                    any = true;
                }
                Err(e) => {
                    // partly removed: count what is gone
                    freed += b.saturating_sub(tree_bytes(&d));
                    eprintln!("== pruning {}: {e} (skipped)", d.display());
                }
            }
        }
        if any {
            pruned += 1;
        }
    }
    (pruned, freed)
}

#[cfg(test)]
mod prune_tests {
    use super::*;
    use std::collections::HashSet;

    fn names(v: &[&str]) -> Vec<String> {
        v.iter().map(|s| s.to_string()).collect()
    }

    #[test]
    fn keeps_the_newest_and_the_protected() {
        let n = names(&["20261204-163613-opt58-claude", "20261203-010101-opt50-claude", "20261204-092347-opt55-claude", "20261204-114347-opt56-claude", "20261204-140805-opt57-claude"]);
        let held: HashSet<String> = ["20261203-010101-opt50-claude".to_string()].into();
        let p = select_prunable(&n, &held, 2);
        assert_eq!(p, names(&["20261204-092347-opt55-claude", "20261204-114347-opt56-claude"]));
        assert_eq!(select_prunable(&n, &HashSet::new(), 0).len(), 5);
        assert!(select_prunable(&n, &HashSet::new(), 5).is_empty());
        assert!(select_prunable(&n, &HashSet::new(), 9).is_empty());
        assert!(select_prunable(&[], &HashSet::new(), 2).is_empty());
    }

    #[test]
    fn prunes_build_output_only() {
        let root = std::env::temp_dir().join(format!("djinn-prune-test-{}", std::process::id()));
        let _ = fs::remove_dir_all(&root);
        let cd = root.join("crate");
        fs::create_dir_all(cd.join("src")).unwrap();
        fs::write(cd.join("Cargo.toml"), "[package]\nname = \"x-y\"\nversion = \"0.1.0\"\nedition = \"2021\"\n[package.metadata.djinn]\nspec = \"src/spec.rs\"\nnamespace = \"X\"\n").unwrap();
        fs::write(cd.join("src/spec.rs"), "").unwrap();
        let cfg = crate::config::load_config_with(&cd.join("Cargo.toml"), Some(Backend::Lean)).unwrap();
        let jails = jails_dir(&cfg);
        for j in ["20261201-000000-opt1-claude", "20261202-000000-opt2-claude", "20261203-000000-opt3-claude"] {
            let jd = jails.join(j);
            let jp = proofs_in(&cfg, &jd);
            fs::create_dir_all(jp.join(".lake").join("build").join("lib")).unwrap();
            fs::write(jp.join(".lake").join("build").join("lib").join("x.olean"), vec![0u8; 1000]).unwrap();
            fs::create_dir_all(jp.join(".lake").join("config")).unwrap();
            fs::write(jp.join("Proofs.lean"), "theorem t : True := trivial").unwrap();
            fs::create_dir_all(jd.join("target").join("release")).unwrap();
            fs::write(jd.join("target").join("CACHEDIR.TAG"), "Signature: 8a477f597d28d172789f06886806bc55").unwrap();
            fs::write(jd.join("target").join("release").join("a.rlib"), vec![0u8; 500]).unwrap();
            // not a Cargo target directory: kept
            fs::create_dir_all(jd.join("targets-notes")).unwrap();
            fs::create_dir_all(jd.join("src")).unwrap();
            fs::write(jd.join("src").join("lib.rs"), "").unwrap();
            fs::write(jd.join("ANALYSIS.md"), "a").unwrap();
        }
        let held: HashSet<String> = ["20261201-000000-opt1-claude".to_string()].into();
        let (k, b) = prune_build_outputs(&cfg, &held, 1);
        assert_eq!((k, b), (1, 1500 + 43));
        let j2 = jails.join("20261202-000000-opt2-claude");
        let jp2 = proofs_in(&cfg, &j2);
        assert!(!jp2.join(".lake").join("build").exists() && !j2.join("target").exists());
        assert!(jp2.join(".lake").join("config").is_dir() && jp2.join("Proofs.lean").is_file());
        assert!(j2.join("src").join("lib.rs").is_file() && j2.join("ANALYSIS.md").is_file() && j2.join("targets-notes").is_dir());
        for j in ["20261201-000000-opt1-claude", "20261203-000000-opt3-claude"] {
            assert!(jails.join(j).join("target").join("release").join("a.rlib").is_file());
        }
        // a second pass finds nothing left to prune
        assert_eq!(prune_build_outputs(&cfg, &held, 1), (0, 0));
        let _ = fs::remove_dir_all(&root);
    }
}

#[cfg(test)]
mod heldout_tests {
    use super::*;

    #[test]
    fn a_jail_bench_data_mirror_leaves_the_heldout_paths_out() {
        let d = std::env::temp_dir().join(format!("djinn-mirror-{}", std::process::id()));
        let _ = fs::remove_dir_all(&d);
        let real = d.join("bench-data");
        for p in ["bench/a", "heldout/h", "data/real/x", "data/heldout/y"] {
            fs::create_dir_all(real.join(p).parent().unwrap()).unwrap();
            fs::write(real.join(p), "1").unwrap();
        }
        fs::write(real.join("MANIFEST.tsv"), "m").unwrap();
        fs::write(real.join("gen-heldout.py"), "g").unwrap();
        let hidden: Vec<PathBuf> = ["heldout", "gen-heldout.py", "data/heldout"].iter().map(|r| real.join(r)).collect();
        let dst = d.join("jail").join("bench-data");
        mirror_without(&real, &dst, &hidden).unwrap();
        assert_eq!(fs::read_to_string(dst.join("bench/a")).unwrap(), "1");
        assert_eq!(fs::read_to_string(dst.join("MANIFEST.tsv")).unwrap(), "m");
        assert_eq!(fs::read_to_string(dst.join("data/real/x")).unwrap(), "1");
        assert!(!dst.join("heldout").exists() && !dst.join("gen-heldout.py").exists() && !dst.join("data/heldout").exists());
        // the directory holding a hidden path is a real directory, the rest are links
        assert!(!fs::symlink_metadata(dst.join("data")).unwrap().file_type().is_symlink());
        assert!(fs::symlink_metadata(dst.join("bench")).unwrap().file_type().is_symlink());
        let _ = fs::remove_dir_all(&d);
    }

    #[test]
    fn hand_backups_beside_the_sources_are_found() {
        let d = std::env::temp_dir().join(format!("djinn-backups-{}", std::process::id()));
        let _ = fs::remove_dir_all(&d);
        fs::create_dir_all(d.join("sub")).unwrap();
        for f in ["bench.rs", "bench.rs.before-contract-20261129", "lib.rs.bak", "sub/x.rs~", "sub/y.rs"] {
            fs::write(d.join(f), "").unwrap();
        }
        let mut b = src_backups(&d);
        b.sort();
        assert_eq!(b, vec![d.join("bench.rs.before-contract-20261129"), d.join("lib.rs.bak"), d.join("sub/x.rs~")]);
        let _ = fs::remove_dir_all(&d);
    }
}
