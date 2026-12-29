//! The Anneal backend's driver (docs/implementation-notes/ANNEAL.md): Anneal's Lean library as a
//! prebuilt Lake package, and the capture of the solution's MIR. Everything else — the
//! specification, the Lean project, the build, the audit — is the Lean backend's.

use crate::config::Config;
use crate::verify::{ambient_used, module_of, parse_spec, run, solution_fns, Log};
use djinn_syntax::emit_anneal::{self, MirCx};
use djinn_syntax::lower::Lowered;
use djinn_syntax::project::SpecFile;
use djinn_syntax::types::rust_type;
use djinn_syntax::{Kind, Program, RType, SeqKind};
use quote::ToTokens;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

/// The compiler `anneal-rustc-capture` is built against, and whose standard library it reads.
const TOOLCHAIN: &str = "nightly-2026-05-31";

/// The modules of Anneal the generated files and the proofs may import; with all they import.
const ROOTS: &[&str] = &["Trusted.MirSemantics", "Anneal.MirSymExec.V2", "Anneal.CallSummaryV2", "Anneal.LoopInvV2"];

/// The lakefile's name for the library, relative to the Lean project: a link to the prebuilt
/// package, so that the lakefile (which the build gate fingerprints) names no machine's paths.
pub const LINK: &str = ".lake/anneal";

/// The capture's functions, as `emit_cx` reads them back.
fn index_path(cfg: &Config) -> PathBuf {
    cfg.state_dir().join("captured.json")
}

/// The functions of the last capture (none before the first).
pub fn mir_cx(cfg: &Config) -> MirCx {
    let fns: BTreeMap<String, usize> = fs::read_to_string(index_path(cfg)).ok().and_then(|t| serde_json::from_str(&t).ok()).unwrap_or_default();
    // the index and the program it indexes are one thing
    if !cfg.lean_dir().join("Captured.lean").exists() {
        return MirCx::default();
    }
    MirCx { fns }
}

/// Remove the last capture and what was generated from it.
pub fn forget(cfg: &Config) {
    if cfg.is_anneal() {
        for f in [cfg.lean_dir().join("Captured.lean"), cfg.lean_dir().join("Views.lean"), index_path(cfg)] {
            let _ = fs::remove_file(f);
        }
    }
}

// ------------------------------------------------------------- the library

fn in_library(module: &str, root: &str) -> bool {
    module == root || module.strip_prefix(root).is_some_and(|r| r.starts_with('.'))
}

/// The sources of `ROOTS` and everything they import from Anneal: module → text.
fn library_sources(checkout: &Path) -> Result<BTreeMap<String, String>, String> {
    let mut out = BTreeMap::new();
    let mut todo: Vec<String> = ROOTS.iter().map(|s| s.to_string()).collect();
    while let Some(m) = todo.pop() {
        if out.contains_key(&m) {
            continue;
        }
        let base = if in_library(&m, "Trusted") { checkout.join("trusted").join("lean") } else { checkout.join("theory") };
        let p = base.join(format!("{}.lean", m.replace('.', "/")));
        let text = fs::read_to_string(&p).map_err(|e| format!("Anneal's Lean module `{m}`: {}: {e} (is `anneal` the root of an Anneal checkout?)", p.display()))?;
        for l in text.lines() {
            let mut w = l.split_whitespace().skip_while(|w| matches!(*w, "public" | "meta"));
            if w.next() == Some("import") {
                if let Some(i) = w.find(|w| *w != "all") {
                    if in_library(i, "Trusted") || in_library(i, "Anneal") {
                        todo.push(i.to_string());
                    }
                }
            }
        }
        out.insert(m, text);
    }
    Ok(out)
}

fn library_lakefile(modules: &BTreeMap<String, String>) -> String {
    let globs = |root: &str| modules.keys().filter(|m| in_library(m, root)).map(|m| format!(".one `{m}")).collect::<Vec<_>>().join(", ");
    format!(
        "import Lake\nopen Lake DSL\n\npackage anneal {{}}\n\n@[default_target] lean_lib Trusted where\n  globs := #[{}]\n\n@[default_target] lean_lib Anneal where\n  globs := #[{}]\n",
        globs("Trusted"),
        globs("Anneal")
    )
}

/// Where the prebuilt library of this configuration is: `~/.cache/djinn/anneal/<hash>`, the hash
/// of its sources and its toolchain (another checkout state is another directory).
pub fn library_dir(cfg: &Config) -> Result<PathBuf, String> {
    Ok(library(cfg)?.0)
}

type Library = (PathBuf, BTreeMap<String, String>, String);

fn library(cfg: &Config) -> Result<Library, String> {
    let checkout = cfg.anneal.as_ref().ok_or("the Anneal backend needs an Anneal checkout: set [package.metadata.djinn] anneal or DJINN_ANNEAL")?;
    let own = fs::read_to_string(checkout.join("trusted/lean/lean-toolchain")).map_err(|e| format!("{}: {e} (is `anneal` the root of an Anneal checkout?)", checkout.join("trusted/lean/lean-toolchain").display()))?;
    let own = own.trim().to_string();
    let aeneas = cfg.aeneas_lean.as_ref().and_then(|a| fs::read_to_string(cfg.proofs.join(a).join("lean-toolchain")).ok());
    if let Some(a) = aeneas {
        if a.trim() != own {
            return Err(format!("the Aeneas backend is built with {} and Anneal with {own}: one Lean project cannot use both; use versions of the two on the same Lean", a.trim()));
        }
    }
    let sources = library_sources(checkout)?;
    let mut all = format!("{own}\n{}", library_lakefile(&sources));
    for (m, t) in &sources {
        all.push_str(&format!("\n{m} {}\n{t}", t.len()));
    }
    let hash = djinn_syntax::sha256::hex(&djinn_syntax::sha256::sha256(all.as_bytes()));
    Ok((cfg.anneal_cache.join(&hash[..16]), sources, own))
}

/// The library, built (once per checkout state) and linked into the Lean project. It is built
/// beside its place and moved there when complete: a directory of that name is always whole.
/// The proofs' sandbox can read it and cannot write it.
pub fn link_library(cfg: &Config, log: &mut Log) -> Result<(), String> {
    let (dir, sources, toolchain) = library(cfg)?;
    if !dir.is_dir() {
        let tmp = cfg.anneal_cache.join(format!(".building-{}-{}", dir.file_name().unwrap_or_default().to_string_lossy(), std::process::id()));
        let _ = fs::remove_dir_all(&tmp);
        let w = |p: PathBuf, t: &str| -> Result<(), String> {
            fs::create_dir_all(p.parent().unwrap_or(&tmp)).map_err(|e| format!("{}: {e}", p.display()))?;
            fs::write(&p, t).map_err(|e| format!("{}: {e}", p.display()))
        };
        for (m, t) in &sources {
            w(tmp.join(format!("{}.lean", m.replace('.', "/"))), t)?;
        }
        w(tmp.join("lakefile.lean"), &library_lakefile(&sources))?;
        w(tmp.join("lean-toolchain"), &format!("{toolchain}\n"))?;
        w(tmp.join("lake-manifest.json"), "{\"version\": \"1.1.0\", \"packagesDir\": \".lake/packages\", \"packages\": [], \"name\": \"anneal\", \"lakeDir\": \".lake\"}\n")?;
        log.line(&format!("building Anneal's Lean library ({} modules) in {}: once per version of Anneal", sources.len(), dir.display()));
        let built = run(Command::new("lake").arg("build").current_dir(&tmp), "lake build (Anneal's library)", log);
        if let Err(e) = built {
            let _ = fs::remove_dir_all(&tmp);
            return Err(e);
        }
        if let Err(e) = fs::rename(&tmp, &dir) {
            let _ = fs::remove_dir_all(&tmp);
            // another run finished first: its copy is as good
            if !dir.is_dir() {
                return Err(format!("{}: {e}", dir.display()));
            }
        }
    }
    let link = cfg.proofs.join(LINK);
    make_link(&dir, &link)
}

/// `link` → `dir`; anything else there that is not a link is left alone and refused.
pub fn make_link(dir: &Path, link: &Path) -> Result<(), String> {
    match fs::symlink_metadata(link) {
        Ok(m) if m.file_type().is_symlink() => {
            if fs::read_link(link).is_ok_and(|t| t == dir) {
                return Ok(());
            }
            fs::remove_file(link).map_err(|e| format!("{}: {e}", link.display()))?;
        }
        Ok(_) => return Err(format!("{} is not the link `cargo djinn` makes; remove it", link.display())),
        Err(_) => {}
    }
    fs::create_dir_all(link.parent().unwrap_or(link)).map_err(|e| format!("{}: {e}", link.display()))?;
    std::os::unix::fs::symlink(dir, link).map_err(|e| format!("{}: {e}", link.display()))
}

// ------------------------------------------------------------- the capture

/// What the captured compilation decides differently from the crate's own build, or may: the
/// capture knows no `--cfg`, no feature and no environment, has debug assertions off, and
/// compiles a copy of the files. Code that can tell is refused.
fn build_dependent(ts: proc_macro2::TokenStream) -> Option<(String, usize)> {
    use proc_macro2::TokenTree as T;
    fn has(ts: &proc_macro2::TokenStream, name: &str) -> bool {
        ts.clone().into_iter().any(|t| match t {
            T::Ident(i) => i == name,
            T::Group(g) => has(&g.stream(), name),
            _ => false,
        })
    }
    fn walk(ts: proc_macro2::TokenStream, macros: bool) -> Option<(String, usize)> {
        let v: Vec<T> = ts.into_iter().collect();
        for (i, t) in v.iter().enumerate() {
            match t {
                T::Ident(id) => {
                    let n = id.to_string();
                    let n = n.trim_start_matches("r#");
                    // `#[cfg(test)]` is off in every build that is verified or shipped
                    let test = n == "cfg" && v.len() == 2 && matches!(v.get(i + 1), Some(T::Group(g)) if g.stream().to_string() == "test");
                    let always = matches!(n, "cfg" | "cfg_attr" | "cfg_select" | "option_env" | "Location") || n.starts_with("debug_assert");
                    // `file` and `env` are ordinary names unless a macro may be meant
                    let next = v.get(i + 1);
                    let invoked = matches!(next, Some(T::Punct(p)) if p.as_char() == '!') || matches!(next, Some(T::Ident(a)) if a == "as");
                    if (always && !test) || (matches!(n, "env" | "file") && (macros || invoked)) {
                        return Some((n.to_string(), id.span().start().line));
                    }
                }
                T::Group(g) => {
                    if let Some(r) = walk(g.stream(), macros) {
                        return Some(r);
                    }
                }
                _ => {}
            }
        }
        None
    }
    let macros = has(&ts, "macro_rules");
    walk(ts, macros)
}

/// The type of a parameter as the `fn` declares it.
fn param_type(d: &Lowered, n: &str, t: &RType) -> String {
    let is_mut = d.outputs.iter().any(|(o, _)| o == n);
    match t {
        RType::Seq(e, SeqKind::Slice) => format!("&{}[{}]", if is_mut { "mut " } else { "" }, rust_type(e)),
        _ if is_mut => format!("&mut {}", rust_type(t)),
        _ if d.impl_shared.iter().any(|s| s == n) => format!("&{}", rust_type(t)),
        _ => rust_type(t),
    }
}

/// A `fn` of the specification in the captured crate: what `djinn!` expands to.
fn stub(d: &Lowered) -> String {
    let ret = d.outputs.iter().find(|(n, _)| !d.impl_params.iter().any(|(p, _)| p == n));
    let params: Vec<String> = d.impl_params.iter().map(|(n, t)| format!("{n}: {}", param_type(d, n, t))).collect();
    let args: Vec<&str> = d.impl_params.iter().map(|(n, _)| n.as_str()).collect();
    format!(
        "pub fn {0}({1}){2} {{\n    crate::solution::{0}({3})\n}}\n",
        d.name,
        params.join(", "),
        ret.map(|(_, t)| format!(" -> {}", rust_type(t))).unwrap_or_default(),
        args.join(", ")
    )
}

/// The files of the captured crate, by path relative to its root. It is the crate's
/// specification modules and solution, verbatim, without the macros and the rest of the crate:
/// a solution that reaches for more does not compile there, and is not captured.
fn mirror(cfg: &Config, prog: &Program, lowered: &[Lowered], implemented: &[String]) -> Result<BTreeMap<String, String>, String> {
    let specs = cfg.specs();
    let mut out = BTreeMap::new();
    let mut root = String::from("//! The crate `cargo djinn` captures the MIR of (Anneal backend): generated, do not edit.\n#![allow(warnings)]\n\nextern crate alloc;\n\n");
    root.push_str(&crate::verify_verus::child_modules(&specs, None));
    root.push_str("\n#[forbid(unsafe_code)]\npub mod solution;\n\n");
    for f in &specs {
        let src = fs::read_to_string(&f.path).map_err(|e| format!("{}: {e}", f.path.display()))?;
        let file: syn::File = syn::parse_str(&src).map_err(|e| format!("{}: {e}", cfg.rel(&f.path)))?;
        let mut text = String::new();
        for item in &file.items {
            let keep = match item {
                syn::Item::Use(u) => !matches!(&u.tree, syn::UseTree::Path(p) if p.ident == "djinn" || p.ident.to_string().starts_with("djinn_")),
                syn::Item::Struct(s) => !prog.types.ghost.contains(&s.ident.to_string()),
                // in the crate root: the bench workload, tests and the other modules stay out
                syn::Item::Enum(_) | syn::Item::Const(_) | syn::Item::Impl(_) | syn::Item::Type(_) => true,
                // a `fn` with a body is an ambient function
                syn::Item::Fn(func) => f.module.is_some() || ambient_used(prog).contains(&func.sig.ident.to_string()),
                _ => false,
            };
            if !keep {
                continue;
            }
            let ts = item.to_token_stream();
            if let Some((what, _)) = build_dependent(ts.clone()) {
                if what == "cfg" || what == "cfg_attr" {
                    return Err(format!("FAIL: {} uses `{what}`: the Anneal backend's capture of the MIR has no features or other configuration, so it cannot tell which code the crate compiles", cfg.rel(&f.path)));
                }
            }
            text.push_str(&ts.to_string());
            text.push_str("\n\n");
        }
        for d in lowered.iter().filter(|d| d.dep.is_none() && d.kind == Kind::Func && implemented.contains(&d.name) && spec_of(&specs, prog, &d.name) == Some(f)) {
            text.push_str(&stub(d));
            text.push('\n');
        }
        match &f.module {
            Some(m) => {
                let children = crate::verify_verus::child_modules(&specs, Some(m));
                out.insert(format!("{}.rs", m.replace("::", "/")), format!("{children}\n{text}"));
            }
            None => root.push_str(&text),
        }
    }
    root.push_str(&reexports(cfg, &specs));
    out.insert("lib.rs".into(), root);
    let sol = cfg.solution_dir();
    for f in crate::verify::all_files(&sol) {
        let text = fs::read_to_string(&f).map_err(|e| format!("{}: {e}", cfg.rel(&f)))?;
        let ts: proc_macro2::TokenStream = text.parse().map_err(|e| format!("FAIL: {}: {e}", cfg.rel(&f)))?;
        if let Some((what, line)) = build_dependent(ts) {
            return Err(format!(
                "FAIL: {}:{line} uses `{what}`: the Anneal backend captures the MIR of a separate compilation, without the crate's features and environment and with debug assertions off; code that depends on them could differ from what is verified. Write the solution without it",
                cfg.rel(&f)
            ));
        }
        let rel = f.strip_prefix(&sol).unwrap_or(&f).to_string_lossy().into_owned();
        out.insert(format!("solution/{rel}"), text);
    }
    Ok(out)
}

fn spec_of<'a>(specs: &'a [SpecFile], prog: &Program, name: &str) -> Option<&'a SpecFile> {
    let m = module_of(specs, prog, name);
    specs.iter().find(|f| f.module == m)
}

/// The crate root's `use`s of specification modules: the solution may name what they bring.
fn reexports(cfg: &Config, specs: &[SpecFile]) -> String {
    let Some(root) = ["src/lib.rs", "src/main.rs"].iter().map(|f| cfg.crate_dir.join(f)).find(|p| p.exists()) else { return String::new() };
    let Some(file) = fs::read_to_string(root).ok().and_then(|t| syn::parse_file(&t).ok()) else { return String::new() };
    let modules: BTreeSet<&str> = specs.iter().filter_map(|f| f.module.as_deref()).filter_map(|m| m.split("::").next()).collect();
    let mut out = String::new();
    for item in &file.items {
        let syn::Item::Use(u) = item else { continue };
        let mut tree = &u.tree;
        while let syn::UseTree::Path(p) = tree {
            if p.ident != "self" && p.ident != "crate" {
                break;
            }
            tree = &p.tree;
        }
        if matches!(tree, syn::UseTree::Path(p) if modules.contains(p.ident.to_string().as_str())) {
            out.push_str(&format!("{}\n", item.to_token_stream()));
        }
    }
    out
}

/// Does the crate root define macros? Its modules would see them; the copy's would not.
fn root_macros(cfg: &Config) -> bool {
    ["src/lib.rs", "src/main.rs"]
        .iter()
        .filter_map(|f| fs::read_to_string(cfg.crate_dir.join(f)).ok())
        .filter_map(|t| syn::parse_file(&t).ok())
        .any(|f| f.items.iter().any(|i| matches!(i, syn::Item::Macro(m) if m.ident.is_some())))
}

/// The target the capture compiles for: this machine's, as cargo's default is.
fn host() -> String {
    format!("{}-{}", std::env::consts::ARCH, if cfg!(target_os = "macos") { "apple-darwin" } else { "unknown-linux-gnu" })
}

/// The sysroot of `TOOLCHAIN`: configured, or rustup's.
fn sysroot(cfg: &Config) -> Result<PathBuf, String> {
    if let Some(s) = &cfg.anneal_sysroot {
        return Ok(s.clone());
    }
    let hint = format!("install it (`rustup toolchain install {TOOLCHAIN} --component rustc-dev llvm-tools rust-src`) or set [package.metadata.djinn] anneal_sysroot / DJINN_ANNEAL_SYSROOT");
    let out = Command::new("rustup").args(["run", TOOLCHAIN, "rustc", "--print", "sysroot"]).output().map_err(|e| format!("the toolchain `{TOOLCHAIN}` of Anneal's capture: rustup: {e}; {hint}"))?;
    let p = String::from_utf8_lossy(&out.stdout).trim().to_string();
    if !out.status.success() || p.is_empty() {
        return Err(format!("the toolchain `{TOOLCHAIN}` of Anneal's capture is not installed; {hint}"));
    }
    Ok(PathBuf::from(p))
}

/// What the capture refused, from its JSON diagnostic (or its raw output).
fn refusal(out: &str) -> String {
    for l in out.lines() {
        let Some(v) = l.find('{').and_then(|i| serde_json::from_str::<serde_json::Value>(&l[i..]).ok()) else { continue };
        if let Some(m) = v["message"].as_str().or(v["diagnostic"].as_str()).or(v["error"].as_str()) {
            return m.to_string();
        }
    }
    let lines: Vec<&str> = out.lines().filter(|l| !l.trim().is_empty()).collect();
    lines[lines.len().saturating_sub(40)..].join("\n")
}

/// The implemented functions' MIR: `Captured.lean`, and which body is whose. Runs after Charon
/// and Aeneas, on the same sources (`verify` checks that they did not change meanwhile).
pub fn capture(cfg: &Config, log: &mut Log) -> Result<(), (String, String)> {
    let fail = |e: String| ("capture".to_string(), e);
    let lean = cfg.lean_dir().join("Captured.lean");
    // nothing of an earlier capture survives a failure of this one
    forget(cfg);
    if let Some(d) = cfg.deps.first() {
        return Err(fail(format!("FAIL: the Anneal backend does not support Djinn dependencies yet (the crate depends on `{}`); use the Lean backend", d.name)));
    }
    if root_macros(cfg) {
        return Err(fail("FAIL: the crate root defines macros (`macro_rules!`), which the solution could use and the Anneal backend's capture does not see; move them to a module".into()));
    }
    let prog = parse_spec(cfg).map_err(fail)?;
    let lowered = crate::verify::lower_spec(cfg).map_err(fail)?;
    let have = solution_fns(cfg);
    let decls: Vec<&Lowered> = lowered.iter().filter(|d| d.kind == Kind::Func && d.dep.is_none() && have.contains(&d.name)).collect();
    let bad: Vec<String> = decls.iter().flat_map(|d| emit_anneal::unsupported(d, &prog.types, &cfg.ns).into_iter().map(|w| format!("`{}`: {w}", d.name))).collect();
    if !bad.is_empty() {
        return Err(fail(format!("FAIL: the Anneal backend cannot state the correctness of these functions:\n  {}", bad.join("\n  "))));
    }
    if decls.is_empty() {
        return Ok(());
    }
    let names: Vec<String> = decls.iter().map(|d| d.name.clone()).collect();
    let src = cfg.state_dir().join("mirror");
    let out = cfg.state_dir().join("capture");
    for d in [&src, &out] {
        let _ = fs::remove_dir_all(d);
    }
    let files = mirror(cfg, &prog, &lowered, &names).map_err(fail)?;
    for (rel, text) in &files {
        let p = src.join(rel);
        fs::create_dir_all(p.parent().unwrap_or(&src)).map_err(|e| fail(format!("{}: {e}", p.display())))?;
        fs::write(&p, text).map_err(|e| fail(format!("{}: {e}", p.display())))?;
    }
    let tc = sysroot(cfg).map_err(fail)?;
    let mut cmd = Command::new(&cfg.anneal_capture);
    cmd.arg("capture").arg("--source-root").arg(&src).arg("--crate-root").arg(src.join("lib.rs"));
    cmd.args(["--crate-name", &cfg.crate_name.replace('-', "_"), "--crate-type", "lib", "--panic", "abort", "--edition", &cfg.edition]);
    cmd.args(["--target", &host(), "--overflow-checks", "--shard-min-bodies", "1000000"]);
    cmd.arg("--out-dir").arg(&out).arg("--sysroot").arg(&tc);
    for rel in files.keys() {
        cmd.arg("--source-file").arg(src.join(rel));
    }
    for n in &names {
        cmd.args(["--select", &format!("solution::{n}")]);
    }
    // the capture reads no environment: the crate's build must not either (`build_dependent`)
    let path = std::env::var_os("PATH").unwrap_or_default();
    cmd.env_clear().env("PATH", path).env("LD_LIBRARY_PATH", tc.join("lib")).current_dir(&src);
    let (ok, text) = crate::verify::run_capture(&mut cmd, "anneal-rustc-capture", log).map_err(|e| fail(format!("{e} (set [package.metadata.djinn] anneal_capture or DJINN_ANNEAL_CAPTURE to Anneal's `anneal-rustc-capture`)")))?;
    if !ok {
        return Err(fail(format!("FAIL: Anneal's capture refuses the solution (the copy of the crate it compiles is {}):\n{}", cfg.rel(&src), refusal(&text))));
    }
    let program = fs::read_to_string(out.join("Captured.lean")).map_err(|e| fail(format!("{}: {e}", out.join("Captured.lean").display())))?;
    let json: serde_json::Value = fs::read_to_string(out.join("capture.json")).map_err(|e| e.to_string()).and_then(|t| serde_json::from_str(&t).map_err(|e| e.to_string())).map_err(|e| fail(format!("capture.json: {e}")))?;
    let fns = captured_fns(&json, &program, &names).map_err(fail)?;
    fs::create_dir_all(cfg.lean_dir()).map_err(|e| fail(e.to_string()))?;
    fs::write(&lean, program).map_err(|e| fail(format!("{}: {e}", lean.display())))?;
    fs::write(index_path(cfg), serde_json::to_string(&fns).unwrap_or_default()).map_err(|e| fail(e.to_string()))?;
    log.line(&format!("captured the MIR of {} function(s): {}", names.len(), names.join(", ")));
    Ok(())
}

/// Which body of the capture is whose: every function asked for, exactly once, and nothing the
/// capture could not represent.
fn captured_fns(json: &serde_json::Value, program: &str, names: &[String]) -> Result<BTreeMap<String, usize>, String> {
    // reaching one is a fault in the semantics, so a proof would fail anyway; this says why
    if program.contains("Kind.unsupported") || json["unsupported"].as_array().map_or(true, |a| !a.is_empty()) {
        return Err(format!("FAIL: the solution's MIR holds what Anneal's semantics do not cover (such as `std::process::exit`): {}", json["unsupported"]));
    }
    let mut fns = BTreeMap::new();
    for s in json["selected"].as_array().into_iter().flatten() {
        let (Some(p), Some(i)) = (s["path"].as_str().and_then(|p| p.strip_prefix("solution::")), s["body_index"].as_u64()) else {
            return Err(format!("capture.json: unexpected selection {s}"));
        };
        if fns.insert(p.to_string(), i as usize).is_some() {
            return Err(format!("capture.json: `{p}` is selected twice"));
        }
    }
    if !fns.keys().eq(names.iter().collect::<BTreeSet<_>>()) {
        return Err(format!("capture.json: selected {:?}, asked for {names:?}", fns.keys().collect::<Vec<_>>()));
    }
    Ok(fns)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn dep(s: &str) -> Option<String> {
        build_dependent(s.parse().unwrap()).map(|x| x.0)
    }

    #[test]
    fn code_that_can_tell_the_capture_from_the_build() {
        for (src, what) in [
            ("fn f() { debug_assert!(false); }", "debug_assert"),
            ("fn f() { debug_assert_eq!(1, 2); }", "debug_assert_eq"),
            ("#[cfg(feature = \"x\")] fn f() {}", "cfg"),
            ("#[cfg_attr(test, inline)] fn f() {}", "cfg_attr"),
            ("fn f() -> bool { cfg!(debug_assertions) }", "cfg"),
            ("fn f() -> bool { r#cfg!(test) }", "cfg"),
            ("fn f() -> usize { file!().len() }", "file"),
            ("use std::file as g;", "file"),
            ("macro_rules! m { ($x:ident) => { $x!() } } fn f() -> usize { m!(file).len() }", "file"),
            ("fn f() -> bool { option_env!(\"X\").is_some() }", "option_env"),
        ] {
            assert_eq!(dep(src).as_deref(), Some(what), "{src}");
        }
        for src in ["fn f(file: u8, env: u8) -> u8 { file + env }", "#[cfg(test)] mod tests { }", "fn f() { assert!(true) }"] {
            assert_eq!(dep(src), None, "{src}");
        }
    }

    #[test]
    fn the_capture_is_exactly_what_was_asked_for() {
        let sel = |v: &[(&str, u64)]| serde_json::json!({"unsupported": [], "selected": v.iter().map(|(p, i)| serde_json::json!({"path": p, "body_index": i})).collect::<Vec<_>>()});
        let names = ["b".to_string(), "a".to_string()];
        let ok = captured_fns(&sel(&[("solution::a", 0), ("solution::b", 3)]), "", &names).unwrap();
        assert_eq!((ok["a"], ok["b"]), (0, 3));
        assert!(captured_fns(&sel(&[("solution::a", 0)]), "", &names).is_err());
        assert!(captured_fns(&sel(&[("solution::a", 0), ("other::b", 3)]), "", &names).is_err());
        assert!(captured_fns(&sel(&[("solution::a", 0), ("solution::a", 1), ("solution::b", 3)]), "", &names).is_err());
        assert!(captured_fns(&sel(&[("solution::a", 0), ("solution::b", 3)]), "TerminatorKind.unsupported", &names).is_err());
        assert!(captured_fns(&serde_json::json!({"selected": []}), "", &[]).is_err(), "no `unsupported` list: another format");
    }

    #[test]
    fn the_refusal_is_the_diagnostic() {
        assert_eq!(refusal("{\"kind\":\"x\",\"message\":\"no `String`\"}\n"), "no `String`");
        assert_eq!(refusal("\nplain\n"), "plain");
    }

    #[test]
    fn a_link_is_replaced_and_a_directory_is_not() {
        let d = std::env::temp_dir().join(format!("djinn-anneal-link-{}", std::process::id()));
        let _ = fs::remove_dir_all(&d);
        fs::create_dir_all(d.join("a")).unwrap();
        fs::create_dir_all(d.join("b")).unwrap();
        make_link(&d.join("a"), &d.join("p/.lake/anneal")).unwrap();
        make_link(&d.join("b"), &d.join("p/.lake/anneal")).unwrap();
        assert_eq!(fs::read_link(d.join("p/.lake/anneal")).unwrap(), d.join("b"));
        assert!(make_link(&d.join("a"), &d.join("b")).is_err());
        let _ = fs::remove_dir_all(&d);
    }
}
