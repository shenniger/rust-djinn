//! The compile-time gate: a `fn` of the specification compiles only if the
//! verifier's report (`<work_dir>/report.toml`) says it is implemented and
//! every obligation of it and of what it uses is proved, and if its tokens
//! (and those of what it uses) are the ones that were verified. Otherwise
//! the expansion carries a `compile_error!` at the function's name.
//!
//! Exempt: the verifier's own build (`DJINN_VERIFYING`), builds inside a
//! jail (`in_jail` in the crate metadata), Clippy (`CLIPPY_ARGS` in a `clippy-driver` process), and
//! anything run with `DJINN_GATE=off` (the shipped rust-analyzer configs).

use djinn_syntax::cfg::{self, Features};
use djinn_syntax::project::{index, stale, Backend, Entry};
use djinn_syntax::{Decl, Kind};
use quote::{quote, quote_spanned};
use std::collections::{BTreeSet, HashMap, HashSet};
use std::fs;
use std::path::PathBuf;

pub(crate) struct Project {
    /// The specification files (see `djinn_syntax::project::spec_files`).
    pub(crate) specs: Vec<PathBuf>,
    pub(crate) solution: PathBuf,
    /// Active Cargo features for the crate currently being compiled.
    pub(crate) features: Features,
    /// The crate directory, the Lean project and the namespace: where the
    /// proof files the report's fingerprint covers live.
    dir: PathBuf,
    /// The proof project of the backend the last report records.
    proofs: PathBuf,
    backend: Backend,
    ns: String,
    report: PathBuf,
    report_rel: String,
    in_jail: bool,
    /// `checked_calls = false` in the metadata: no `<f>_pre` / `<f>_checked`
    /// companions (the default is to emit them; see `lib.rs::companions`).
    pub(crate) checked_calls: bool,
    /// The crate reaches the macros as `djinn = { package = "djinn-macros" }`:
    /// `::djinn` is then the proc-macro crate, without `PreconditionFailed`.
    pub(crate) djinn_is_macros: bool,
    /// The Djinn dependencies' specifications (MODULES.md), for resolving
    /// `dep::name` and `use dep::name;` and for the staleness closure.
    pub(crate) deps: Vec<djinn_syntax::DepSources>,
    /// The Djinn dependencies (any depth) whose specification macros
    /// produce, each with its report: their declarations count as their
    /// report recorded them (`check`).
    pub(crate) dep_reports: Vec<(String, PathBuf)>,
}

impl Project {
    /// What to run to make the gate pass. The Lean and Verus backends have an
    /// agent loop; the Rocq backend's obligations are proved by hand.
    fn remedy(&self) -> &'static str {
        match self.backend {
            Backend::Rocq => "`cargo djinn verify` after proving the obligations in djinn/rocq/proofs/Proofs.v",
            _ => "`cargo djinn implement`",
        }
    }
}

pub(crate) fn project() -> Option<Project> {
    project_with(true)
}

/// `project` without the Djinn dependencies (`deps` and `dep_reports`
/// empty): what checking a macro's piece needs — the report and the gate's
/// switches — without `cargo metadata` and a walk of every dependency's
/// sources, which a crate with many pieces would repeat per piece.
pub(crate) fn project_lite() -> Option<Project> {
    project_with(false)
}

fn project_with(with_deps: bool) -> Option<Project> {
    let dir = PathBuf::from(std::env::var("CARGO_MANIFEST_DIR").ok()?);
    // a packaged crate's settings are its verified manifest's (`project::manifest_text`)
    let text = djinn_syntax::project::manifest_text(&dir)?;
    let toml: toml::Value = toml::from_str(&text).ok()?;
    // the same table `cargo djinn` resolves its profile from
    let ftable = cfg::feature_table(&toml);
    let declared: BTreeSet<String> = ftable.keys().cloned().collect();
    let default_features = cfg::resolve_features(&ftable, false, &[]);
    // Before `cargo djinn translate` writes `build.rs` (or if a crate has its
    // own build script without the `DJINN_ACTIVE_FEATURES` line), assume
    // default features.
    // a feature the verified files do not test selects no profile (`cfg::profile_features`)
    let spec_manual: Option<Vec<String>> = match toml.get("package").and_then(|p| p.get("metadata")).and_then(|m| m.get("djinn")).and_then(|d| d.get("spec")) {
        Some(toml::Value::String(p)) => Some(vec![p.clone()]),
        Some(toml::Value::Array(a)) => Some(a.iter().filter_map(|x| x.as_str().map(|s| s.to_string())).collect()),
        _ => None,
    };
    let base_work_for_tests = dir.join(toml.get("package").and_then(|p| p.get("metadata")).and_then(|m| m.get("djinn")).and_then(|d| d.get("work_dir")).and_then(|v| v.as_str()).unwrap_or("djinn"));
    let tested = cfg::tested_features(&dir, spec_manual.as_deref(), &base_work_for_tests);
    let active_features = cfg::profile_features(&ftable, &default_features, cfg::features_from_cargo_env(&declared).unwrap_or_else(|| default_features.clone()), &tested);
    let profile_sub = cfg::profile_subdir(&active_features, &default_features);

    let meta = toml.get("package").and_then(|p| p.get("metadata")).and_then(|m| m.get("djinn")).cloned().unwrap_or(toml::Value::Table(Default::default()));
    let get = |k: &str| meta.get(k).and_then(|v| v.as_str()).map(|s| s.to_string());
    let base_work = dir.join(get("work_dir").unwrap_or_else(|| "djinn".into()));
    let work = match &profile_sub {
        Some(sub) => base_work.join(sub),
        None => base_work,
    };
    let manual: Option<Vec<String>> = match meta.get("spec") {
        Some(toml::Value::String(p)) => Some(vec![p.clone()]),
        Some(toml::Value::Array(a)) => Some(a.iter().filter_map(|x| x.as_str().map(|s| s.to_string())).collect()),
        _ => None,
    };
    // the backend the build is for: `DJINN_BACKEND` (cargo djinn exports it),
    // the metadata's, else the one whose report exists (Backend::resolve);
    // each backend has its own solution and report
    let verus_dir = work.join(get("verus_dir").unwrap_or_else(|| "verus".into()));
    let backend = Backend::resolve(std::env::var("DJINN_BACKEND").ok().as_deref(), get("backend").as_deref(), &work, &verus_dir).unwrap_or(Backend::Lean);
    let report_path = backend.report_path(&work, &verus_dir);
    let proofs = match backend {
        Backend::Lean => match (&profile_sub, get("proofs")) {
            (None, Some(p)) => dir.join(p),
            _ => work.join("proofs"),
        },
        Backend::Verus => verus_dir.clone(),
        Backend::Rocq => Backend::rocq_proofs(&work),
    };
    let name = toml.get("package").and_then(|p| p.get("name")).and_then(|v| v.as_str()).unwrap_or_default();
    let ns = djinn_syntax::project::namespace(get("namespace").as_deref(), name);
    // the Djinn dependencies: from `cargo djinn`'s cache when it is current,
    // else from `cargo metadata` (a crate without dependencies asks nothing)
    let mut dep_list = if with_deps { djinn_syntax::project::deps(&dir, Some(&dir.join(".djinnscratch"))).unwrap_or_default() } else { Vec::new() };
    // a dependency whose own files call macros: what it was verified with is
    // its report (its own gate holds its expansion to it); its names are read
    // from the synthetic files `cargo djinn` last wrote for it
    // (`.djinnscratch/expand/deps/<dep>/`, docs/implementation-notes/MACROS.md), where there are some
    let mut dep_reports = Vec::new();
    fn walk(ds: &mut [djinn_syntax::project::Dep], expanded: &std::path::Path, out: &mut Vec<(String, PathBuf)>) {
        for d in ds {
            let features: Features = d.features.iter().cloned().collect();
            let names: Vec<String> = d.deps.iter().map(|x| x.name.clone()).collect();
            if djinn_syntax::project::uses_macros(&d.dir, &d.specs, &features, &names) {
                out.push((d.name.clone(), d.work_dir.join("report.toml")));
                // `specs.json`: the files `cargo djinn expand` read it from, with their modules
                let listed: Option<Vec<djinn_syntax::project::SpecFile>> = fs::read_to_string(expanded.join(&d.name).join("specs.json"))
                    .ok()
                    .and_then(|t| serde_json::from_str::<Vec<serde_json::Value>>(&t).ok())
                    .map(|v| v.iter().filter_map(|x| Some(djinn_syntax::project::SpecFile { path: PathBuf::from(x.get("path")?.as_str()?), module: x.get("module").and_then(|m| m.as_str()).map(|m| m.to_string()) })).collect());
                if let Some(l) = listed.filter(|l| l.iter().all(|f| f.path.is_file())) {
                    d.specs = l;
                }
            }
            walk(&mut d.deps, expanded, out);
        }
    }
    walk(&mut dep_list, &dir.join(".djinnscratch").join("expand").join("deps"), &mut dep_reports);
    let deps = djinn_syntax::project::dep_sources(&dep_list).unwrap_or_default();
    Some(Project {
        deps,
        dep_reports,
        proofs,
        backend,
        ns,
        dir: dir.clone(),
        specs: djinn_syntax::project::spec_files(&dir, manual.as_deref()).into_iter().map(|f| f.path).collect(),
        solution: backend.solution_dir(&work, &verus_dir),
        features: active_features,
        report_rel: report_path.strip_prefix(&dir).unwrap_or(&report_path).to_string_lossy().into_owned(),
        report: report_path,
        // only a copy `cargo djinn` made under a crate's state directory (a jail, a build slot) is exempt: the
        // real crate claiming `in_jail` would switch its own gate off
        in_jail: meta.get("in_jail").and_then(|v| v.as_bool()).unwrap_or(false) && under_state_dir(&dir),
        checked_calls: meta.get("checked_calls").and_then(|v| v.as_bool()).unwrap_or(true),
        djinn_is_macros: toml.get("dependencies").and_then(|d| d.get("djinn")).and_then(|d| d.get("package")).and_then(|p| p.as_str()) == Some("djinn-macros"),
    })
}

/// Is `dir` inside a crate's state directory (`.djinnscratch/`), where `cargo djinn` makes its jails and build
/// slots?
fn under_state_dir(dir: &std::path::Path) -> bool {
    dir.components().any(|c| c.as_os_str() == ".djinnscratch")
}

impl Project {
    /// The specification files' texts (`None` if one cannot be read).
    pub(crate) fn texts(&self) -> Option<Vec<String>> {
        self.specs.iter().map(|p| fs::read_to_string(p).ok()).collect()
    }
}

fn gate_off(p: &Project) -> bool {
    p.in_jail || env_off()
}

/// The gate's environment switches (`DJINN_GATE=off`, the verifier's own build, Clippy).
fn env_off() -> bool {
    let off = |k: &str| std::env::var(k).map(|v| matches!(v.as_str(), "off" | "0" | "false")).unwrap_or(false);
    off("DJINN_GATE") || std::env::var_os("DJINN_VERIFYING").is_some() || under_clippy()
}

/// Is this expansion part of a Clippy run? `cargo clippy` sets `CLIPPY_ARGS` and runs the crate
/// through `clippy-driver`, which then is the process this macro runs in. The variable alone
/// (`CLIPPY_ARGS=1 cargo build`) is not Clippy: rustc compiles the crate, gate on.
fn under_clippy() -> bool {
    std::env::var_os("CLIPPY_ARGS").is_some()
        && std::env::current_exe().ok().and_then(|p| p.file_stem().map(|s| s.to_string_lossy().into_owned())).is_some_and(|n| n == "clippy-driver")
}

/// Without a readable manifest the gate cannot know the crate or its report: it refuses (fail
/// closed), unless switched off.
fn no_project() -> proc_macro2::TokenStream {
    if env_off() {
        return proc_macro2::TokenStream::new();
    }
    let msg = "djinn: the build gate cannot read the crate's manifest (CARGO_MANIFEST_DIR/Cargo.toml), so it cannot check the crate against its verification; build with cargo (or DJINN_GATE=off for tooling that needs no verified build)";
    quote! { compile_error!(#msg); }
}

/// The fingerprint of the crate's verified files (`project::evidence`), computed once per compiler
/// process (every `djinn!` block of the crate asks for it; SHA-256 over large proof trees is not
/// free in an unoptimised proc macro).
fn evidence_cached(p: &Project) -> Result<djinn_syntax::project::Evidence, String> {
    use std::sync::{Mutex, OnceLock};
    type Key = (PathBuf, PathBuf, PathBuf, String, Backend);
    static CACHE: OnceLock<Mutex<HashMap<Key, Result<djinn_syntax::project::Evidence, String>>>> = OnceLock::new();
    let key: Key = (p.dir.clone(), p.solution.clone(), p.proofs.clone(), p.ns.clone(), p.backend);
    let cache = CACHE.get_or_init(|| Mutex::new(HashMap::new()));
    let mut c = cache.lock().unwrap_or_else(|e| e.into_inner());
    c.entry(key).or_insert_with(|| djinn_syntax::project::evidence(&p.dir, &p.solution, &p.proofs, &p.ns, p.backend)).clone()
}

/// The last verify's report.
struct Report {
    entries: HashMap<String, Entry>,
    /// Per declaration its `ok` verdict with the reasons it is not ok.
    verdicts: HashMap<String, (bool, Vec<String>)>,
    /// The canonical text of every macro expansion (`djinn::stmts!` /
    /// `djinn::expr!` piece) the verified declarations were filled with.
    pieces: Vec<String>,
    /// The declarations macros generated (`generated` in the report): their
    /// text is in no specification file.
    generated: HashSet<String>,
}

fn read_report(p: &Project) -> Option<Report> {
    let text = fs::read_to_string(&p.report).ok()?;
    let v: toml::Value = toml::from_str(&text).ok()?;
    let mut entries = HashMap::new();
    let mut verdicts = HashMap::new();
    let mut pieces = Vec::new();
    let mut generated = HashSet::new();
    let evidence = v.get("run").and_then(|r| r.get("evidence")).and_then(|x| x.as_str()).unwrap_or("").to_string();
    verdicts.insert(EVIDENCE.to_string(), (true, vec![evidence]));
    for d in v.get("decl").and_then(|d| d.as_array()).into_iter().flatten() {
        let name = d.get("name").and_then(|x| x.as_str()).unwrap_or("").to_string();
        let kind = d.get("kind").and_then(|x| x.as_str()).unwrap_or("func").to_string();
        // as the macro sees the declaration: the macro calls it hoists unexpanded
        let tokens = d.get("written").or_else(|| d.get("tokens")).and_then(|x| x.as_str()).unwrap_or("").to_string();
        // a piece counts only as the expansion of a declaration the report accepts: a `fn` that
        // failed (or was never implemented) lends its pieces to no other declaration
        let lends = kind != "func" || (d.get("ok").and_then(|x| x.as_bool()).unwrap_or(false) && d.get("implemented").and_then(|x| x.as_bool()).unwrap_or(false));
        if lends {
            pieces.extend(d.get("pieces").and_then(|x| x.as_array()).into_iter().flatten().filter_map(|x| x.as_str().map(|s| s.to_string())));
        }
        if d.get("generated").and_then(|x| x.as_bool()).unwrap_or(false) {
            generated.insert(name.clone());
        }
        let uses: Vec<String> = d.get("uses").and_then(|x| x.as_array()).into_iter().flatten().filter_map(|x| x.as_str().map(|s| s.to_string())).collect();
        let ok = d.get("ok").and_then(|x| x.as_bool()).unwrap_or(false);
        let implemented = d.get("implemented").and_then(|x| x.as_bool()).unwrap_or(false);
        let mut problems = Vec::new();
        if !implemented {
            problems.push("not implemented".to_string());
        }
        if let Some(obs) = d.get("obligations").and_then(|x| x.as_table()) {
            let mut keys: Vec<&String> = obs.keys().collect();
            keys.sort();
            for k in keys {
                let st = obs[k].as_str().unwrap_or("?");
                if st != "proved" {
                    problems.push(format!("{name}.{k}: {st}"));
                }
            }
        }
        entries.insert(name.clone(), Entry { name: name.clone(), kind, tokens, uses });
        verdicts.insert(name, (ok, problems));
    }
    Some(Report { entries, verdicts, pieces, generated })
}

/// Charon's rustc pass must see only the stubs: the gate's file trackers
/// would become Lean constants holding the whole report as a byte array.
/// Only the one variable `charon cargo` hands its driver (`CHARON_ARGS`)
/// counts, and the expansion still tracks it ([`charon_tracker`]): a build
/// made with it set is redone by cargo once it is unset, so an artifact
/// compiled without the gate is never reused by an ordinary build.
fn under_charon() -> bool {
    std::env::var_os(CHARON_VAR).is_some()
}

const CHARON_VAR: &str = "CHARON_ARGS";

/// `option_env!` of [`CHARON_VAR`]: cargo records the variable as an input of the crate.
fn charon_tracker() -> proc_macro2::TokenStream {
    quote! { const _: Option<&str> = option_env!(#CHARON_VAR); }
}

/// What a `djinn::stmts!` / `djinn::expr!` piece expands to in an ordinary
/// build: a `compile_error!` when the gate is on and the last verify filled
/// no macro call with this text. The `djinn!` macro sees a declaration with
/// its macro calls unexpanded; this is where a change in what such a call
/// expands to (a macro's definition edited) stops the build, as a change in
/// the declaration itself does. No trackers: a piece is the expansion of a
/// call some `djinn!` block of the same crate hoisted, and that block's
/// `check` emits them. Only the report is read (`project_lite`): a crate
/// with many pieces would otherwise load its dependencies once per piece.
pub fn check_piece(kind: &str, canonical: &str) -> proc_macro2::TokenStream {
    let mut out = proc_macro2::TokenStream::new();
    if under_charon() {
        return out;
    }
    let Some(p) = project_lite() else { return no_project() };
    if gate_off(&p) {
        return out;
    }
    let shown = if canonical.len() > 120 { format!("{} …", &canonical[..canonical.char_indices().take_while(|(i, _)| *i < 120).last().map(|(i, c)| i + c.len_utf8()).unwrap_or(0)]) } else { canonical.to_string() };
    let msg = match read_report(&p) {
        Some(r) if r.pieces.iter().any(|x| x == canonical) => return out,
        Some(_) => format!("djinn: this macro's expansion (`djinn::{kind}! {{ {shown} }}`) is not the one the declaration using it was verified with ({}); run {}", p.report_rel, p.remedy()),
        None => format!("djinn: this macro's expansion (`djinn::{kind}! {{ {shown} }}`): the crate has not been verified (no {}); run {}", p.report_rel, p.remedy()),
    };
    out.extend(quote! { compile_error!(#msg); });
    out
}

/// The verdicts map's entry for the report's fingerprint (no declaration has this name).
const EVIDENCE: &str = " evidence";

/// Tokens to prepend to a block's expansion: dependency trackers, and one
/// `compile_error!` per `fn` that may not be compiled.
pub fn check(decls: &[Decl], project: Option<&Project>) -> proc_macro2::TokenStream {
    let mut out = charon_tracker();
    // the proofs assume a 64-bit `usize` (`Djinn.Vocab.platform_64`, an axiom the audit allows):
    // no other target may compile the verified code
    out.extend(quote! {
        #[cfg(not(target_pointer_width = "64"))]
        compile_error!("djinn: the proofs assume a 64-bit target (`usize` and `isize` of 64 bits, `Djinn.Vocab.platform_64`); this target's pointer width is not 64 bits");
    });
    if under_charon() {
        return out;
    }
    let Some(p) = project else {
        out.extend(no_project());
        return out;
    };
    // cargo re-expands when these change: the report, and the gate's environment
    if p.report.exists() {
        let path = p.report.to_string_lossy().into_owned();
        out.extend(quote! { const _: &[u8] = include_bytes!(#path); });
    }
    out.extend(quote! {
        const _: (Option<&str>, Option<&str>, Option<&str>) = (option_env!("DJINN_GATE"), option_env!("DJINN_VERIFYING"), option_env!("CLIPPY_ARGS"));
    });
    // and when a solution or proof file changes — every file the fingerprint
    // covers, not only the modules rustc reads (a stray or backup file counts
    // too). A file added without any tracked file changing is seen at the
    // next rebuild; `cargo djinn status` and the editor see it at once.
    let evidence = evidence_cached(p);
    for f in evidence.iter().flat_map(|e| e.files.iter()) {
        let path = f.to_string_lossy().into_owned();
        out.extend(quote! { const _: &[u8] = include_bytes!(#path); });
    }
    if gate_off(p) {
        return out;
    }
    let report = read_report(p);
    // the solution and proof files must be the ones the report's verify checked
    let changed: Option<String> = report.as_ref().and_then(|r| {
        let recorded = r.verdicts.get(EVIDENCE).and_then(|(_, e)| e.first()).map(|e| e.as_str()).unwrap_or("");
        match djinn_syntax::project::check_evidence(recorded, &evidence) {
            djinn_syntax::project::EvidenceCheck::Same => None,
            djinn_syntax::project::EvidenceCheck::Unrecorded => Some(format!("no evidence fingerprint recorded in {}: run `cargo djinn verify`", p.report_rel)),
            djinn_syntax::project::EvidenceCheck::Outdated => Some(format!("the evidence fingerprint in {} is of an older `cargo djinn`: run `cargo djinn verify`", p.report_rel)),
            djinn_syntax::project::EvidenceCheck::Changed(d) => {
                let which = if d.is_empty() { String::new() } else { format!(": {}", d.iter().take(8).cloned().collect::<Vec<_>>().join(", ") + if d.len() > 8 { ", …" } else { "" }) };
                Some(format!("the verified files (solution, proofs, `src/`, `Cargo.toml`, `Cargo.lock`, `build.rs`) changed since the last `cargo djinn verify` ({} records what was verified){which}; run `cargo djinn verify` (an editor backup or other stray file counts: delete it)", p.report_rel))
            }
            djinn_syntax::project::EvidenceCheck::Invalid(e) => Some(format!("the solution or proof files cannot be fingerprinted: {e}")),
        }
    });
    // the current declarations: the whole specification when it parses
    // (a used declaration may live in another block), else this block
    // — and this block's own that no file declares, as the macro received
    // them: a block another macro produced has no text in any file
    let texts = p.texts();
    let mut current: HashMap<String, Entry> = {
        let all = texts.map(|t| djinn_syntax::project::index_crate_with_features(&t, &p.features, &p.deps)).unwrap_or_default();
        let v = if all.is_empty() { index(decls) } else { all };
        v.into_iter().map(|e| (e.name.clone(), e)).collect()
    };
    for e in index(decls) {
        current.entry(e.name.clone()).or_insert(e);
    }
    // a dependency whose specification macros produce has no full text here
    // (its files hold the calls, not what they expand to): its declarations
    // are as its own report records them, which its own build holds its
    // expansion to
    for (dep, report) in &p.dep_reports {
        let Some(v) = fs::read_to_string(report).ok().and_then(|t| toml::from_str::<toml::Value>(&t).ok()) else { continue };
        // its own declarations (an ambient function keeps its plain name, as here)
        let decls: Vec<&toml::Value> = v.get("decl").and_then(|d| d.as_array()).into_iter().flatten().filter(|d| d.get("kind").and_then(|x| x.as_str()) != Some("ambient")).collect();
        let local: std::collections::HashSet<&str> = decls.iter().filter_map(|d| d.get("name").and_then(|x| x.as_str())).filter(|n| !n.contains("::")).collect();
        let q = |n: &str| if local.contains(n) { format!("{dep}::{n}") } else { n.to_string() };
        for d in &decls {
            let Some(name) = d.get("name").and_then(|x| x.as_str()).filter(|n| !n.contains("::")) else { continue };
            let kind = d.get("kind").and_then(|x| x.as_str()).unwrap_or("func").to_string();
            let tokens = d.get("tokens").and_then(|x| x.as_str()).unwrap_or("").to_string();
            let uses = d.get("uses").and_then(|x| x.as_array()).into_iter().flatten().filter_map(|x| x.as_str()).map(|u| q(u)).collect();
            current.insert(q(name), Entry { name: q(name), kind, tokens, uses });
        }
    }
    // a callee another macro generated has no text in any file and is not in
    // this block: its own block's gate judges it, so here it counts as the
    // report recorded it — only such a one: a declaration deleted from a
    // file is gone, and what used it is stale
    if let Some(r) = &report {
        for n in &r.generated {
            if let Some(e) = r.entries.get(n) {
                current.entry(n.clone()).or_insert_with(|| e.clone());
            }
        }
    }
    // implementations of functions the specification no longer declares: live,
    // unverifiable code until `translate` archives them — unless other solution
    // code calls them (then they are helpers of verified functions)
    if let Some(r) = &report {
        let implemented = djinn_syntax::project::solution_fns_in(&p.solution);
        let mut orphans: Vec<String> = r
            .entries
            .iter()
            .filter(|(n, e)| e.kind == "func" && !current.contains_key(*n))
            .map(|(n, _)| n.clone())
            .filter(|f| implemented.contains(f) && !djinn_syntax::project::rust_fn_referenced(&p.solution, f))
            .collect();
        orphans.sort();
        for n in orphans {
            let msg = format!("djinn: `solution::{n}` implements a function the specification no longer declares, so nothing verifies it; run `cargo djinn translate` to archive it");
            out.extend(quote! { compile_error!(#msg); });
        }
    }
    for d in decls.iter().filter(|d| d.kind == Kind::Func) {
        let name = &d.name;
        let word = d.kind.word();
        let msg = match &report {
            None => format!("djinn {word} `{name}`: the crate has not been verified (no {}); run {}", p.report_rel, p.remedy()),
            Some(Report { entries, verdicts, .. }) => match verdicts.get(name) {
                None => format!("djinn {word} `{name}` was never attempted (not in {}); run {}", p.report_rel, p.remedy()),
                Some((ok, problems)) => {
                    if let Some(which) = stale(name, entries, &current) {
                        if &which == name {
                            format!("djinn {word} `{name}` changed since it was verified; run {}", p.remedy())
                        } else {
                            format!("djinn {word} `{name}` uses `{which}`, which changed since `{name}` was verified; run {}", p.remedy())
                        }
                    } else if let (true, Some(why)) = (*ok, &changed) {
                        format!("djinn {word} `{name}`: {why}")
                    } else if *ok {
                        continue;
                    } else {
                        // own problems, then those of the declarations it uses
                        let uses_map: HashMap<String, Vec<String>> = entries.iter().map(|(k, e)| (k.clone(), e.uses.clone())).collect();
                        let mut all = problems.clone();
                        for u in djinn_syntax::project::closure(name, &[&uses_map]).iter().skip(1) {
                            if let Some((_, ps)) = verdicts.get(u) {
                                all.extend(ps.iter().filter(|x| *x != "not implemented").cloned());
                            }
                        }
                        if all.is_empty() {
                            all.push("not verified".into());
                        }
                        format!("djinn {word} `{name}` is not verified ({}); run {}", all.join(", "), p.remedy())
                    }
                }
            },
        };
        out.extend(quote_spanned! { d.name_span => compile_error!(#msg); });
    }
    out
}
