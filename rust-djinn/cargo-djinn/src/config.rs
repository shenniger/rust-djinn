//! Crate configuration: `[package.metadata.djinn]` in Cargo.toml.

use djinn_syntax::cfg::{self, Features};
pub use djinn_syntax::project::Backend;
use djinn_syntax::project::SpecFile;
use std::fs;
use std::path::{Path, PathBuf};

#[derive(Clone)]
pub struct Config {
    pub crate_dir: PathBuf,
    /// `<crate>/djinn` by default (or `<crate>/djinn/profiles/<profile>` for
    /// non-default Cargo feature sets): holds `solution/` (the LLM's Rust),
    /// `proofs/` (the Lean project), and `report.toml`.
    pub work_dir: PathBuf,
    /// Active Cargo features resolved for this invocation.
    pub features: Features,
    /// CLI/env `--no-default-features` flag forwarded to `cargo`, `charon`, and jails.
    pub no_default_features: bool,
    /// CLI/env `--features` list forwarded to `cargo`, `charon`, and jails.
    pub features_cli: Vec<String>,
    /// Profile subdirectory (e.g. `Some("profiles/no-default-features")`), or `None` for default features.
    pub profile_subdir: Option<String>,
    /// Shared Lean package cache (Mathlib, Aeneas): `~/.cache/djinn/lake-packages`
    /// unless `lake_packages` / `DJINN_LAKE_PACKAGES` says otherwise.
    pub lake_packages: PathBuf,
    pub crate_name: String,
    /// The verifier: `--backend`, `DJINN_BACKEND`, `[package.metadata.djinn]
    /// backend`, the last report's, Lean.
    pub backend: Backend,
    /// `<work_dir>/verus`: the Verus project (`verus_dir` in the metadata).
    pub verus_dir: PathBuf,
    /// The `verus` driver (`verus` in the metadata, `DJINN_VERUS`, or on `PATH`).
    pub verus: String,
    /// The `rocq` driver of the Rocq backend (`rocq` in the metadata,
    /// `DJINN_ROCQ`, or on `PATH`); `rocqchk` is looked up beside it.
    pub rocq: String,
    /// `rocq_libs = ["path", …]`: compiled Rocq libraries the specification
    /// may use (CompCert, say), each a directory whose `_RocqProject` (or
    /// `_CoqProject`) gives its `-R`/`-Q` load paths. Relative to the crate.
    pub rocq_libs: Vec<PathBuf>,
    /// `rocq_axioms = ["fully.qualified.name", …]`: axioms (beyond
    /// djinn's own list) that proofs may rest on: those the libraries'
    /// definitions assume. Listed in the report; review them.
    pub rocq_axioms: Vec<String>,
    /// `[package.metadata.djinn.mirror]`: Rust types generated from Rocq
    /// inductive types, with their conversions (see `mirror_rocq`).
    pub mirror: Option<toml::Value>,
    /// The crate's edition (`package.edition`), which the Verus project is
    /// verified under too.
    pub edition: String,
    /// `spec = "src/spec.rs"` or `spec = ["src/a.rs", …]`: the specification
    /// files, given by hand. Without it every `.rs` file under `src/` with a
    /// `djinn!` block is one (see `specs`).
    pub spec_manual: Option<Vec<String>>,
    pub ns: String,
    pub proofs: PathBuf,
    pub aeneas_lean: Option<String>,
    pub charon: String,
    pub aeneas: String,
    /// The `djinn-expand` driver (`expand` in the metadata, `DJINN_EXPAND`, or
    /// `djinn-expand` on `PATH`; `off` reads the source files only): see
    /// `crate::expand`.
    pub expand: String,
    /// Path of the performance workload function inside the crate, e.g. `bench::workload`.
    pub bench: Option<String>,
    /// `bench_heldout = "bench::workload_heldout"`: the same workload over the held-out set
    /// (`cargo djinn bench --heldout`), which `optimize` never measures; same points.
    pub bench_heldout: Option<String>,
    /// `heldout_paths = ["heldout", "bench-data/heldout", ...]`: what the held-out workload alone reads (its code and
    /// data), relative to the crate. A jail gets none of them: they are left out of its `src/` copy and of its
    /// `bench-data` (which is then a tree of links to the rest instead of one link to the whole). The held-out
    /// workload's code is compiled only under `--cfg djinn_heldout`, which `bench --heldout` sets.
    pub heldout_paths: Vec<String>,
    /// Set in a jail's Cargo.toml: the crate is an agent's working copy.
    pub in_jail: bool,
    /// `bench_points = [1, 2, …]`: the workload is `pub fn workload(point: usize) -> usize`,
    /// measured once per point (a compression level, say); it returns a size to be minimised
    /// (0 if none). Without points it is `pub fn workload()`, timed alone.
    pub bench_points: Option<Vec<u64>>,
    /// The crate's `[profile.release]`, as TOML text, for the bench runner to inherit.
    pub release_profile: Option<String>,
    /// The crate's Djinn dependencies (MODULES.md): the direct Cargo
    /// dependencies whose manifest has `[package.metadata.djinn]`, as `cargo
    /// metadata` resolves them (cached in the scratch space).
    pub deps: Vec<djinn_syntax::project::Dep>,
    /// Why they could not be resolved, if they could not.
    pub deps_error: Option<String>,
}

impl Config {
    /// `<crate>/.djinnscratch`: everything disposable — jails, job records,
    /// backups, the bench runner, Charon/Aeneas intermediates, the agent's
    /// guide. Self-ignoring for git. `djinn/` keeps only what is committed.
    /// The Verus backend's runs keep theirs in `.djinnscratch/verus`, apart from Lean's.
    pub fn state_dir(&self) -> PathBuf {
        let base = match &self.profile_subdir {
            Some(sub) => self.crate_dir.join(".djinnscratch").join(sub),
            None => self.crate_dir.join(".djinnscratch"),
        };
        match self.backend {
            Backend::Lean => base,
            Backend::Verus => base.join("verus"),
            Backend::Rocq => base.join("rocq"),
        }
    }
    /// Extra Cargo feature arguments (`--no-default-features`, `--features ...`)
    /// to pass to `cargo build` and `charon cargo -- --lib ...`. A crate's
    /// `no_std` opt-in `std` (`cfg::verified_features`: in `features` though
    /// `--no-default-features` dropped it) goes along, so that every build
    /// the verifier runs, Charon translates or a jail compiles has `std` on
    /// and compiles the verified files in place; `no_std_check` alone builds
    /// without it.
    pub fn cargo_feature_args(&self) -> Vec<String> {
        let mut a = Vec::new();
        let mut feats = self.features_cli.clone();
        if self.no_default_features {
            a.push("--no-default-features".into());
            if self.features.contains("std") && !cfg::split_feature_list(&self.features_cli).iter().any(|f| f == "std") {
                feats.push("std".into());
            }
        }
        if !feats.is_empty() {
            a.push("--features".into());
            a.push(feats.join(","));
        }
        a
    }
    /// The agent's guide, regenerated by every `translate`.
    pub fn guide_path(&self) -> PathBuf {
        self.state_dir().join("GUIDE.md")
    }
    /// Aeneas's `translation.json`, moved out of the Lean project after each run.
    pub fn translation_path(&self) -> PathBuf {
        self.state_dir().join("translation.json")
    }
    /// The LLM-owned implementation: `<work_dir>/solution` (Lean) or
    /// `<verus_dir>/solution` (Verus), included from `src/lib.rs` by
    /// `djinn::solution!();` (or, Lean only, `#[path = "../djinn/solution/mod.rs"] pub mod solution;`).
    pub fn solution_dir(&self) -> PathBuf {
        self.backend.solution_dir(&self.work_dir, &self.verus_dir)
    }
    /// The verifier's report, next to the solution (see `Backend::report_path`).
    pub fn report_path(&self) -> PathBuf {
        self.backend.report_path(&self.work_dir, &self.verus_dir)
    }
    /// A path inside the crate, relative to the crate directory (for texts and
    /// for mirroring the layout in a jail).
    pub fn rel(&self, p: &Path) -> String {
        p.strip_prefix(&self.crate_dir).unwrap_or(p).to_string_lossy().into_owned()
    }
    pub fn sol_rel(&self) -> String {
        self.rel(&self.solution_dir())
    }
    pub fn proofs_rel(&self) -> String {
        self.rel(&self.proofs)
    }
    pub fn lean_dir(&self) -> PathBuf {
        self.proofs.join(&self.ns)
    }
    pub fn is_verus(&self) -> bool {
        self.backend == Backend::Verus
    }
    pub fn is_rocq(&self) -> bool {
        self.backend == Backend::Rocq
    }
    /// `rocqchk`, beside `rocq` when that is a path.
    pub fn rocqchk(&self) -> String {
        match Path::new(&self.rocq).parent().filter(|p| !p.as_os_str().is_empty()) {
            Some(dir) => dir.join("rocqchk").to_string_lossy().into_owned(),
            None => "rocqchk".into(),
        }
    }
    /// The Rocq project: `<work_dir>/rocq/proofs`.
    pub fn rocq_proofs(&self) -> PathBuf {
        Backend::rocq_proofs(&self.work_dir)
    }
    /// The load-path flags of `rocq_libs` (`-R dir name` / `-Q dir name`,
    /// with absolute directories), read from each library's project file.
    pub fn rocq_lib_flags(&self) -> Result<Vec<String>, String> {
        let mut flags = Vec::new();
        for lib in &self.rocq_libs {
            let file = ["_RocqProject", "_CoqProject"].iter().map(|f| lib.join(f)).find(|p| p.exists()).ok_or_else(|| format!("rocq_libs: {} has no _RocqProject or _CoqProject naming its load paths", self.rel(lib)))?;
            let text = fs::read_to_string(&file).map_err(|e| format!("{}: {e}", file.display()))?;
            let words: Vec<&str> = text.lines().filter(|l| !l.trim_start().starts_with('#')).flat_map(|l| l.split_whitespace()).collect();
            let mut i = 0;
            while i < words.len() {
                if (words[i] == "-R" || words[i] == "-Q") && i + 2 < words.len() {
                    flags.push(words[i].to_string());
                    // `..` removed by hand: canonicalizing would resolve symbolic links too
                    let mut dir = PathBuf::new();
                    for c in lib.join(words[i + 1]).components() {
                        match c {
                            std::path::Component::ParentDir => {
                                dir.pop();
                            }
                            std::path::Component::CurDir => {}
                            c => dir.push(c),
                        }
                    }
                    flags.push(dir.to_string_lossy().into_owned());
                    flags.push(words[i + 2].to_string());
                    i += 3;
                } else {
                    i += 1;
                }
            }
        }
        Ok(flags)
    }
    /// The proof project of the backend: the Lean project `proofs`, or the
    /// Verus project `verus_dir`.
    pub fn proof_root(&self) -> PathBuf {
        match self.backend {
            Backend::Lean => self.proofs.clone(),
            Backend::Verus => self.verus_dir.clone(),
            Backend::Rocq => self.rocq_proofs(),
        }
    }
    pub fn proof_root_rel(&self) -> String {
        self.rel(&self.proof_root())
    }
    /// The implementer's main proof file: `<proofs>/<NS>/Proofs.lean`, or
    /// `<verus>/src/proofs.rs`.
    pub fn proof_main(&self) -> PathBuf {
        match self.backend {
            Backend::Lean => self.lean_dir().join("Proofs.lean"),
            Backend::Verus => self.verus_dir.join("src").join("proofs.rs"),
            Backend::Rocq => self.rocq_proofs().join("Proofs.v"),
        }
    }
    pub fn proof_main_rel(&self) -> String {
        self.rel(&self.proof_main())
    }
    /// The implementer's helper modules: `<proofs>/<NS>/Proofs/`, or
    /// `<verus>/src/proofs/`.
    pub fn proof_helpers(&self) -> PathBuf {
        match self.backend {
            Backend::Lean => self.lean_dir().join("Proofs"),
            Backend::Verus => self.verus_dir.join("src").join("proofs"),
            Backend::Rocq => self.rocq_proofs().join("Proofs"),
        }
    }
    pub fn proof_helpers_rel(&self) -> String {
        self.rel(&self.proof_helpers())
    }
    /// The Verus project's source directory.
    pub fn verus_src(&self) -> PathBuf {
        self.verus_dir.join("src")
    }
    /// The generated file a declaration's obligations are stated in.
    pub fn obligations_file(&self) -> PathBuf {
        match self.backend {
            Backend::Lean => self.lean_dir().join("Obligations.lean"),
            Backend::Verus => self.verus_src().join("obligations.rs"),
            Backend::Rocq => self.rocq_proofs().join("Obligations.v"),
        }
    }
    /// The specification files, scanned afresh on each call (a file may
    /// gain or lose its `djinn!` blocks while the LSP runs).
    ///
    /// With the crate's expansion (`crate::expand`), a file whose
    /// declarations macros change is replaced by its synthetic counterpart,
    /// and macro output elsewhere adds synthetic files; a crate without
    /// macro-produced specification gets exactly `spec_sources`.
    pub fn specs(&self) -> Vec<SpecFile> {
        match crate::expand::synthetic(self) {
            Ok(Some(s)) => s.specs.clone(),
            _ => self.spec_sources(),
        }
    }
    /// The user's specification files, as written (what a jail protects and
    /// restores).
    pub fn spec_sources(&self) -> Vec<SpecFile> {
        djinn_syntax::project::spec_files(&self.crate_dir, self.spec_manual.as_deref())
    }
    /// The specification files' paths, for messages: `src/a.rs, src/b.rs`.
    pub fn specs_display(&self) -> String {
        let v: Vec<String> = self.spec_sources().iter().map(|f| self.rel(&f.path)).collect();
        if v.is_empty() {
            match &self.spec_manual {
                Some(m) => m.join(", "),
                None => "src/**/*.rs".into(),
            }
        } else {
            v.join(", ")
        }
    }
    /// The Djinn dependencies' specification texts, for parsing with the
    /// crate's (`djinn_syntax::parse_crate_with_features`).
    pub fn dep_sources(&self) -> Result<Vec<djinn_syntax::DepSources>, String> {
        if let Some(e) = &self.deps_error {
            return Err(format!("the crate's Djinn dependencies could not be resolved: {e}"));
        }
        // a dependency whose specification macros produce: its expansion
        // (`crate::expand::deps`)
        djinn_syntax::project::dep_sources(&crate::expand::deps(self)?)
    }
    /// The specification files' texts, in the order of `specs`.
    pub fn spec_texts(&self) -> Result<Vec<(SpecFile, String)>, String> {
        self.specs().into_iter().map(|f| fs::read_to_string(&f.path).map(|t| (f.clone(), t)).map_err(|e| format!("{}: {e}", f.path.display()))).collect()
    }
    /// Is `p` one of the specification files?
    pub fn is_spec(&self, p: &Path) -> bool {
        let p = p.canonicalize().unwrap_or(p.to_path_buf());
        self.specs().iter().any(|f| f.path.canonicalize().unwrap_or(f.path.clone()) == p)
    }
    /// `NS.a.b.name`: the Lean name Aeneas gives an item of module `a::b`.
    pub fn lean_name(&self, module: Option<&str>, name: &str) -> String {
        match module {
            Some(m) => format!("{}.{}.{name}", self.ns, m.replace("::", ".")),
            None => format!("{}.{name}", self.ns),
        }
    }
    /// `crate::a::b` (Charon) — or, with the crate's name, `my_crate::a::b`
    /// (`translation.json`).
    pub fn rust_module(&self, root: &str, module: Option<&str>) -> String {
        match module {
            Some(m) => format!("{root}::{m}"),
            None => root.to_string(),
        }
    }
}

pub fn load_config(manifest: &Path) -> Result<Config, String> {
    load_config_with(manifest, None)
}

/// `load_config`, with the backend given on the command line (which wins
/// over the environment, the metadata and the last report).
pub fn load_config_with(manifest: &Path, backend: Option<Backend>) -> Result<Config, String> {
    load_config_with_features(manifest, backend, false, &[])
}

/// `load_config_with`, additionally resolving Cargo feature flags (`--no-default-features`,
/// `--features`) and routing non-default feature sets to their own profile directory.
pub fn load_config_with_features(manifest: &Path, backend: Option<Backend>, no_default_features: bool, features_cli: &[String]) -> Result<Config, String> {
    let text = fs::read_to_string(manifest).map_err(|e| format!("{}: {e}", manifest.display()))?;
    let toml: toml::Value = toml::from_str(&text).map_err(|e| format!("{}: {e}", manifest.display()))?;
    let crate_dir = manifest
        .parent()
        .map(|p| if p.as_os_str().is_empty() { PathBuf::from(".") } else { p.to_path_buf() })
        .unwrap();
    let crate_dir = crate_dir.canonicalize().map_err(|e| format!("{}: {e}", crate_dir.display()))?;
    let crate_name = toml["package"]["name"].as_str().ok_or("package.name missing")?.to_string();
    let meta = toml
        .get("package")
        .and_then(|p| p.get("metadata"))
        .and_then(|m| m.get("djinn"))
        .cloned()
        .unwrap_or(toml::Value::Table(Default::default()));
    let get = |k: &str| meta.get(k).and_then(|v| v.as_str()).map(|s| s.to_string());
    let env = |k: &str| std::env::var(k).ok();
    // the crate's features as the build gate (`djinn-macros`) sees them, so
    // that both name the same profile
    let ftable = cfg::feature_table(&toml);
    let no_default = no_default_features || env("DJINN_NO_DEFAULT_FEATURES").is_some_and(|v| !v.trim().is_empty() && v.trim() != "0");
    let cli_feats: Vec<String> = if !features_cli.is_empty() {
        features_cli.to_vec()
    } else if let Some(ef) = env("DJINN_FEATURES").filter(|v| !v.trim().is_empty()) {
        vec![ef]
    } else {
        Vec::new()
    };
    // Cargo would refuse them too; a profile must not be named after a typo
    let unknown = cfg::undeclared_features(&ftable, &cli_feats);
    if !unknown.is_empty() {
        return Err(format!("{}: the crate has no feature {}", manifest.display(), unknown.iter().map(|f| format!("`{f}`")).collect::<Vec<_>>().join(", ")));
    }
    let default_features = cfg::resolve_features(&ftable, false, &[]);
    // `std` names no profile when it is the `no_std` opt-in (`cfg::verified_features`)
    // and a feature the verified files do not test selects none (`cfg::profile_features`: the
    // build gate decides the same way)
    let spec_manual_t: Option<Vec<String>> = match meta.get("spec") {
        Some(toml::Value::String(p)) => Some(vec![p.clone()]),
        Some(toml::Value::Array(a)) => Some(a.iter().filter_map(|x| x.as_str().map(|s| s.to_string())).collect()),
        _ => None,
    };
    let tested = cfg::tested_features(&crate_dir, spec_manual_t.as_deref(), &crate_dir.join(get("work_dir").unwrap_or_else(|| "djinn".into())));
    let active_features = cfg::profile_features(&ftable, &default_features, cfg::resolve_features(&ftable, no_default, &cli_feats), &tested);
    let profile_subdir = cfg::profile_subdir(&active_features, &default_features);
    // the build gate derives it the same way, to find the proofs it fingerprints
    let ns = djinn_syntax::project::namespace(get("namespace").as_deref(), &crate_name);
    if ["Sort", "Type", "Prop", "List", "Option", "Result", "Aeneas", "Std", "Lean", "Mathlib"].contains(&ns.as_str()) {
        return Err(format!("namespace `{ns}` clashes with a Lean keyword or library; set [package.metadata.djinn] namespace"));
    }
    let base_work_dir = crate_dir.join(get("work_dir").unwrap_or_else(|| "djinn".into()));
    let work_dir = match &profile_subdir {
        Some(sub) => base_work_dir.join(sub),
        None => base_work_dir.clone(),
    };
    let verus_dir = work_dir.join(get("verus_dir").unwrap_or_else(|| "verus".into()));
    let backend = match backend {
        Some(b) => b,
        None => Backend::resolve(env("DJINN_BACKEND").as_deref(), get("backend").as_deref(), &work_dir, &verus_dir)?,
    };
    // the Rocq project's logical path (`-R . <ns>`) must not shadow a library
    if backend == Backend::Rocq && ["Stdlib", "Corelib", "Ltac2", "Coq", "Rocq", "Primitives", "Vocab", "Spec"].contains(&ns.as_str()) {
        return Err(format!("namespace `{ns}` clashes with a Rocq library or one of djinn's Rocq files; set [package.metadata.djinn] namespace"));
    }
    // every child (cargo builds of the crate, the jail's scripts, the agent's
    // own commands) compiles and checks the same backend's solution
    std::env::set_var("DJINN_BACKEND", backend.name());
    let lake_packages = get("lake_packages")
        .map(|p| crate_dir.join(p))
        .or_else(|| env("DJINN_LAKE_PACKAGES").map(PathBuf::from))
        .unwrap_or_else(|| PathBuf::from(env("HOME").unwrap_or_else(|| "/tmp".into())).join(".cache").join("djinn").join("lake-packages"));
    let base_proofs = match get("proofs") {
        Some(p) => crate_dir.join(p),
        None => base_work_dir.join("proofs"),
    };
    let proofs = match &profile_subdir {
        None => base_proofs.clone(),
        Some(_) => work_dir.join("proofs"),
    };
    // `aeneas_lean` in Cargo.toml is relative to the default Lean project
    // (`djinn/proofs/`); for a nested profile (`djinn/profiles/<p>/proofs/`),
    // resolve it against `base_proofs` so `lakefile.lean` still finds it.
    let aeneas_lean = get("aeneas_lean").or_else(|| env("DJINN_AENEAS_LEAN")).map(|p| {
        if profile_subdir.is_some() && !Path::new(&p).is_absolute() {
            let resolved = base_proofs.join(&p);
            resolved.canonicalize().unwrap_or(resolved).to_string_lossy().into_owned()
        } else {
            p
        }
    });
    let scratch = match &profile_subdir {
        Some(sub) => crate_dir.join(".djinnscratch").join(sub),
        None => crate_dir.join(".djinnscratch"),
    };
    let (deps, deps_error) = match djinn_syntax::project::deps(&crate_dir, Some(&scratch)) {
        Ok(d) => (d, None),
        Err(e) => (Vec::new(), Some(e)),
    };
    Ok(Config {
        deps,
        deps_error,
        release_profile: toml.get("profile").and_then(|p| p.get("release")).and_then(|v| v.as_table()).map(|tab| {
            tab.iter().map(|(k, v)| format!("{k} = {v}\n")).collect::<String>()
        }),
        spec_manual: match meta.get("spec") {
            Some(toml::Value::String(p)) => Some(vec![p.clone()]),
            Some(toml::Value::Array(a)) => Some(a.iter().filter_map(|x| x.as_str().map(|s| s.to_string())).collect()),
            _ => None,
        },
        proofs,
        verus_dir,
        verus: abs_tool(&crate_dir, get("verus").or_else(|| env("DJINN_VERUS")).unwrap_or_else(|| "verus".into())),
        rocq: abs_tool(&crate_dir, get("rocq").or_else(|| env("DJINN_ROCQ")).unwrap_or_else(|| "rocq".into())),
        rocq_libs: meta.get("rocq_libs").and_then(|v| v.as_array()).map(|a| a.iter().filter_map(|x| x.as_str()).map(|s| crate_dir.join(s)).collect()).unwrap_or_default(),
        rocq_axioms: meta.get("rocq_axioms").and_then(|v| v.as_array()).map(|a| a.iter().filter_map(|x| x.as_str().map(|s| s.to_string())).collect()).unwrap_or_default(),
        mirror: meta.get("mirror").cloned(),
        edition: toml.get("package").and_then(|p| p.get("edition")).and_then(|v| v.as_str()).unwrap_or("2021").to_string(),
        backend,
        work_dir,
        features: active_features,
        no_default_features: no_default,
        features_cli: cli_feats,
        profile_subdir,
        lake_packages,
        aeneas_lean,
        charon: abs_tool(&crate_dir, get("charon").or_else(|| env("DJINN_CHARON")).unwrap_or_else(|| "charon".into())),
        aeneas: abs_tool(&crate_dir, get("aeneas").or_else(|| env("DJINN_AENEAS")).unwrap_or_else(|| "aeneas".into())),
        expand: abs_tool(&crate_dir, get("expand").or_else(|| env("DJINN_EXPAND")).unwrap_or_else(|| "djinn-expand".into())),
        bench: get("bench").or_else(|| env("DJINN_BENCH")),
        bench_heldout: get("bench_heldout"),
        heldout_paths: meta.get("heldout_paths").and_then(|v| v.as_array()).map(|a| a.iter().filter_map(|x| x.as_str()).map(|s| s.trim_end_matches('/').to_string()).collect()).unwrap_or_default(),
        in_jail: meta.get("in_jail").and_then(|v| v.as_bool()).unwrap_or(false),
        bench_points: meta.get("bench_points").and_then(|v| v.as_array()).map(|a| a.iter().filter_map(|x| x.as_integer()).map(|x| x as u64).collect()),
        crate_dir,
        crate_name,
        ns,
    })
}

/// A tool path given relative to the crate directory becomes absolute; a bare
/// program name is left to `$PATH`.
fn abs_tool(crate_dir: &Path, p: String) -> String {
    if p.contains('/') && !p.starts_with('/') {
        crate_dir.join(p).to_string_lossy().into_owned()
    } else {
        p
    }
}

/// Seconds since the epoch, now.
pub fn now() -> u64 {
    std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map(|d| d.as_secs()).unwrap_or(0)
}

/// `YYYY-MM-DD HH:MM:SS` in UTC.
pub fn fmt_time(secs: u64) -> String {
    let days = (secs / 86400) as i64;
    let rem = secs % 86400;
    // Howard Hinnant's civil_from_days
    let z = days + 719468;
    let era = if z >= 0 { z } else { z - 146096 } / 146097;
    let doe = z - era * 146097;
    let yoe = (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365;
    let y = yoe + era * 400;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let d = doy - (153 * mp + 2) / 5 + 1;
    let m = if mp < 10 { mp + 3 } else { mp - 9 };
    let y = if m <= 2 { y + 1 } else { y };
    format!("{y:04}-{m:02}-{d:02} {:02}:{:02}:{:02}", rem / 3600, (rem % 3600) / 60, rem % 60)
}

/// `YYYYmmdd-HHMMSS`, for identifiers.
pub fn id_time(secs: u64) -> String {
    fmt_time(secs).replace(['-', ':'], "").replace(' ', "-")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn load_config_routes_non_default_feature_profiles() {
        let dir = std::env::temp_dir().join(format!("djinn-cfg-profile-test-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(dir.join("src")).unwrap();
        fs::write(
            dir.join("Cargo.toml"),
            r#"
[package]
name = "profiledemo"
version = "0.1.0"
edition = "2021"

[features]
default = ["a"]
a = []
b = []

[package.metadata.djinn]
namespace = "ProfileDemo"
aeneas_lean = "../../tools/aeneas/backends/lean"
"#,
        )
        .unwrap();
        // the specification tests `a` and `b`, so they name profiles (an untested feature names
        // none: `cfg::profile_features`)
        fs::create_dir_all(dir.join("src")).unwrap();
        fs::write(dir.join("src/spec.rs"), "djinn! {}\n// #[cfg(feature = \"a\")] #[cfg(feature = \"b\")]\n").unwrap();
        let manifest = dir.join("Cargo.toml");

        // Default features: standard layout, unchanged relative aeneas_lean.
        let def = load_config_with_features(&manifest, Some(Backend::Lean), false, &[]).unwrap();
        assert_eq!(def.profile_subdir, None);
        assert_eq!(def.work_dir, def.crate_dir.join("djinn"));
        assert_eq!(def.solution_dir(), def.crate_dir.join("djinn/solution"));
        assert_eq!(def.proofs, def.crate_dir.join("djinn/proofs"));
        assert_eq!(def.aeneas_lean.as_deref(), Some("../../tools/aeneas/backends/lean"));
        assert!(def.cargo_feature_args().is_empty());

        // Explicit `--no-default-features --features a` equals default → same layout.
        let same = load_config_with_features(&manifest, Some(Backend::Lean), true, &["a".into()]).unwrap();
        assert_eq!(same.profile_subdir, None);
        assert_eq!(same.work_dir, def.work_dir);

        // `--no-default-features` → isolated profile subdir + adjusted aeneas_lean.
        let none = load_config_with_features(&manifest, Some(Backend::Lean), true, &[]).unwrap();
        assert_eq!(none.profile_subdir.as_deref(), Some("profiles/no-default-features"));
        assert_eq!(none.work_dir, none.crate_dir.join("djinn/profiles/no-default-features"));
        assert_eq!(none.solution_dir(), none.crate_dir.join("djinn/profiles/no-default-features/solution"));
        assert_eq!(none.proofs, none.crate_dir.join("djinn/profiles/no-default-features/proofs"));
        assert_eq!(none.cargo_feature_args(), vec!["--no-default-features"]);
        assert!(none.aeneas_lean.as_deref().unwrap().starts_with('/'));

        // `--features b` (adds `b` on top of default `a`) → `profiles/a+b`.
        let both = load_config_with_features(&manifest, Some(Backend::Lean), false, &["b".into()]).unwrap();
        assert_eq!(both.profile_subdir.as_deref(), Some("profiles/a+b"));
        assert_eq!(both.cargo_feature_args(), vec!["--features", "b"]);

        // a dependency's feature goes to Cargo and names no profile; a typo is refused
        let dep = load_config_with_features(&manifest, Some(Backend::Lean), false, &["serde/std".into()]).unwrap();
        assert_eq!(dep.profile_subdir, None);
        assert_eq!(dep.cargo_feature_args(), vec!["--features", "serde/std"]);
        let e = load_config_with_features(&manifest, Some(Backend::Lean), false, &["c".into()]).err().expect("a typo is refused");
        assert!(e.contains("no feature `c`"), "{e}");

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn cargo_feature_args_keep_the_no_std_opt_in_on() {
        let dir = std::env::temp_dir().join(format!("djinn-cfg-nostd-test-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(dir.join("src")).unwrap();
        fs::write(
            dir.join("Cargo.toml"),
            r#"
[package]
name = "nostddemo"
version = "0.1.0"
edition = "2021"

[features]
default = ["std"]
std = []
fast = []

[package.metadata.djinn]
namespace = "NoStdDemo"
"#,
        )
        .unwrap();
        let manifest = dir.join("Cargo.toml");
        let args = |no_default: bool, cli: &[&str]| {
            let cli: Vec<String> = cli.iter().map(|s| s.to_string()).collect();
            load_config_with_features(&manifest, Some(Backend::Lean), no_default, &cli).unwrap().cargo_feature_args()
        };
        // the default build has `std` on already
        assert!(args(false, &[]).is_empty());
        assert_eq!(args(false, &["fast"]), vec!["--features", "fast"]);
        // `--no-default-features` names the profile of the verified files (`std` is no profile),
        // and the builds keep `std` on: the verified files compile in place
        assert_eq!(args(true, &[]), vec!["--no-default-features", "--features", "std"]);
        assert_eq!(args(true, &["fast"]), vec!["--no-default-features", "--features", "fast,std"]);
        // given on the command line: once
        assert_eq!(args(true, &["std"]), vec!["--no-default-features", "--features", "std"]);
        assert_eq!(args(true, &["fast,std"]), vec!["--no-default-features", "--features", "fast,std"]);
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn implicit_optional_dependency_feature_is_the_default_profile() {
        let dir = std::env::temp_dir().join(format!("djinn-cfg-implicit-test-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(dir.join("src")).unwrap();
        fs::write(
            dir.join("Cargo.toml"),
            r#"
[package]
name = "implicitdemo"
version = "0.1.0"
edition = "2021"

[features]
default = ["serde"]

[dependencies]
serde = { version = "1", optional = true }

[package.metadata.djinn]
namespace = "ImplicitDemo"
"#,
        )
        .unwrap();
        fs::create_dir_all(dir.join("src")).unwrap();
        fs::write(dir.join("src/spec.rs"), "djinn! {}\n// #[cfg(feature = \"serde\")]\n").unwrap();
        let manifest = dir.join("Cargo.toml");
        // the default build is `{serde}` here, as `build.rs` reports it to the
        // macro (`CARGO_FEATURE_SERDE`): the standard layout, not `profiles/serde`
        let def = load_config_with_features(&manifest, Some(Backend::Lean), false, &[]).unwrap();
        assert_eq!(def.features, ["serde".to_string()].into_iter().collect::<Features>());
        assert_eq!(def.profile_subdir, None);
        let none = load_config_with_features(&manifest, Some(Backend::Lean), true, &[]).unwrap();
        assert_eq!(none.profile_subdir.as_deref(), Some("profiles/no-default-features"));
        let _ = fs::remove_dir_all(&dir);
    }
}
