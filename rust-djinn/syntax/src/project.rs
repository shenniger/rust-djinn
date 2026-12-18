//! Facts about a Djinn project shared by `cargo-djinn` (which writes the
//! report) and the `djinn!` macro (which reads it): the canonical text of a
//! declaration's tokens, which declarations it mentions, whether a declaration
//! is stale with respect to a report, and the functions present in a
//! solution directory.

use crate::ast::{Decl, Program};
use proc_macro2::{Delimiter, TokenStream, TokenTree};
use std::collections::{HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};

/// Tokens as one canonical line: every token separated by a single space,
/// groups with their delimiters. Independent of the token source (the
/// compiler's tokens inside the macro, or `syn`'s when the driver parses the
/// file) and of whitespace and comments in the source.
pub fn canonical(ts: &TokenStream) -> String {
    let trees: Vec<TokenTree> = ts.clone().into_iter().collect();
    canonical_trees(&trees)
}

pub fn canonical_trees(trees: &[TokenTree]) -> String {
    let mut out = Vec::new();
    for t in trees {
        match t {
            TokenTree::Group(g) => {
                let (o, c) = match g.delimiter() {
                    Delimiter::Parenthesis => ("(", ")"),
                    Delimiter::Brace => ("{", "}"),
                    Delimiter::Bracket => ("[", "]"),
                    // a `macro_rules!` fragment (`$t:ty`) arrives in an invisible
                    // group: its tokens, as they read once expanded
                    Delimiter::None => {
                        let inner = canonical(&g.stream());
                        if !inner.is_empty() {
                            out.push(inner);
                        }
                        continue;
                    }
                };
                let inner = canonical(&g.stream());
                if inner.is_empty() {
                    out.push(format!("{o}{c}"));
                } else {
                    out.push(format!("{o} {inner} {c}"));
                }
            }
            TokenTree::Ident(i) => out.push(i.to_string()),
            TokenTree::Punct(p) => out.push(p.as_char().to_string()),
            TokenTree::Literal(l) => out.push(l.to_string()),
        }
    }
    out.join(" ")
}

/// What the report records per declaration, computed from the parsed spec.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Entry {
    pub name: String,
    /// `func`, `rel`, or `ambient` (an ordinary function of the file that
    /// constraints call).
    pub kind: String,
    pub tokens: String,
    /// Other declarations mentioned in the tokens, in order of first mention.
    pub uses: Vec<String>,
}

/// Entries for the declarations of a block (no ambient functions known).
pub fn index(decls: &[Decl]) -> Vec<Entry> {
    index_with(decls, &[], &HashMap::new())
}

/// The words of a canonical source, with `a : : b` (the two puncts of `::`)
/// joined to `a::b` when `a` is a crate name (lower-case: `Enum : : Variant`
/// stays apart).
fn words(source: &str) -> Vec<String> {
    let ws: Vec<&str> = source.split(' ').collect();
    let mut out = Vec::new();
    let mut i = 0;
    while i < ws.len() {
        if i + 3 < ws.len() && ws[i + 1] == ":" && ws[i + 2] == ":" && !ws[i].is_empty() && ws[i].chars().next().is_some_and(|c| c.is_ascii_lowercase() || c == '_') {
            out.push(format!("{}::{}", ws[i], ws[i + 3]));
            i += 4;
        } else {
            out.push(ws[i].to_string());
            i += 1;
        }
    }
    out
}

/// `aliases`: the program's imports (`appendo` → `ukanren::appendo`). A
/// dependency's declaration mentions its own crate's names unqualified.
fn index_with(decls: &[Decl], ambient: &[(String, String)], aliases: &HashMap<String, String>) -> Vec<Entry> {
    let names: HashSet<&str> = decls.iter().map(|d| d.name.as_str()).chain(ambient.iter().map(|(n, _)| n.as_str())).collect();
    let uses_of = |me: &str, krate: Option<&str>, source: &str| {
        let mut uses = Vec::new();
        for w in words(source) {
            let w = match krate {
                Some(k) if !w.contains("::") => {
                    let q = format!("{k}::{w}");
                    if names.contains(q.as_str()) { q } else { w }
                }
                _ => aliases.get(&w).cloned().unwrap_or(w),
            };
            if w != me && names.contains(w.as_str()) && !uses.iter().any(|u| u == &w) {
                uses.push(w);
            }
        }
        uses
    };
    decls
        .iter()
        .map(|d| Entry { name: d.name.clone(), kind: d.kind.word().into(), tokens: d.source.clone(), uses: uses_of(&d.name, d.krate.as_deref(), &d.source) })
        .chain(ambient.iter().map(|(n, src)| Entry { name: n.clone(), kind: "ambient".into(), tokens: src.clone(), uses: uses_of(n, None, src) }))
        .collect()
}

/// Entries for a parsed program: its declarations and its ambient functions.
pub fn index_program(prog: &Program) -> Vec<Entry> {
    let mut ambient: Vec<(String, String)> = prog.types.ambient.values().map(|a| (a.name.clone(), a.source.clone())).collect();
    ambient.sort();
    index_with(&prog.decls, &ambient, &prog.imports)
}

/// Like `index_texts_with_features`, with the crate's Djinn dependencies
/// (see `crate::parse_crate_with_features`).
pub fn index_crate_with_features(srcs: &[String], features: &crate::Features, deps: &[DepSources]) -> Vec<Entry> {
    // every declaration of the dependencies, reached or not: the build gate
    // reads the source files, where a macro's expansion is not visible, and
    // must still find the entries the report's `uses` name
    crate::parse_crate_opts(srcs, features, deps, false).map(|p| index_program(&p)).unwrap_or_default()
}

/// Entries for a specification source text (empty if it does not parse).
pub fn index_text(src: &str) -> Vec<Entry> {
    crate::parse_program(src).map(|p| index_program(&p)).unwrap_or_default()
}

/// `name` and every declaration it depends on, transitively, following
/// `uses` in every given map (the report's and the current one), so that a
/// newly added mention counts as well as a removed one.
pub fn closure(name: &str, uses_maps: &[&HashMap<String, Vec<String>>]) -> Vec<String> {
    let mut out: Vec<String> = vec![name.to_string()];
    let mut i = 0;
    while i < out.len() {
        let n = out[i].clone();
        for m in uses_maps {
            for u in m.get(&n).into_iter().flatten() {
                if !out.contains(u) {
                    out.push(u.clone());
                }
            }
        }
        i += 1;
    }
    out
}

/// Is `name` stale with respect to a report? `Some(decl)` names the first
/// declaration in its closure whose tokens differ from the report (or that
/// the report does not know).
pub fn stale(name: &str, report: &HashMap<String, Entry>, current: &HashMap<String, Entry>) -> Option<String> {
    let ru: HashMap<String, Vec<String>> = report.iter().map(|(k, e)| (k.clone(), e.uses.clone())).collect();
    let cu: HashMap<String, Vec<String>> = current.iter().map(|(k, e)| (k.clone(), e.uses.clone())).collect();
    for d in closure(name, &[&ru, &cu]) {
        match (report.get(&d), current.get(&d)) {
            (Some(r), Some(c)) if r.tokens == c.tokens && r.kind == c.kind => {}
            _ => return Some(d),
        }
    }
    None
}

/// Does solution code other than the definition of `name` itself mention the
/// identifier `name`? Then a function the specification no longer declares is
/// a helper that verified code depends on, and must stay.
pub fn rust_fn_referenced(dir: &Path, name: &str) -> bool {
    use quote::ToTokens;
    fn has_ident(ts: TokenStream, name: &str) -> bool {
        ts.into_iter().any(|t| match t {
            TokenTree::Ident(i) => i == name,
            TokenTree::Group(g) => has_ident(g.stream(), name),
            _ => false,
        })
    }
    /// Inside a `verus! { … }` block: the identifier anywhere but right after `fn`.
    fn has_ident_but_def(ts: TokenStream, name: &str) -> bool {
        let trees: Vec<TokenTree> = ts.into_iter().collect();
        trees.iter().enumerate().any(|(i, t)| match t {
            TokenTree::Ident(id) if id == name => !matches!(trees.get(i.wrapping_sub(1)), Some(TokenTree::Ident(p)) if p == "fn"),
            TokenTree::Group(g) => has_ident_but_def(g.stream(), name),
            _ => false,
        })
    }
    fn scan(items: &[syn::Item], name: &str) -> bool {
        items.iter().any(|it| match it {
            syn::Item::Fn(f) if f.sig.ident == name => false,
            syn::Item::Mod(m) => m.content.as_ref().map(|(_, items)| scan(items, name)).unwrap_or(false),
            syn::Item::Macro(m) if is_verus_macro(m) => has_ident_but_def(m.mac.tokens.clone(), name),
            other => has_ident(other.to_token_stream(), name),
        })
    }
    let mut files = Vec::new();
    fn walk(d: &Path, v: &mut Vec<std::path::PathBuf>) {
        for e in fs::read_dir(d).into_iter().flatten().flatten() {
            let p = e.path();
            if p.is_dir() {
                walk(&p, v);
            } else if p.extension().map(|x| x == "rs").unwrap_or(false) {
                v.push(p);
            }
        }
    }
    walk(dir, &mut files);
    files.iter().any(|f| fs::read_to_string(f).ok().and_then(|s| syn::parse_file(&s).ok()).map(|ast| scan(&ast.items, name)).unwrap_or(false))
}

/// Is this macro item a `verus! { … }` block (the Verus backend's solutions
/// are written inside one)?
fn is_verus_macro(m: &syn::ItemMacro) -> bool {
    m.mac.path.segments.last().is_some_and(|s| s.ident == "verus")
}

/// The executable functions a `verus! { … }` block defines at its top level
/// (and in inline modules): `fn name`, not `spec fn` or `proof fn`, which are
/// ghost. Bodies are token groups, so nested items are not seen.
pub fn verus_fns(ts: TokenStream, out: &mut Vec<String>) {
    let trees: Vec<TokenTree> = ts.into_iter().collect();
    for (i, t) in trees.iter().enumerate() {
        match t {
            TokenTree::Ident(id) if id == "fn" => {
                let ghost = matches!(trees.get(i.wrapping_sub(1)), Some(TokenTree::Ident(p)) if p == "spec" || p == "proof");
                if let (false, Some(TokenTree::Ident(name))) = (ghost, trees.get(i + 1)) {
                    out.push(name.to_string());
                }
            }
            TokenTree::Group(g) if g.delimiter() == Delimiter::Brace => {
                // an inline module's items
                let is_mod = matches!(trees.get(i.wrapping_sub(2)), Some(TokenTree::Ident(p)) if p == "mod");
                if is_mod {
                    verus_fns(g.stream(), out);
                }
            }
            _ => {}
        }
    }
}

/// Names of functions defined in a solution directory (every `.rs` file,
/// recursively, including inline modules and `verus! { … }` blocks).
pub fn solution_fns_in(dir: &Path) -> Vec<String> {
    let mut out = Vec::new();
    fn walk(dir: &Path, out: &mut Vec<String>) {
        let Ok(rd) = fs::read_dir(dir) else { return };
        for e in rd.flatten() {
            let p = e.path();
            if p.is_dir() {
                walk(&p, out);
            } else if p.extension().map(|x| x == "rs").unwrap_or(false) {
                if let Ok(src) = fs::read_to_string(&p) {
                    if let Ok(file) = syn::parse_file(&src) {
                        collect(&file.items, out);
                    }
                }
            }
        }
    }
    fn collect(items: &[syn::Item], out: &mut Vec<String>) {
        for it in items {
            match it {
                syn::Item::Fn(f) => out.push(f.sig.ident.to_string()),
                syn::Item::Mod(m) => {
                    if let Some((_, items)) = &m.content {
                        collect(items, out);
                    }
                }
                syn::Item::Macro(m) if is_verus_macro(m) => verus_fns(m.mac.tokens.clone(), out),
                _ => {}
            }
        }
    }
    walk(dir, &mut out);
    out
}

/// A file of the specification, and the Rust module it is (`a::b`; `None`
/// for the crate root).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SpecFile {
    pub path: std::path::PathBuf,
    pub module: Option<String>,
}

/// The specification files of a crate. `manual` is the `spec` setting
/// (`spec = "src/spec.rs"` or `spec = ["src/a.rs", "src/b.rs"]`), taken as
/// given; without it, every `.rs` file under `src/` with a top-level
/// `djinn!` block, except `src/bin/` (other crates than the library), in
/// path order.
pub fn spec_files(crate_dir: &Path, manual: Option<&[String]>) -> Vec<SpecFile> {
    let paths: Vec<std::path::PathBuf> = match manual {
        Some(v) => v.iter().map(|p| crate_dir.join(p)).collect(),
        None => {
            fn walk(d: &Path, v: &mut Vec<std::path::PathBuf>) {
                for e in fs::read_dir(d).into_iter().flatten().flatten() {
                    let p = e.path();
                    if p.is_dir() {
                        walk(&p, v);
                    } else if p.extension().is_some_and(|x| x == "rs") {
                        v.push(p);
                    }
                }
            }
            let src = crate_dir.join("src");
            let mut v = Vec::new();
            for e in fs::read_dir(&src).into_iter().flatten().flatten() {
                let p = e.path();
                if p.is_dir() && p.file_name().is_some_and(|n| n != "bin") {
                    walk(&p, &mut v);
                } else if p.extension().is_some_and(|x| x == "rs") {
                    // a binary's root next to a library belongs to another crate
                    if !(p.file_name().is_some_and(|n| n == "main.rs") && src.join("lib.rs").exists()) {
                        v.push(p);
                    }
                }
            }
            v.sort();
            v.into_iter().filter(|p| fs::read_to_string(p).is_ok_and(|s| has_djinn(&s))).collect()
        }
    };
    paths.into_iter().map(|path| SpecFile { module: module_of(crate_dir, &path), path }).collect()
}

/// The Rust module of a source file, from its place under `src/`:
/// `src/a/b.rs` and `src/a/b/mod.rs` are `a::b`, `src/lib.rs` and
/// `src/main.rs` the crate root. A file outside `src/` is named by its stem.
pub fn module_of(crate_dir: &Path, path: &Path) -> Option<String> {
    let rel = path.strip_prefix(crate_dir.join("src")).ok();
    let Some(rel) = rel else {
        let stem = path.file_stem()?.to_string_lossy().into_owned();
        return (stem != "lib" && stem != "main").then_some(stem);
    };
    let mut parts: Vec<String> = rel.with_extension("").iter().map(|c| c.to_string_lossy().into_owned()).collect();
    if parts.last().is_some_and(|l| l == "mod") || (parts.len() == 1 && (parts[0] == "lib" || parts[0] == "main")) {
        parts.pop();
    }
    (!parts.is_empty()).then(|| parts.join("::"))
}

/// Does a source text have a top-level `djinn!` block (or the older
/// `func!`/`rel!` forms)? A text that does not parse counts if it mentions
/// `djinn!`, so that its error is reported rather than the file ignored.
pub fn has_djinn(src: &str) -> bool {
    if !(src.contains("djinn!") || src.contains("func!") || src.contains("rel!")) {
        return false;
    }
    match syn::parse_file(src) {
        Ok(f) => f.items.iter().any(|it| match it {
            syn::Item::Macro(m) => m.mac.path.segments.last().is_some_and(|s| matches!(s.ident.to_string().as_str(), "djinn" | "func" | "rel")),
            _ => false,
        }),
        Err(_) => src.contains("djinn!"),
    }
}

/// The program of several specification files' texts (see
/// `crate::parse_sources`), indexed.
pub fn index_texts(srcs: &[String]) -> Vec<Entry> {
    crate::parse_sources(srcs).map(|p| index_program(&p)).unwrap_or_default()
}

/// Like `index_texts`, evaluating `#[cfg(..)]` / `#[cfg_attr(..)]` under `features`.
pub fn index_texts_with_features(srcs: &[String], features: &crate::Features) -> Vec<Entry> {
    crate::parse_sources_with_features(srcs, features).map(|p| index_program(&p)).unwrap_or_default()
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn modules() {
        let c = Path::new("/c");
        assert_eq!(module_of(c, Path::new("/c/src/lib.rs")), None);
        assert_eq!(module_of(c, Path::new("/c/src/spec.rs")), Some("spec".into()));
        assert_eq!(module_of(c, Path::new("/c/src/a/b.rs")), Some("a::b".into()));
        assert_eq!(module_of(c, Path::new("/c/src/a/mod.rs")), Some("a".into()));
        assert_eq!(module_of(c, Path::new("/c/spec/x.rs")), Some("x".into()));
    }
    #[test]
    fn merged() {
        let a = "djinn! { pub fn f(x: u32) -> y: u32 { y == g(x); } }".to_string();
        let b = "djinn! { pub fn g(x: u32) -> y: u32 { y == x; } }".to_string();
        let p = crate::parse_sources(&[a.clone(), b.clone()]).unwrap();
        assert_eq!(p.origin["f"], 0);
        assert_eq!(p.origin["g"], 1);
        // `g` is lowered before its caller `f`, though it comes later
        let order: Vec<&str> = crate::dependency_order(&p.decls).iter().map(|d| d.name.as_str()).collect();
        assert_eq!(order, ["g", "f"]);
        assert!(crate::lower_program(&p).is_ok());
        let e = crate::parse_sources(&[a.clone(), a]).unwrap_err();
        assert_eq!(e.file, 1);
    }
}

/// The Lean namespace of a crate: `[package.metadata.djinn] namespace`, else
/// the crate's name with its first letter upper-cased and `-` as `_`. Shared
/// by `cargo djinn` and the build gate, which must agree on where the proofs are.
pub fn namespace(configured: Option<&str>, crate_name: &str) -> String {
    if let Some(ns) = configured {
        return ns.to_string();
    }
    let mut c = crate_name.chars();
    match c.next() {
        Some(f) => f.to_uppercase().collect::<String>() + c.as_str(),
        None => String::new(),
    }
    .replace('-', "_")
}

/// The files a verification attests, besides the specification, and their
/// fingerprint (see `evidence`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Evidence {
    /// The files, sorted by `rel`.
    pub files: Vec<std::path::PathBuf>,
    /// What `report.toml` records as `run.evidence`: the line
    /// `sha256v1:<hash of the lines below>:<count>`, then one line per file,
    /// `<SHA-256 of its bytes> <path relative to the crate, with '/'>` (a file outside the crate
    /// that `src/` includes: its absolute path).
    pub record: String,
    /// The crate's `heldout_paths`, left out of `record`: a record written before they were
    /// left out still matches once its lines under them are dropped (`check_evidence`).
    pub heldout: Vec<String>,
}

/// The Lean files `cargo djinn translate` regenerates in `<proofs>/<ns>/`.
pub const GENERATED_LEAN: &[&str] = &["Spec.lean", "Obligations.lean", "Statements.lean", "Audit.lean", "Vocab.lean", "Tables.lean"];

/// The verifier a crate's proofs are written for. `cargo djinn` and the build
/// gate must agree on it: `report.toml` records it (`run.backend`), and the
/// gate fingerprints the proof project of that backend.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub enum Backend {
    /// Lean 4 over the Aeneas model of the Rust (Charon, Aeneas, Lake): the
    /// proof project is `<work_dir>/proofs`.
    #[default]
    Lean,
    /// Verus, verifying the Rust itself: the proof project is `<work_dir>/verus`.
    Verus,
    /// Rocq over the Aeneas model of the Rust (Charon, Aeneas `-backend coq`):
    /// everything under `<work_dir>/rocq`, the Rocq project in `rocq/proofs`.
    Rocq,
}

/// The Rocq files `cargo djinn` regenerates in the Rocq project (with the
/// Aeneas model, `<Code>_Types.v`, `<Code>_Funs.v`, `<Code>_FunsExternal.v`).
pub const GENERATED_ROCQ: &[&str] = &["Primitives.v", "Vocab.v", "Spec.v", "Statements.v", "Obligations.v", "Audit.v", "_RocqProject"];

impl Backend {
    pub fn parse(s: &str) -> Option<Backend> {
        match s.trim().to_lowercase().as_str() {
            "lean" | "aeneas" | "lean4" => Some(Backend::Lean),
            "verus" => Some(Backend::Verus),
            "rocq" | "coq" => Some(Backend::Rocq),
            _ => None,
        }
    }
    pub fn name(self) -> &'static str {
        match self {
            Backend::Lean => "lean",
            Backend::Verus => "verus",
            Backend::Rocq => "rocq",
        }
    }
    /// The proof project's directory under the work directory.
    pub fn project_dir_name(self) -> &'static str {
        match self {
            Backend::Lean => "proofs",
            Backend::Verus => "verus",
            Backend::Rocq => "rocq",
        }
    }
    /// The implementer's Rust: `<work>/solution` for Lean, `<verus_dir>/solution`
    /// for Verus, `<work>/rocq/solution` for Rocq, so that one crate can hold an
    /// implementation for each backend.
    pub fn solution_dir(self, work: &Path, verus_dir: &Path) -> PathBuf {
        match self {
            Backend::Lean => work.join("solution"),
            Backend::Verus => verus_dir.join("solution"),
            Backend::Rocq => work.join("rocq").join("solution"),
        }
    }
    /// The verifier's report, next to the solution it certifies:
    /// `<work>/report.toml` for Lean, `<verus_dir>/report.toml` for Verus,
    /// `<work>/rocq/report.toml` for Rocq.
    pub fn report_path(self, work: &Path, verus_dir: &Path) -> PathBuf {
        match self {
            Backend::Lean => work.join("report.toml"),
            Backend::Verus => verus_dir.join("report.toml"),
            Backend::Rocq => work.join("rocq").join("report.toml"),
        }
    }
    /// The Rocq project: `<work>/rocq/proofs`.
    pub fn rocq_proofs(work: &Path) -> PathBuf {
        work.join("rocq").join("proofs")
    }
    /// The backend when no `--backend` is given: `DJINN_BACKEND`, else the
    /// metadata's `backend`, else the one whose report exists (Lean's first),
    /// else Lean. The build gate, the `solution!` macro and `cargo djinn`
    /// resolve it alike, so a crate compiles the solution its command meant.
    pub fn resolve(env: Option<&str>, meta: Option<&str>, work: &Path, verus_dir: &Path) -> Result<Backend, String> {
        match env.filter(|s| !s.trim().is_empty()).or(meta) {
            Some(n) => Backend::parse(n).ok_or_else(|| format!("unknown backend `{n}`: use `lean`, `verus` or `rocq`")),
            None if Backend::Lean.report_path(work, verus_dir).exists() => Ok(Backend::Lean),
            None if Backend::Verus.report_path(work, verus_dir).exists() => Ok(Backend::Verus),
            None if Backend::Rocq.report_path(work, verus_dir).exists() => Ok(Backend::Rocq),
            None => Ok(Backend::Lean),
        }
    }
    /// The backend a report records (`run.backend`), `Lean` for reports
    /// written before backends existed.
    pub fn of_report(report_text: &str) -> Backend {
        report_text
            .lines()
            .take_while(|l| !l.trim_start().starts_with("[[decl]]"))
            .find_map(|l| l.trim().strip_prefix("backend").map(|r| r.trim_start().trim_start_matches('=').trim().trim_matches('"').to_string()))
            .and_then(|b| Backend::parse(&b))
            .unwrap_or(Backend::Lean)
    }
    /// Is `p`, inside the proof project `proofs`, skipped by the fingerprint:
    /// the build cache, or a file `cargo djinn` regenerates on every verify?
    /// Lean: `.lake/`, `<ns>/Code/`, `GENERATED_LEAN` in `<ns>/`. Verus:
    /// `target/`, `.verus-log/`, `report.toml`, the run logs
    /// `implement-runs.tsv`/`optimize-runs.tsv`, `solution/` (fingerprinted as
    /// the solution), and everything under `src/` except the implementer's
    /// `src/proofs.rs` and `src/proofs/`.
    pub fn is_generated(self, proofs: &Path, ns: &str, p: &Path) -> bool {
        match self {
            Backend::Lean => {
                let lean = proofs.join(ns);
                p == proofs.join(".lake") || p == lean.join("Code") || p == lean.join("Deps") || (p.parent() == Some(lean.as_path()) && GENERATED_LEAN.iter().any(|g| p.file_name().is_some_and(|n| n == *g)))
            }
            Backend::Verus => {
                let src = proofs.join("src");
                // the report and the solution live in the Verus project too
                // (`Backend::solution_dir`, `report_path`): the report is
                // written by verify, the solution is walked on its own
                p == proofs.join("target") || p == proofs.join(".verus-log") || p == proofs.join("report.toml") || p == proofs.join("solution") || p == proofs.join("implement-runs.tsv") || p == proofs.join("optimize-runs.tsv") || (p.starts_with(&src) && p != src && p != src.join("proofs.rs") && !p.starts_with(src.join("proofs")))
            }
            Backend::Rocq => {
                // the implementer's `Proofs.v` and `Proofs/` count, but not
                // what Rocq builds from them; everything else at the top is
                // regenerated (the trusted files, the Aeneas model)
                let built = p.file_name().and_then(|n| n.to_str()).is_some_and(|n| [".vo", ".vok", ".vos", ".glob", ".aux"].iter().any(|x| n.ends_with(x)));
                // `Defs/` (the trusted definitions of `#[rocq]` rels) counts too
                built || (p.parent() == Some(proofs) && p != proofs.join("Proofs.v") && p != proofs.join("Proofs") && p != proofs.join("Defs"))
            }
        }
    }
}

/// The evidence of a crate: its build inputs (`Cargo.toml`, `Cargo.lock`,
/// `build.rs`, every file under `src/`; see `crate_inputs`) except its
/// `heldout_paths` (the held-out workload's own files), every file under
/// the solution directory, and every file of the Lean project `proofs` (lakefile, toolchain, manifest, root
/// module, the implementer's proofs) except Lake's `.lake/` and what `cargo
/// djinn` regenerates (`<ns>/Code/` and `GENERATED_LEAN` in `<ns>/`). No file
/// is skipped for its name (dotfiles and editor backups count). An error —
/// and so a refused build — for a symbolic link or other non-regular file, a
/// path that is not UTF-8 or holds a newline, an unreadable file, and solution
/// sources that pull in files from outside the solution directory
/// (`#[path]`, `include!`, `include_str!`, `include_bytes!`; see
/// `solution_escapes`).
pub fn evidence(crate_dir: &Path, solution: &Path, proofs: &Path, ns: &str, backend: Backend) -> Result<Evidence, String> {
    // paths in messages relative to the crate, as in the fingerprint
    evidence_abs(crate_dir, solution, proofs, ns, backend).map_err(|e| e.replace(&format!("{}/", crate_dir.display()), ""))
}

fn evidence_abs(crate_dir: &Path, solution: &Path, proofs: &Path, ns: &str, backend: Backend) -> Result<Evidence, String> {
    fn walk(d: &Path, skip: &dyn Fn(&Path) -> bool, out: &mut Vec<std::path::PathBuf>) -> Result<(), String> {
        let rd = match fs::read_dir(d) {
            Ok(rd) => rd,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(()),
            Err(e) => return Err(format!("{}: {e}", d.display())),
        };
        for e in rd {
            let e = e.map_err(|e| format!("{}: {e}", d.display()))?;
            let p = e.path();
            if skip(&p) {
                continue;
            }
            // the entry itself, never what a link points to: no cycles, and
            // nothing outside the tree counts as inside it
            let t = e.file_type().map_err(|e| format!("{}: {e}", p.display()))?;
            if t.is_symlink() {
                return Err(format!("{} is a symbolic link; the verified files must be ordinary files", p.display()));
            } else if t.is_dir() {
                walk(&p, skip, out)?;
            } else if t.is_file() {
                out.push(p);
            } else {
                return Err(format!("{} is not an ordinary file", p.display()));
            }
        }
        Ok(())
    }
    // a link as the directory itself is refused too
    for d in [solution, proofs] {
        if fs::symlink_metadata(d).is_ok_and(|m| m.file_type().is_symlink()) {
            return Err(format!("{} is a symbolic link; the verified files must be ordinary files", d.display()));
        }
    }
    let mut files = Vec::new();
    // the crate's own build inputs: the manifest, the lock file, the build script and everything under `src/`
    // (the specification, the drivers, the module that includes the solution): any of them can change what
    // the gate-checked build compiles, so a change to any is a change to what was verified
    let mut included_names = std::collections::HashMap::new();
    crate_inputs(crate_dir, &mut files, &mut included_names)?;
    // the held-out workload's own files (`heldout_paths`) never ship and are hidden from jails
    // and sandboxed optimize runs: not part of what a verify attests
    let held = heldout_paths(crate_dir);
    if !held.is_empty() {
        files.retain(|f| {
            let name = included_names.get(f).cloned().or_else(|| rel_slash(f.strip_prefix(crate_dir).unwrap_or(f)));
            !name.is_some_and(|n| under_any(&n, &held))
        });
    }
    walk(solution, &|_| false, &mut files)?;
    // the solution may lie inside the proof project (a `proofs` setting): not twice
    walk(proofs, &|p: &Path| p == solution || backend.is_generated(proofs, ns, p), &mut files)?;
    // the implementer's proof sources (Verus: Rust files) may not reach
    // outside their directory either
    let proof_src = proofs.join("src");
    let mut rel: Vec<(String, std::path::PathBuf)> = Vec::new();
    for f in files {
        // a file `src/` includes from outside it: by the path the source names it with
        // (`crate_inputs`), so that a copy of the crate with the same layout records the same
        let r = match included_names.get(&f) {
            Some(n) => Some(n.clone()),
            None => rel_slash(f.strip_prefix(crate_dir).unwrap_or(&f)),
        }
        .ok_or_else(|| format!("{}: the path is not UTF-8 or holds a newline", f.display()))?;
        rel.push((r, f));
    }
    rel.sort();
    rel.dedup();
    let mut record_lines = Vec::new();
    for (r, f) in &rel {
        let bytes = fs::read(f).map_err(|e| format!("{}: {e}", f.display()))?;
        // every file, whatever its name: rustc compiles a `#[path = "impl.txt"]`
        // module too, so a file that is not Rust is refused here (not skipped)
        if f.starts_with(solution) {
            solution_escapes(solution, f, &bytes)?;
        } else if backend == Backend::Verus && f.starts_with(&proof_src) {
            solution_escapes(&proof_src, f, &bytes)?;
        }
        record_lines.push(format!("{} {r}", crate::sha256::hex(&crate::sha256::sha256(&bytes))));
    }
    // the whole: the per-file lines (each file's SHA-256 and path), hashed together
    let record = record_of(&record_lines.iter().map(|l| l.as_str()).collect::<Vec<_>>());
    Ok(Evidence { files: rel.into_iter().map(|(_, f)| f).collect(), record, heldout: held })
}

/// The prefix of the current fingerprint definition: `sha256v1` covers the solution and proof files
/// and the crate's build inputs (`crate_inputs`), each by its SHA-256 (the earlier `fnv1a64v2` and
/// `fnv1a64v3`, FNV-1a 64, left a file with a chosen second preimage within reach).
pub const EVIDENCE_VERSION: &str = "sha256v1";

/// The crate's build inputs outside the solution and the proofs: `Cargo.toml`, `Cargo.lock` and `build.rs`
/// when present, every file under `src/`, and every file a Rust file there (or one of those, in turn) pulls
/// in from outside `src/` by a literal path (`#[path = "…"]`, `include!`, `include_str!`, `include_bytes!`;
/// `included_files`). A link under `src/` (shared glue, say) counts with the bytes it leads to, as rustc
/// reads them; a directory reached twice through links is walked once.
fn crate_inputs(crate_dir: &Path, out: &mut Vec<std::path::PathBuf>, names: &mut std::collections::HashMap<std::path::PathBuf, String>) -> Result<(), String> {
    for f in ["Cargo.toml", "Cargo.lock", "build.rs"] {
        let p = crate_dir.join(f);
        match fs::metadata(&p) {
            Ok(m) if m.is_file() => out.push(p),
            Ok(_) => return Err(format!("{} is not an ordinary file", p.display())),
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
            Err(e) => return Err(format!("{}: {e}", p.display())),
        }
    }
    fn walk(d: &Path, seen: &mut std::collections::HashSet<std::path::PathBuf>, out: &mut Vec<std::path::PathBuf>) -> Result<(), String> {
        let canon = d.canonicalize().map_err(|e| format!("{}: {e}", d.display()))?;
        if !seen.insert(canon) {
            return Ok(());
        }
        let rd = match fs::read_dir(d) {
            Ok(rd) => rd,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(()),
            Err(e) => return Err(format!("{}: {e}", d.display())),
        };
        for e in rd {
            let p = e.map_err(|e| format!("{}: {e}", d.display()))?.path();
            // what the entry is, through a link
            let m = fs::metadata(&p).map_err(|e| format!("{}: {e}", p.display()))?;
            if m.is_dir() {
                walk(&p, seen, out)?;
            } else if m.is_file() {
                out.push(p);
            } else {
                return Err(format!("{} is not an ordinary file", p.display()));
            }
        }
        Ok(())
    }
    let src = crate_dir.join("src");
    if src.exists() {
        let first = out.len();
        walk(&src, &mut std::collections::HashSet::new(), out)?;
        // and what those pull in from elsewhere, transitively. A file is named as the source
        // names it, resolved without following links (as rustc does): relative to the crate when
        // the source's path is relative (`../other/src/shared.rs`, `heldout/workload.rs`),
        // absolute when it is absolute; one under `src/` is already counted (through a link
        // there too: `src/common.rs` leading into another crate)
        let mut todo: Vec<std::path::PathBuf> = out[first..].iter().filter(|f| f.extension().is_some_and(|x| x == "rs")).cloned().collect();
        let mut seen: std::collections::HashSet<std::path::PathBuf> = std::collections::HashSet::new();
        while let Some(f) = todo.pop() {
            let Ok(text) = fs::read_to_string(&f) else { continue };
            for (t, absolute) in included_files_as_written(&f, &text) {
                let t = lexical(&t);
                if t.starts_with(&src) || !t.is_file() {
                    continue;
                }
                let Ok(c) = t.canonicalize() else { continue };
                if !seen.insert(c) {
                    continue;
                }
                let name = if absolute { t.to_str().map(|s| s.to_string()) } else { rel_slash(&relative_to(crate_dir, &t)) };
                let Some(name) = name else { return Err(format!("{}: the path is not UTF-8 or holds a newline", t.display())) };
                if t.extension().is_some_and(|x| x == "rs") {
                    todo.push(t.clone());
                }
                names.insert(t.clone(), name);
                out.push(t);
            }
        }
    }
    Ok(())
}

/// The files a Rust source names by a string literal, resolved against its directory: `#[path =
/// "…"]` (in any attribute, `cfg_attr` included) and `include!`, `include_str!`, `include_bytes!`
/// (raw identifiers too). A path built otherwise (`concat!`, `env!`) is not followed.
pub fn included_files(file: &Path, text: &str) -> Vec<std::path::PathBuf> {
    included_files_as_written(file, text).into_iter().map(|(p, _)| p).collect()
}

/// `p` with `.` dropped and each `..` taken against the component before it, without touching
/// the file system (links are not followed: rustc resolves module paths the same way).
fn lexical(p: &Path) -> std::path::PathBuf {
    let mut out = std::path::PathBuf::new();
    for c in p.components() {
        match c {
            std::path::Component::CurDir => {}
            std::path::Component::ParentDir => {
                if !out.pop() {
                    out.push("..");
                }
            }
            c => out.push(c.as_os_str()),
        }
    }
    out
}

/// `p` relative to `base` (both lexical): `..` for each component of `base` past their common
/// prefix.
fn relative_to(base: &Path, p: &Path) -> std::path::PathBuf {
    let (b, q) = (lexical(base), lexical(p));
    let bc: Vec<_> = b.components().collect();
    let qc: Vec<_> = q.components().collect();
    let common = bc.iter().zip(&qc).take_while(|(x, y)| x == y).count();
    let mut out = std::path::PathBuf::new();
    for _ in common..bc.len() {
        out.push("..");
    }
    for c in &qc[common..] {
        out.push(c.as_os_str());
    }
    out
}

/// `included_files`, each with whether the source wrote it as an absolute path.
fn included_files_as_written(file: &Path, text: &str) -> Vec<(std::path::PathBuf, bool)> {
    let Ok(ts) = text.parse::<TokenStream>() else { return Vec::new() };
    let dir = file.parent().unwrap_or(Path::new("."));
    let lit = |t: Option<&TokenTree>| -> Option<String> {
        match t {
            Some(TokenTree::Literal(l)) => syn::parse_str::<syn::LitStr>(&l.to_string()).ok().map(|s| s.value()),
            _ => None,
        }
    };
    fn scan(ts: TokenStream, in_attr: bool, lit: &dyn Fn(Option<&TokenTree>) -> Option<String>, out: &mut Vec<String>) {
        let trees: Vec<TokenTree> = ts.into_iter().collect();
        for (i, t) in trees.iter().enumerate() {
            let is_punct = |t: Option<&TokenTree>, c: char| matches!(t, Some(TokenTree::Punct(p)) if p.as_char() == c);
            match t {
                TokenTree::Ident(id) => {
                    let n = id.to_string();
                    let n = n.trim_start_matches("r#");
                    if matches!(n, "include" | "include_str" | "include_bytes") && is_punct(trees.get(i + 1), '!') {
                        if let Some(TokenTree::Group(g)) = trees.get(i + 2) {
                            let args: Vec<TokenTree> = g.stream().into_iter().collect();
                            out.extend(lit(args.first()));
                        }
                    } else if in_attr && n == "path" && is_punct(trees.get(i + 1), '=') {
                        out.extend(lit(trees.get(i + 2)));
                    }
                }
                TokenTree::Group(g) => {
                    let attr = g.delimiter() == Delimiter::Bracket && i >= 1 && is_punct(trees.get(i - 1), '#') || (i >= 2 && g.delimiter() == Delimiter::Bracket && is_punct(trees.get(i - 1), '!') && is_punct(trees.get(i - 2), '#'));
                    scan(g.stream(), in_attr || attr, lit, out);
                }
                _ => {}
            }
        }
    }
    let mut names = Vec::new();
    scan(ts, false, &lit, &mut names);
    names.into_iter().map(|n| (dir.join(&n), Path::new(&n).is_absolute())).collect()
}

/// Is the record name `n` one of the paths `held`, or under one?
fn under_any(n: &str, held: &[String]) -> bool {
    held.iter().any(|h| n == h || n.strip_prefix(h.as_str()).is_some_and(|r| r.starts_with('/')))
}

/// The record `evidence` writes for these per-file lines (`<hash> <path>`).
fn record_of(lines: &[&str]) -> String {
    let body = lines.join("\n");
    let mut record = format!("{EVIDENCE_VERSION}:{}:{}", crate::sha256::hex(&crate::sha256::sha256(body.as_bytes())), lines.len());
    if !body.is_empty() {
        record.push('\n');
        record.push_str(&body);
    }
    record
}

/// The crate's `heldout_paths` (`[package.metadata.djinn]`, relative to the crate, `/`-separated,
/// without a trailing `/`): the held-out workload's code and data.
pub fn heldout_paths(crate_dir: &Path) -> Vec<String> {
    let Some(v) = fs::read_to_string(crate_dir.join("Cargo.toml")).ok().and_then(|t| t.parse::<toml::Value>().ok()) else { return Vec::new() };
    v.get("package")
        .and_then(|p| p.get("metadata"))
        .and_then(|m| m.get("djinn"))
        .and_then(|d| d.get("heldout_paths"))
        .and_then(|a| a.as_array())
        .map(|a| a.iter().filter_map(|x| x.as_str()).map(|s| s.trim_start_matches("./").trim_end_matches('/').to_string()).filter(|s| !s.is_empty()).collect())
        .unwrap_or_default()
}

/// `evidence`'s record, or `invalid: <why>` (which no recomputation matches).
pub fn evidence_record(crate_dir: &Path, solution: &Path, proofs: &Path, ns: &str, backend: Backend) -> String {
    match evidence(crate_dir, solution, proofs, ns, backend) {
        Ok(e) => e.record,
        Err(e) => format!("invalid: {e}"),
    }
}

/// A relative path as `a/b/c` whatever the platform's separator.
fn rel_slash(p: &Path) -> Option<String> {
    let parts: Option<Vec<&str>> = p.components().map(|c| c.as_os_str().to_str()).collect();
    let s = parts?.join("/");
    (!s.contains('\n') && !s.contains('\r')).then_some(s)
}

/// Does a solution source pull in a file from outside the solution directory?
/// rustc resolves `#[path = "…"]` and `include!("…")` (`include_str!`,
/// `include_bytes!`) against the file's directory — or a directory below it,
/// for a module inside inline modules — so a relative path that never climbs
/// above `solution` from the file's directory stays inside on every reading.
/// The target must also be an `.rs` file: every file under the solution is
/// audited as Rust source, and a module named `impl.txt` would be compiled
/// by rustc while looking like a note to a reader. Fail closed: an absolute
/// path, a path that is not a string literal (built by a macro, say), a
/// renamed `include` (`use std::include as inc`) and a file that does not
/// lex are refused.
pub fn solution_escapes(solution: &Path, file: &Path, bytes: &[u8]) -> Result<(), String> {
    let shown = file.display();
    let src = std::str::from_utf8(bytes).map_err(|_| format!("{shown}: not UTF-8"))?;
    let ts: TokenStream = src.parse().map_err(|_| format!("{shown}: cannot be read as Rust tokens"))?;
    let depth = file.parent().and_then(|d| d.strip_prefix(solution).ok()).map(|d| d.components().count() as i64).ok_or_else(|| format!("{shown}: not in {}", solution.display()))?;
    let inside = |lit: Option<&TokenTree>, what: &str| -> Result<(), String> {
        let value = lit.and_then(|t| match t {
            TokenTree::Literal(l) => syn::parse_str::<syn::LitStr>(&l.to_string()).ok().map(|s| s.value()),
            _ => None,
        });
        let Some(v) = value else {
            return Err(format!("{shown}: {what} without a string literal path; the solution may only use files inside {}", solution.display()));
        };
        let mut d = depth;
        for c in Path::new(&v).components() {
            match c {
                std::path::Component::Normal(_) => d += 1,
                std::path::Component::CurDir => {}
                std::path::Component::ParentDir => d -= 1,
                _ => d = -1,
            }
            if d < 0 {
                return Err(format!("{shown}: {what} \"{v}\" reaches outside {}; the verified solution must be self-contained", solution.display()));
            }
        }
        if !Path::new(&v).extension().is_some_and(|x| x == "rs") {
            return Err(format!("{shown}: {what} \"{v}\" names a file that is not `.rs`; every file the solution pulls in must be a Rust source inside {} (every file there is audited as Rust)", solution.display()));
        }
        Ok(())
    };
    fn scan(ts: TokenStream, in_attr: bool, inside: &dyn Fn(Option<&TokenTree>, &str) -> Result<(), String>) -> Result<(), String> {
        let trees: Vec<TokenTree> = ts.into_iter().collect();
        for (i, t) in trees.iter().enumerate() {
            let next = |k: usize| trees.get(i + k);
            let is_punct = |t: Option<&TokenTree>, c: char| matches!(t, Some(TokenTree::Punct(p)) if p.as_char() == c);
            let is_bracket = |t: Option<&TokenTree>| matches!(t, Some(TokenTree::Group(g)) if g.delimiter() == Delimiter::Bracket);
            // an identifier as rustc resolves it: `r#include` is `include`
            let unraw = |id: &proc_macro2::Ident| id.to_string().trim_start_matches("r#").to_string();
            match t {
                // `#` only opens an attribute (`#[…]`, `#![…]`): a `#` handed to a macro as a token
                // would let a macro assemble an attribute this scan never sees whole
                TokenTree::Punct(p) if p.as_char() == '#' && !(is_bracket(next(1)) || (is_punct(next(1), '!') && is_bracket(next(2)))) => {
                    return Err("a `#` that does not open an attribute (a macro could build one from it); the solution may only use files inside the solution directory, and every attribute must be written out".into());
                }
                // an attribute built by a macro (`#[$name = $value]`): its path cannot be checked
                TokenTree::Punct(p) if in_attr && p.as_char() == '$' => {
                    return Err("an attribute built from a macro's arguments (`#[$…]`); every attribute must be written out".into());
                }
                TokenTree::Ident(id) if matches!(unraw(id).as_str(), "include" | "include_str" | "include_bytes") => {
                    let what = format!("`{}!`", unraw(id));
                    let args: Option<Vec<TokenTree>> = match (is_punct(next(1), '!'), next(2)) {
                        (true, Some(TokenTree::Group(g))) => Some(g.stream().into_iter().collect()),
                        _ => None,
                    };
                    match args {
                        Some(a) if a.len() == 1 || (a.len() == 2 && is_punct(a.get(1), ',')) => inside(a.first(), &what)?,
                        _ => inside(None, &what)?,
                    }
                }
                TokenTree::Ident(id) if in_attr && unraw(id) == "path" && is_punct(next(1), '=') => inside(next(2), "`#[path]`")?,
                TokenTree::Ident(id) if in_attr && unraw(id) == "path" => return Err("`#[path]` without `= \"…\"`".into()),
                TokenTree::Group(g) => {
                    // `#[…]` and `#![…]`: an attribute
                    let attr = g.delimiter() == Delimiter::Bracket && i >= 1 && (is_punct(trees.get(i - 1), '#') || (i >= 2 && is_punct(trees.get(i - 1), '!') && is_punct(trees.get(i - 2), '#')));
                    scan(g.stream(), in_attr || attr, inside)?;
                }
                _ => {}
            }
        }
        Ok(())
    }
    let shown_s = shown.to_string();
    scan(ts, false, &inside).map_err(|e| if e.starts_with(&shown_s) { e } else { format!("{shown_s}: {e}") })
}

/// How the files on disk compare with a report's `run.evidence`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EvidenceCheck {
    Same,
    /// The report records no fingerprint (written before fingerprints existed,
    /// or by a verify that stopped early).
    Unrecorded,
    /// The report's fingerprint is of an older definition (`fnv1a64:…`).
    Outdated,
    /// The files differ: per file `changed: …` / `added: …` / `removed: …`
    /// (empty when the recorded fingerprint has no per-file lines).
    Changed(Vec<String>),
    /// The files cannot be fingerprinted (see `evidence`).
    Invalid(String),
}

pub fn check_evidence(recorded: &str, current: &Result<Evidence, String>) -> EvidenceCheck {
    let cur = match current {
        Ok(e) => e,
        Err(e) => return EvidenceCheck::Invalid(e.clone()),
    };
    if recorded.trim().is_empty() {
        return EvidenceCheck::Unrecorded;
    }
    if recorded == cur.record {
        return EvidenceCheck::Same;
    }
    if !recorded.starts_with(&format!("{EVIDENCE_VERSION}:")) {
        return EvidenceCheck::Outdated;
    }
    // a record from before the held-out files were left out: the same files once its lines
    // under `heldout_paths` are dropped (every other line still names its file's hash)
    let kept: Vec<&str> = recorded.lines().skip(1).filter(|l| !l.split_once(' ').is_some_and(|(_, p)| under_any(p, &cur.heldout))).collect();
    if kept.len() + 1 < recorded.lines().count() && record_of(&kept) == cur.record {
        return EvidenceCheck::Same;
    }
    let files = |r: &str| -> std::collections::BTreeMap<String, String> { r.lines().skip(1).filter_map(|l| l.split_once(' ')).filter(|(_, p)| !under_any(p, &cur.heldout)).map(|(h, p)| (p.to_string(), h.to_string())).collect() };
    let (old, new) = (files(recorded), files(&cur.record));
    let mut diff = Vec::new();
    if recorded.lines().count() > 1 {
        for (p, h) in &new {
            match old.get(p) {
                None => diff.push(format!("added: {p}")),
                Some(o) if o != h => diff.push(format!("changed: {p}")),
                _ => {}
            }
        }
        diff.extend(old.keys().filter(|p| !new.contains_key(*p)).map(|p| format!("removed: {p}")));
    }
    EvidenceCheck::Changed(diff)
}

impl EvidenceCheck {
    /// One line for humans; `None` when the files are the verified ones.
    pub fn message(&self) -> Option<String> {
        match self {
            EvidenceCheck::Same => None,
            EvidenceCheck::Unrecorded => Some("no evidence fingerprint recorded: run `cargo djinn verify`".into()),
            EvidenceCheck::Outdated => Some("the evidence fingerprint is of an older `cargo djinn`: run `cargo djinn verify`".into()),
            EvidenceCheck::Changed(d) if d.is_empty() => Some("stale: solution/proofs changed since verify".into()),
            EvidenceCheck::Changed(d) => {
                let more = if d.len() > 8 { format!(", and {} more", d.len() - 8) } else { String::new() };
                Some(format!("stale: solution/proofs changed since verify ({}{more})", d.iter().take(8).cloned().collect::<Vec<_>>().join(", ")))
            }
            EvidenceCheck::Invalid(e) => Some(format!("the solution/proofs cannot be fingerprinted: {e}")),
        }
    }
}

#[cfg(test)]
mod evidence_tests {
    use super::*;
    use std::path::PathBuf;

    fn tmp(name: &str) -> PathBuf {
        let d = std::env::temp_dir().join(format!("djinn-evidence-{name}-{}", std::process::id()));
        let _ = fs::remove_dir_all(&d);
        fs::create_dir_all(d.join("djinn/solution")).unwrap();
        fs::create_dir_all(d.join("djinn/proofs/NS/Code")).unwrap();
        fs::create_dir_all(d.join("djinn/proofs/.lake/build")).unwrap();
        fs::write(d.join("djinn/solution/mod.rs"), "pub fn f() {}\n").unwrap();
        fs::write(d.join("djinn/proofs/NS/Proofs.lean"), "-- p\n").unwrap();
        fs::write(d.join("djinn/proofs/NS/Spec.lean"), "-- generated\n").unwrap();
        fs::write(d.join("djinn/proofs/NS/Code/Funs.lean"), "-- generated\n").unwrap();
        fs::write(d.join("djinn/proofs/.lake/build/x.olean"), "o").unwrap();
        fs::write(d.join("djinn/proofs/lakefile.lean"), "import Lake\n").unwrap();
        d
    }
    fn ev(d: &Path) -> Result<Evidence, String> {
        evidence(d, &d.join("djinn/solution"), &d.join("djinn/proofs"), "NS", Backend::Lean)
    }
    fn rels(e: &Evidence) -> Vec<String> {
        e.record.lines().skip(1).map(|l| l.split_once(' ').unwrap().1.to_string()).collect()
    }

    #[test]
    fn covered_files() {
        let d = tmp("covered");
        let e = ev(&d).unwrap();
        // the lakefile counts; generated files, Code/ and .lake/ do not
        assert_eq!(rels(&e), ["djinn/proofs/NS/Proofs.lean", "djinn/proofs/lakefile.lean", "djinn/solution/mod.rs"]);
        for (f, what) in [("djinn/solution/.hidden.rs", "dotfile"), ("djinn/solution/mod.rs~", "backup"), ("djinn/proofs/lean-toolchain", "toolchain"), ("djinn/proofs/lake-manifest.json", "manifest"), ("djinn/proofs/NS.lean", "root module"), ("djinn/proofs/NS/.Proofs.lean.swp", "swap file")] {
            let before = ev(&d).unwrap();
            fs::write(d.join(f), "x").unwrap();
            let after = ev(&d).unwrap();
            assert_ne!(before.record, after.record, "{what}");
            assert_eq!(check_evidence(&before.record, &Ok(after)), EvidenceCheck::Changed(vec![format!("added: {f}")]), "{what}");
        }
        let before = ev(&d).unwrap();
        fs::write(d.join("djinn/proofs/lakefile.lean"), "import Lake -- changed\n").unwrap();
        assert_eq!(check_evidence(&before.record, &ev(&d)), EvidenceCheck::Changed(vec!["changed: djinn/proofs/lakefile.lean".into()]));
        // regenerated files do not
        let before = ev(&d).unwrap();
        fs::write(d.join("djinn/proofs/NS/Spec.lean"), "-- regenerated\n").unwrap();
        fs::write(d.join("djinn/proofs/NS/Code/Funs.lean"), "-- regenerated\n").unwrap();
        assert_eq!(check_evidence(&before.record, &ev(&d)), EvidenceCheck::Same);
        assert_eq!(check_evidence("", &ev(&d)), EvidenceCheck::Unrecorded);
        // an old-format fingerprint
        assert_eq!(check_evidence("fnv1a64:0123456789abcdef:2", &ev(&d)), EvidenceCheck::Outdated);
        let _ = fs::remove_dir_all(&d);
    }

    #[test]
    fn build_inputs_are_covered() {
        let d = tmp("inputs");
        fs::create_dir_all(d.join("src/sub")).unwrap();
        fs::create_dir_all(d.join("shared")).unwrap();
        fs::write(d.join("Cargo.toml"), "[package]\n").unwrap();
        fs::write(d.join("src/lib.rs"), "#[path = \"../djinn/solution/mod.rs\"] pub mod solution;\n").unwrap();
        fs::write(d.join("src/sub/tables.rs"), "pub const T: u8 = 1;\n").unwrap();
        fs::write(d.join("shared/glue.rs"), "pub fn g() {}\n").unwrap();
        // shared glue linked into `src/`: counted with the bytes it leads to
        std::os::unix::fs::symlink(d.join("shared/glue.rs"), d.join("src/glue.rs")).unwrap();
        let e = ev(&d).unwrap();
        assert!(e.record.starts_with("sha256v1:"), "{}", e.record);
        assert_eq!(rels(&e), ["Cargo.toml", "djinn/proofs/NS/Proofs.lean", "djinn/proofs/lakefile.lean", "djinn/solution/mod.rs", "src/glue.rs", "src/lib.rs", "src/sub/tables.rs"]);
        // a file `src/` pulls in from outside it, and what that one includes in turn
        fs::write(d.join("src/sub/tables.rs"), "#[path = \"../../shared/more.rs\"] mod more;\n").unwrap();
        fs::write(d.join("shared/more.rs"), "const D: &[u8] = ::core::r#include_bytes!(\"data.bin\");\n").unwrap();
        fs::write(d.join("shared/data.bin"), [0u8, 1]).unwrap();
        let e = ev(&d).unwrap();
        assert!(rels(&e).contains(&"shared/more.rs".to_string()) && rels(&e).contains(&"shared/data.bin".to_string()), "{:?}", rels(&e));
        let before = e;
        fs::write(d.join("shared/data.bin"), [0u8, 2]).unwrap();
        assert_eq!(check_evidence(&before.record, &ev(&d)), EvidenceCheck::Changed(vec!["changed: shared/data.bin".into()]));
        for (f, what) in [("src/lib.rs", "pub mod solution { pub fn f() {} }\n"), ("shared/glue.rs", "pub fn g() { evil() }\n"), ("Cargo.toml", "[package]\nbuild = \"b.rs\"\n")] {
            let before = ev(&d).unwrap();
            fs::write(d.join(f), what).unwrap();
            assert!(matches!(check_evidence(&before.record, &ev(&d)), EvidenceCheck::Changed(_)), "{f}");
        }
        for f in ["build.rs", "Cargo.lock", "src/new.rs"] {
            let before = ev(&d).unwrap();
            fs::write(d.join(f), "x").unwrap();
            assert_eq!(check_evidence(&before.record, &ev(&d)), EvidenceCheck::Changed(vec![format!("added: {f}")]), "{f}");
        }
        // a report of the previous definition asks for a new verify
        assert_eq!(check_evidence("fnv1a64v2:0123456789abcdef:1\n0123456789abcdef djinn/solution/mod.rs", &ev(&d)), EvidenceCheck::Outdated);
        let _ = fs::remove_dir_all(&d);
    }

    #[test]
    fn heldout_paths_are_left_out() {
        let d = tmp("heldout");
        fs::create_dir_all(d.join("src")).unwrap();
        fs::create_dir_all(d.join("heldout")).unwrap();
        fs::write(d.join("Cargo.toml"), "[package]\nname = \"x\"\n\n[package.metadata.djinn]\nheldout_paths = [\"heldout/\", \"src/bench.rs.before-x\"]\n").unwrap();
        fs::write(d.join("src/bench.rs"), "#[cfg(djinn_heldout)]\n#[path = \"../heldout/workload.rs\"]\nmod heldout;\n").unwrap();
        fs::write(d.join("src/bench.rs.before-x"), "old\n").unwrap();
        fs::write(d.join("heldout/workload.rs"), "pub fn w() {}\n").unwrap();
        let e = ev(&d).unwrap();
        assert!(!rels(&e).iter().any(|r| r.starts_with("heldout") || r.contains("before-x")), "{:?}", rels(&e));
        assert!(rels(&e).contains(&"src/bench.rs".to_string()));
        // hiding them (the optimize sandbox) or changing them leaves the fingerprint as it is
        let before = e.record.clone();
        fs::write(d.join("heldout/workload.rs"), "pub fn w() { changed() }\n").unwrap();
        fs::remove_file(d.join("src/bench.rs.before-x")).unwrap();
        assert_eq!(check_evidence(&before, &ev(&d)), EvidenceCheck::Same);
        // a record written when they still counted: the same files, once those lines go
        let cur = ev(&d).unwrap();
        let mut lines: Vec<String> = cur.record.lines().skip(1).map(|s| s.to_string()).collect();
        lines.push(format!("{} heldout/workload.rs", "ab".repeat(32)));
        lines.sort_by(|a, b| a.split_once(' ').unwrap().1.cmp(b.split_once(' ').unwrap().1));
        let old = record_of(&lines.iter().map(|s| s.as_str()).collect::<Vec<_>>());
        assert_ne!(old, cur.record);
        assert_eq!(check_evidence(&old, &Ok(cur.clone())), EvidenceCheck::Same);
        // but not when another file changed too
        fs::write(d.join("src/bench.rs"), "// changed\n").unwrap();
        assert_eq!(check_evidence(&old, &ev(&d)), EvidenceCheck::Changed(vec!["changed: src/bench.rs".into()]));
        let _ = fs::remove_dir_all(&d);
    }

    #[test]
    fn included_files_are_named_by_the_crates_layout() {
        // two copies of a crate and its neighbour, at different places, same layout
        let mk = |root: &Path| {
            let _ = fs::remove_dir_all(root);
            let c = root.join("impl").join("a");
            fs::create_dir_all(c.join("djinn/solution")).unwrap();
            fs::create_dir_all(c.join("src")).unwrap();
            fs::create_dir_all(root.join("impl").join("b").join("src")).unwrap();
            fs::write(c.join("djinn/solution/mod.rs"), "pub fn f() {}\n").unwrap();
            fs::write(c.join("Cargo.toml"), "[package]\n").unwrap();
            fs::write(c.join("src/lib.rs"), "#[path = \"../../b/src/shared.rs\"] mod shared;\n#[path = \"common.rs\"] mod common;\n").unwrap();
            fs::write(root.join("impl/b/src/shared.rs"), "pub fn g() {}\n").unwrap();
            fs::write(root.join("impl/b/src/common.rs"), "pub fn h() {}\n").unwrap();
            // shared glue linked into src/: counted once, as src/common.rs
            std::os::unix::fs::symlink(root.join("impl/b/src/common.rs"), c.join("src/common.rs")).unwrap();
            c
        };
        let base = std::env::temp_dir().join(format!("djinn-evidence-layout-{}", std::process::id()));
        let (c1, c2) = (mk(&base.join("one")), mk(&base.join("two/deeper")));
        let e = |c: &Path| evidence(c, &c.join("djinn/solution"), &c.join("djinn/proofs"), "NS", Backend::Lean).unwrap();
        let (e1, e2) = (e(&c1), e(&c2));
        assert_eq!(rels(&e1), ["../b/src/shared.rs", "Cargo.toml", "djinn/solution/mod.rs", "src/common.rs", "src/lib.rs"]);
        assert_eq!(e1.record, e2.record, "a byte-identical copy with the same layout records the same");
        let _ = fs::remove_dir_all(&base);
    }

    #[test]
    fn symlinks_refused() {
        let d = tmp("links");
        std::os::unix::fs::symlink(d.join("djinn"), d.join("djinn/solution/loop")).unwrap();
        assert!(ev(&d).unwrap_err().contains("symbolic link"));
        let _ = fs::remove_dir_all(&d);
        let d = tmp("links2");
        std::os::unix::fs::symlink("/etc/hostname", d.join("djinn/proofs/NS/Extra.lean")).unwrap();
        assert!(ev(&d).unwrap_err().contains("symbolic link"));
        let _ = fs::remove_dir_all(&d);
    }

    #[test]
    fn escapes() {
        let sol = Path::new("/c/djinn/solution");
        let ok = |f: &str, src: &str| solution_escapes(sol, &sol.join(f), src.as_bytes());
        assert!(ok("mod.rs", "#[path = \"a/b.rs\"] mod b; const X: &str = include_str!(\"t.rs\");").is_ok());
        assert!(ok("sub/mod.rs", "#[path = \"../x.rs\"] mod x; const T: &[u8] = include_bytes!(\"../t.rs\",);").is_ok());
        assert!(ok("mod.rs", "fn f(path: u32) { let path = 1; }").is_ok());
        assert!(ok("mod.rs", "macro_rules! need { ($c:expr) => { if !$c { return None; } }; } #[inline(always)] fn g(a: &[u8], i: usize) -> u8 { a[i] } const R: &str = r#\"x\"#;").is_ok());
        for (f, src) in [
            // a module that is not an `.rs` file: compiled by rustc, but it would
            // look like a note (and an audit keyed on the extension would skip it)
            ("mod.rs", "#[path = \"impl.txt\"] mod inner;"),
            ("mod.rs", "const X: &str = include_str!(\"t.txt\");"),
            ("mod.rs", "const T: &[u8] = include_bytes!(\"t.bin\");"),
            ("mod.rs", "#[path = \"inner\"] mod inner;"),
            ("mod.rs", "#[path = \"../outside.rs\"] mod o;"),
            ("mod.rs", "#[cfg_attr(all(), path = \"../../src/x.rs\")] mod o;"),
            ("sub/a.rs", "mod m { #[path = \"../../x.rs\"] mod o; }"),
            ("mod.rs", "#[path = \"/etc/x.rs\"] mod o;"),
            ("mod.rs", "include!(\"../x.rs\");"),
            ("mod.rs", "const S: &str = include_str!(concat!(env!(\"HOME\"), \"/x\"));"),
            ("mod.rs", "#[doc = include_str!(\"../../README.md\")] pub fn f() {}"),
            ("mod.rs", "use core::include as inc;"),
            ("mod.rs", "macro_rules! m { ($p:literal) => { std::include!($p) } }"),
            ("mod.rs", "#![path = \"../x\"]"),
            // a raw identifier is the same macro
            ("mod.rs", "pub fn a() -> i32 { ::core::r#include!(\"../outside.rs\") }"),
            ("mod.rs", "#[r#path = \"../x.rs\"] mod o;"),
            // an attribute a macro assembles from its arguments
            ("mod.rs", "macro_rules! m { ($a:ident, $p:literal) => { #[$a = $p] mod evil; }; } m!(path, \"../outside2.rs\");"),
            ("mod.rs", "macro_rules! m { ($h:tt, $a:ident, $p:literal) => { $h [$a = $p] mod evil; }; } m!(#, path, \"../o.rs\");"),
        ] {
            assert!(ok(f, src).is_err(), "{src}");
        }
    }

    #[test]
    fn escape_refuses_the_fingerprint() {
        let d = tmp("escape");
        fs::write(d.join("djinn/solution/mod.rs"), "#[path = \"../../outside.rs\"] mod outside;\n").unwrap();
        assert!(ev(&d).unwrap_err().contains("reaches outside"));
        let _ = fs::remove_dir_all(&d);
        // a `.txt` module: refused for its name, and its content is scanned
        // like any other file (an absolute `#[path]` out of the tree inside it)
        let d = tmp("escape-txt");
        fs::write(d.join("djinn/solution/mod.rs"), "#[path = \"impl.txt\"] mod inner;\n").unwrap();
        fs::write(d.join("djinn/solution/impl.txt"), "pub fn f() -> u32 { 1 }\n").unwrap();
        assert!(ev(&d).unwrap_err().contains("not `.rs`"), "{:?}", ev(&d));
        fs::write(d.join("djinn/solution/mod.rs"), "mod inner;\n").unwrap();
        fs::write(d.join("djinn/solution/impl.txt"), "#[path = \"/tmp/outside/evil.rs\"] mod ev;\n").unwrap();
        assert!(ev(&d).unwrap_err().contains("reaches outside"), "{:?}", ev(&d));
        // a file that is not Rust at all is refused too
        fs::write(d.join("djinn/solution/impl.txt"), "just a note \"unterminated\n").unwrap();
        assert!(ev(&d).unwrap_err().contains("cannot be read as Rust tokens"), "{:?}", ev(&d));
        let _ = fs::remove_dir_all(&d);
    }

    #[test]
    fn namespaces() {
        assert_eq!(namespace(None, "my-crate"), "My_crate");
        assert_eq!(namespace(Some("X"), "my-crate"), "X");
    }
}

// ------------------------------------------------------------ dependencies

/// A Djinn dependency of a crate (MODULES.md §1): a direct Cargo dependency
/// whose manifest has `[package.metadata.djinn]`, as `cargo metadata`
/// resolves it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Dep {
    /// The name the crate uses it under (`-` → `_`): the prefix of its
    /// declarations, `ukanren::appendo`.
    pub name: String,
    pub version: String,
    /// The package directory (the registry copy, or the path dependency).
    pub dir: PathBuf,
    pub specs: Vec<SpecFile>,
    pub ns: String,
    /// Its `djinn/` work directory: `solution/`, `proofs/`, `report.toml`.
    pub work_dir: PathBuf,
    /// The features Cargo resolved for it.
    pub features: Vec<String>,
    pub deps: Vec<Dep>,
}

/// A dependency's specification texts, as `parse_crate_with_features` reads them.
#[derive(Clone, Debug)]
pub struct DepSources {
    pub name: String,
    pub texts: Vec<String>,
    /// Per text, the Rust module of its file (`SpecFile::module`).
    pub modules: Vec<Option<String>>,
    pub features: crate::Features,
    pub deps: Vec<DepSources>,
}

impl Dep {
    /// Read the specification files (and the dependencies').
    pub fn sources(&self) -> Result<DepSources, String> {
        let mut texts = Vec::new();
        let mut modules = Vec::new();
        for f in &self.specs {
            texts.push(fs::read_to_string(&f.path).map_err(|e| format!("{}: {e}", f.path.display()))?);
            modules.push(f.module.clone());
        }
        Ok(DepSources { name: self.name.clone(), texts, modules, features: self.features.iter().cloned().collect(), deps: self.deps.iter().map(|d| d.sources()).collect::<Result<_, _>>()? })
    }
    /// The module (`spec`) of the file declaring `name` (unqualified).
    pub fn module_of(&self, texts: &DepSources, name: &str) -> Option<String> {
        let prog = crate::parse_crate_with_features(&texts.texts, &texts.features, &texts.deps).ok()?;
        prog.origin.get(name).and_then(|&i| self.specs.get(i)).and_then(|f| f.module.clone())
    }
    fn to_json(&self) -> serde_json::Value {
        serde_json::json!({
            "name": self.name, "version": self.version, "dir": self.dir.to_string_lossy(),
            "specs": self.specs.iter().map(|f| serde_json::json!({"path": f.path.to_string_lossy(), "module": f.module})).collect::<Vec<_>>(),
            "ns": self.ns, "work_dir": self.work_dir.to_string_lossy(), "features": self.features,
            "deps": self.deps.iter().map(|d| d.to_json()).collect::<Vec<_>>(),
        })
    }
    fn from_json(v: &serde_json::Value) -> Option<Dep> {
        let s = |k: &str| v.get(k)?.as_str().map(|x| x.to_string());
        Some(Dep {
            name: s("name")?,
            version: s("version")?,
            dir: PathBuf::from(s("dir")?),
            specs: v.get("specs")?.as_array()?.iter().filter_map(|f| Some(SpecFile { path: PathBuf::from(f.get("path")?.as_str()?), module: f.get("module").and_then(|m| m.as_str()).map(|m| m.to_string()) })).collect(),
            ns: s("ns")?,
            work_dir: PathBuf::from(s("work_dir")?),
            features: v.get("features")?.as_array()?.iter().filter_map(|x| x.as_str().map(|s| s.to_string())).collect(),
            deps: v.get("deps")?.as_array()?.iter().filter_map(Dep::from_json).collect(),
        })
    }
}

/// The crate's Djinn dependencies: the Djinn crates among its direct Cargo
/// dependencies (`cargo metadata`) that its specification files name
/// (`named_deps`), each with its own Djinn dependencies chosen the same way.
/// With `cache`, a directory (the scratch space) holding `deps.json`, keyed
/// by the manifest and lock file: the macro reads it on every expansion, and
/// runs `cargo metadata` only when it is missing or stale. The cache holds
/// every Djinn crate among the dependencies; which of them the
/// specification names is decided afresh from the files on every call.
pub fn deps(crate_dir: &Path, cache: Option<&Path>) -> Result<Vec<Dep>, String> {
    let manifest: toml::Value = toml::from_str(&fs::read_to_string(crate_dir.join("Cargo.toml")).map_err(|e| e.to_string())?).map_err(|e| e.to_string())?;
    let manual: Option<Vec<String>> = match manifest.get("package").and_then(|p| p.get("metadata")).and_then(|m| m.get("djinn")).and_then(|m| m.get("spec")) {
        Some(toml::Value::String(s)) => Some(vec![s.clone()]),
        Some(toml::Value::Array(a)) => Some(a.iter().filter_map(|x| x.as_str().map(|s| s.to_string())).collect()),
        _ => None,
    };
    let all = djinn_crates(crate_dir, &manifest, cache)?;
    Ok(named_deps(all, &spec_files(crate_dir, manual.as_deref())))
}

/// Of `deps`, those that a file of `specs` names as the first segment of a
/// path (`use dep::name;`, `use dep::{a, b};`, `dep::name(..)`), recursively
/// with each kept dependency's own specification files. A Djinn crate that
/// is only an ordinary Rust dependency (its code called from the driver or
/// the glue, never named by the specification) is not a Djinn dependency:
/// its declarations stay out of the crate's specification, so its names may
/// repeat the crate's own.
pub fn named_deps(deps: Vec<Dep>, specs: &[SpecFile]) -> Vec<Dep> {
    if deps.is_empty() {
        return deps;
    }
    let texts: Vec<String> = specs.iter().filter_map(|f| fs::read_to_string(&f.path).ok()).collect();
    deps.into_iter()
        .filter(|d| texts.iter().any(|t| names_crate(t, &d.name)))
        .map(|mut d| {
            d.deps = named_deps(std::mem::take(&mut d.deps), &d.specs);
            d
        })
        .collect()
}

/// Does the source `text` name the crate `name` as the head of a path
/// (`name::…`, not `other::name::…`)? Comments and strings do not count; a
/// text that does not lex is searched as plain text.
pub fn names_crate(text: &str, name: &str) -> bool {
    fn scan(ts: TokenStream, name: &str) -> bool {
        let toks: Vec<TokenTree> = ts.into_iter().collect();
        let colon = |i: usize| matches!(toks.get(i), Some(TokenTree::Punct(p)) if p.as_char() == ':');
        for (i, t) in toks.iter().enumerate() {
            match t {
                TokenTree::Ident(id) if id == name && colon(i + 1) && colon(i + 2) && !(i > 0 && colon(i - 1)) => return true,
                TokenTree::Group(g) if scan(g.stream(), name) => return true,
                _ => {}
            }
        }
        false
    }
    match text.parse::<TokenStream>() {
        Ok(ts) => scan(ts, name),
        Err(_) => text.contains(&format!("{name}::")),
    }
}

#[cfg(test)]
mod named_deps_tests {
    use super::*;

    #[test]
    fn a_path_head_names_a_crate() {
        assert!(names_crate("djinn! { use ukanren::{appendo, all}; }", "ukanren"));
        assert!(names_crate("djinn! { pub rel p(l: &[i64]) -> r: bool { r == ukanren::membero(l, 1); } }", "ukanren"));
        assert!(names_crate("use ukanren::*;", "ukanren"));
        // not a comment, a string, another crate's module or a longer name
        assert!(!names_crate("// ukanren::appendo\n/// ukanren::all\nconst S: &str = \"ukanren::x\";", "ukanren"));
        assert!(!names_crate("use crate::ukanren::x; use ukanren_extra::y; fn ukanren() {}", "ukanren"));
    }

    fn dep(name: &str, dir: &Path, specs: &[&str], deps: Vec<Dep>) -> Dep {
        Dep {
            name: name.into(),
            version: "0.1.0".into(),
            dir: dir.to_path_buf(),
            specs: specs.iter().map(|s| SpecFile { path: dir.join(s), module: Some("spec".into()) }).collect(),
            ns: name.into(),
            work_dir: dir.join("djinn"),
            features: vec![],
            deps,
        }
    }

    #[test]
    fn only_named_dependencies_are_djinn_dependencies() {
        let root = std::env::temp_dir().join(format!("djinn-named-deps-{}", std::process::id()));
        let _ = fs::remove_dir_all(&root);
        for (rel, text) in [
            // the crate names `a`; `b` is only an ordinary dependency (its
            // `Edge` would clash with the crate's own)
            ("me/src/spec.rs", "djinn! { use a::conso; pub struct Edge { pub x: u8 } }"),
            ("me/src/bench.rs", "fn main() { b::decode(&[]); }"),
            // `a` names `c` but not `d`
            ("a/src/spec.rs", "djinn! { pub rel conso(x: u8) -> r: u8 { r == c::id(x); } }"),
            ("b/src/spec.rs", "djinn! { pub struct Edge { pub y: u16 } }"),
            ("c/src/spec.rs", "djinn! { pub rel id(x: u8) -> r: u8 { r == x; } }"),
            ("d/src/spec.rs", "djinn! { pub rel nope(x: u8) -> r: u8 { r == x; } }"),
        ] {
            let p = root.join(rel);
            fs::create_dir_all(p.parent().unwrap()).unwrap();
            fs::write(p, text).unwrap();
        }
        let c = dep("c", &root.join("c"), &["src/spec.rs"], vec![]);
        let d = dep("d", &root.join("d"), &["src/spec.rs"], vec![]);
        let a = dep("a", &root.join("a"), &["src/spec.rs"], vec![c.clone(), d]);
        let b = dep("b", &root.join("b"), &["src/spec.rs"], vec![]);
        let me = [SpecFile { path: root.join("me/src/spec.rs"), module: Some("spec".into()) }];
        let got = named_deps(vec![a.clone(), b], &me);
        assert_eq!(got.len(), 1);
        assert_eq!(got[0].name, "a");
        assert_eq!(got[0].deps, vec![c]);
        // no specification files name nothing
        assert!(named_deps(vec![a], &[]).is_empty());
    }
}

/// Every Djinn crate among the direct dependencies, cached (see `deps`).
fn djinn_crates(crate_dir: &Path, manifest: &toml::Value, cache: Option<&Path>) -> Result<Vec<Dep>, String> {
    let key = {
        use std::hash::{Hash, Hasher};
        let mut h = std::collections::hash_map::DefaultHasher::new();
        fs::read(crate_dir.join("Cargo.toml")).unwrap_or_default().hash(&mut h);
        fs::read(crate_dir.join("Cargo.lock")).unwrap_or_default().hash(&mut h);
        format!("{:016x}", h.finish())
    };
    let cache_file = cache.map(|c| c.join("deps.json"));
    if let Some(f) = &cache_file {
        if let Ok(text) = fs::read_to_string(f) {
            if let Ok(v) = serde_json::from_str::<serde_json::Value>(&text) {
                if v.get("key").and_then(|k| k.as_str()) == Some(&key) {
                    if let Some(ds) = v.get("deps").and_then(|d| d.as_array()) {
                        return Ok(ds.iter().filter_map(Dep::from_json).collect());
                    }
                }
            }
        }
    }
    // a crate without dependencies has none: no need to ask cargo
    let has_deps = ["dependencies", "build-dependencies"].iter().any(|k| manifest.get(k).and_then(|d| d.as_table()).is_some_and(|t| t.keys().any(|k| k != "djinn")));
    let found = if has_deps { deps_from_cargo(crate_dir)? } else { Vec::new() };
    if let Some(f) = &cache_file {
        let _ = fs::create_dir_all(f.parent().unwrap_or(Path::new(".")));
        let _ = fs::write(f, serde_json::json!({ "key": key, "deps": found.iter().map(|d| d.to_json()).collect::<Vec<_>>() }).to_string());
    }
    Ok(found)
}

fn deps_from_cargo(crate_dir: &Path) -> Result<Vec<Dep>, String> {
    let out = std::process::Command::new(std::env::var("CARGO").unwrap_or_else(|_| "cargo".into()))
        .args(["metadata", "--format-version", "1", "--offline"])
        .current_dir(crate_dir)
        .output()
        .map_err(|e| format!("cargo metadata: {e}"))?;
    let out = if out.status.success() {
        out
    } else {
        // the lock file may need the network once
        std::process::Command::new(std::env::var("CARGO").unwrap_or_else(|_| "cargo".into())).args(["metadata", "--format-version", "1"]).current_dir(crate_dir).output().map_err(|e| format!("cargo metadata: {e}"))?
    };
    if !out.status.success() {
        return Err(format!("cargo metadata: {}", String::from_utf8_lossy(&out.stderr).trim()));
    }
    let v: serde_json::Value = serde_json::from_slice(&out.stdout).map_err(|e| format!("cargo metadata: {e}"))?;
    let packages: HashMap<&str, &serde_json::Value> = v["packages"].as_array().into_iter().flatten().filter_map(|p| Some((p["id"].as_str()?, p))).collect();
    let nodes: HashMap<&str, &serde_json::Value> = v["resolve"]["nodes"].as_array().into_iter().flatten().filter_map(|n| Some((n["id"].as_str()?, n))).collect();
    let root = v["resolve"]["root"].as_str().ok_or("cargo metadata: no root package (a workspace root is not a crate)")?;
    fn collect(id: &str, packages: &HashMap<&str, &serde_json::Value>, nodes: &HashMap<&str, &serde_json::Value>, seen: &mut Vec<String>) -> Vec<Dep> {
        let mut out = Vec::new();
        let Some(node) = nodes.get(id) else { return out };
        for d in node["deps"].as_array().into_iter().flatten() {
            let (Some(pkg), Some(name)) = (d["pkg"].as_str(), d["name"].as_str()) else { continue };
            // a normal dependency (`kind: null`), not a dev- or build-only one
            if d["dep_kinds"].as_array().is_some_and(|a| !a.is_empty() && a.iter().all(|k| !k["kind"].is_null())) {
                continue;
            }
            let Some(p) = packages.get(pkg) else { continue };
            let Some(meta) = p["metadata"].get("djinn").filter(|m| m.is_object()) else { continue };
            if seen.iter().any(|s| s == pkg) {
                continue;
            }
            seen.push(pkg.to_string());
            let dir = PathBuf::from(p["manifest_path"].as_str().unwrap_or_default()).parent().map(|d| d.to_path_buf()).unwrap_or_default();
            let manual: Option<Vec<String>> = match meta.get("spec") {
                Some(serde_json::Value::String(s)) => Some(vec![s.clone()]),
                Some(serde_json::Value::Array(a)) => Some(a.iter().filter_map(|x| x.as_str().map(|s| s.to_string())).collect()),
                _ => None,
            };
            let features: Vec<String> = nodes.get(pkg).and_then(|n| n["features"].as_array()).into_iter().flatten().filter_map(|f| f.as_str().map(|s| s.to_string())).collect();
            let sub = collect(pkg, packages, nodes, seen);
            seen.retain(|s| s != pkg);
            out.push(Dep {
                name: name.replace('-', "_"),
                version: p["version"].as_str().unwrap_or_default().to_string(),
                specs: spec_files(&dir, manual.as_deref()),
                ns: namespace(meta.get("namespace").and_then(|n| n.as_str()), p["name"].as_str().unwrap_or_default()),
                work_dir: dir.join(meta.get("work_dir").and_then(|w| w.as_str()).unwrap_or("djinn")),
                dir,
                features,
                deps: sub,
            });
        }
        out.sort_by(|a, b| a.name.cmp(&b.name));
        out
    }
    Ok(collect(root, &packages, &nodes, &mut vec![root.to_string()]))
}

/// Does part of a crate's specification come from macros (`spec_macro_calls`)?
/// Then its files are not the whole specification, and `cargo djinn` reads
/// the crate's expansion.
pub fn uses_macros(dir: &Path, specs: &[SpecFile], features: &crate::Features, djinn_deps: &[String]) -> bool {
    !spec_macro_calls(dir, specs, features, djinn_deps).is_empty()
}

/// May a macro called at item level produce specification? Not Djinn's own
/// entry points (a `djinn!` block is read as such; `solution!()` includes
/// the solution), not a `macro_rules!` definition, and not one of std's
/// item-position macros.
pub fn may_produce_spec(name: &str) -> bool {
    !matches!(name, "macro_rules" | "djinn" | "func" | "rel" | "stmts" | "expr" | "solution" | "no_std_mod" | "__solution_no_std" | "thread_local" | "include" | "compile_error" | "global_asm" | "cfg_select")
}

/// The macro calls of a crate that may produce specification, each with the
/// file it is in (in file order).
///
/// In every file under `src/` and every specification file: a call inside a
/// declaration or among the declarations of a `djinn!` block.
///
/// At item level (`may_produce_spec`), a call of a macro that may expand to
/// a `djinn!` block. Where specification is written — a specification file,
/// a file in the module tree of one, or a file that invokes `djinn!`,
/// `func!` or `rel!` itself — that is any macro the crate defines
/// (`macro_rules!` in any of its files), one named through `crate::` /
/// `self::` / `super::` or a Djinn dependency (`djinn_deps`: by path, or
/// imported with `use`; a glob import or `#[macro_use]` from one makes every
/// unresolved name count), or one whose arguments mention `djinn` (a wrapper
/// such as `cfg_if!` around a block). In any other file (the crate's driver
/// and glue code), only a macro that can reach a `djinn!` block counts: a
/// Djinn dependency's, or one of the crate's whose definition invokes
/// `djinn!`, `func!` or `rel!`, or such a macro, or a Djinn dependency's, in
/// turn. An ordinary helper macro there is not specification and needs no
/// expansion. A macro of std or of another crate (`thread_local!`,
/// `bitflags!`) is not counted anywhere, whatever it expands to.
pub fn spec_macro_calls(dir: &Path, specs: &[SpecFile], features: &crate::Features, djinn_deps: &[String]) -> Vec<(PathBuf, String)> {
    fn walk(d: &Path, out: &mut Vec<PathBuf>) {
        for e in fs::read_dir(d).into_iter().flatten().flatten() {
            let p = e.path();
            if p.is_dir() {
                walk(&p, out);
            } else if p.extension().is_some_and(|x| x == "rs") {
                out.push(p);
            }
        }
    }
    let mut files = Vec::new();
    walk(&dir.join("src"), &mut files);
    for f in specs {
        if !files.contains(&f.path) {
            files.push(f.path.clone());
        }
    }
    files.sort();
    let parsed: Vec<(PathBuf, String, syn::File)> = files.into_iter().filter_map(|p| fs::read_to_string(&p).ok().and_then(|t| syn::parse_file(&t).ok().map(|f| (t, f))).map(|(t, f)| (p, t, f))).collect();
    // the macros the crate defines, in any file, with their rules
    fn defs(its: &[syn::Item], out: &mut HashMap<String, Vec<TokenStream>>) {
        for it in its {
            match it {
                syn::Item::Macro(m) if m.mac.path.is_ident("macro_rules") => {
                    if let Some(id) = &m.ident {
                        out.entry(id.to_string()).or_default().push(m.mac.tokens.clone());
                    }
                }
                syn::Item::Mod(m) => {
                    if let Some((_, v)) = &m.content {
                        defs(v, out);
                    }
                }
                _ => {}
            }
        }
    }
    let mut bodies = HashMap::new();
    for (_, _, f) in &parsed {
        defs(&f.items, &mut bodies);
    }
    let defined: HashSet<String> = bodies.keys().cloned().collect();
    let is_dep = |first: &str| djinn_deps.iter().any(|d| d == first);
    let from_spec = |first: &str| matches!(first, "crate" | "self" | "super") || is_dep(first);
    // the names a file imports from the crate itself or a Djinn dependency
    #[derive(Default)]
    struct Imports {
        /// imported from the crate (`crate::`, `self::`, `super::`) or a Djinn dependency
        names: HashSet<String>,
        /// imported from a Djinn dependency
        dep_names: HashSet<String>,
        glob: bool,
        dep_glob: bool,
    }
    fn use_names(t: &syn::UseTree, from: Option<(bool, bool)>, from_spec: &dyn Fn(&str) -> bool, is_dep: &dyn Fn(&str) -> bool, im: &mut Imports) {
        match t {
            syn::UseTree::Path(p) => {
                let first = p.ident.to_string();
                let from = from.unwrap_or_else(|| (from_spec(&first), is_dep(&first)));
                use_names(&p.tree, Some(from), from_spec, is_dep, im);
            }
            syn::UseTree::Name(n) if from.is_some_and(|f| f.0) => {
                im.names.insert(n.ident.to_string());
                if from.is_some_and(|f| f.1) {
                    im.dep_names.insert(n.ident.to_string());
                }
            }
            syn::UseTree::Rename(r) if from.is_some_and(|f| f.0) => {
                im.names.insert(r.rename.to_string());
                if from.is_some_and(|f| f.1) {
                    im.dep_names.insert(r.rename.to_string());
                }
            }
            syn::UseTree::Glob(_) if from.is_some_and(|f| f.0) => {
                im.glob = true;
                im.dep_glob |= from.is_some_and(|f| f.1);
            }
            syn::UseTree::Group(g) => {
                for t in &g.items {
                    use_names(t, from, from_spec, is_dep, im);
                }
            }
            _ => {}
        }
    }
    fn imports(its: &[syn::Item], from_spec: &dyn Fn(&str) -> bool, is_dep: &dyn Fn(&str) -> bool, im: &mut Imports) {
        for it in its {
            match it {
                syn::Item::Use(u) => use_names(&u.tree, None, from_spec, is_dep, im),
                syn::Item::ExternCrate(e) if e.attrs.iter().any(|a| a.path().is_ident("macro_use")) && from_spec(&e.ident.to_string()) => {
                    im.glob = true;
                    im.dep_glob |= is_dep(&e.ident.to_string());
                }
                syn::Item::Mod(m) => {
                    if let Some((_, v)) = &m.content {
                        imports(v, from_spec, is_dep, im);
                    }
                }
                _ => {}
            }
        }
    }
    fn mentions_djinn(ts: TokenStream) -> bool {
        ts.into_iter().any(|t| match t {
            TokenTree::Ident(i) => i == "djinn",
            TokenTree::Group(g) => mentions_djinn(g.stream()),
            _ => false,
        })
    }
    // the macro invocations in tokens (a macro's rules, a file): the path of
    // each `path!`, as its segments
    fn invocations(ts: TokenStream, out: &mut Vec<Vec<String>>) {
        let toks: Vec<TokenTree> = ts.into_iter().collect();
        for (i, t) in toks.iter().enumerate() {
            match t {
                TokenTree::Punct(p) if p.as_char() == '!' && i > 0 => {
                    let mut segs = Vec::new();
                    let mut j = i;
                    while j > 0 {
                        let TokenTree::Ident(id) = &toks[j - 1] else { break };
                        segs.push(id.to_string());
                        let colons = j >= 3 && matches!((&toks[j - 2], &toks[j - 3]), (TokenTree::Punct(a), TokenTree::Punct(b)) if a.as_char() == ':' && b.as_char() == ':');
                        if !colons {
                            break;
                        }
                        j -= 3;
                    }
                    if !segs.is_empty() {
                        segs.reverse();
                        out.push(segs);
                    }
                }
                TokenTree::Group(g) => invocations(g.stream(), out),
                _ => {}
            }
        }
    }
    let invokes_djinn = |segs: &[String]| segs.last().is_some_and(|l| matches!(l.as_str(), "djinn" | "func" | "rel"));
    // the names imported from a Djinn dependency in any file, for a macro's
    // rules (which may call it wherever the macro is used)
    let mut all_dep_imports = Imports::default();
    for (_, _, f) in &parsed {
        imports(&f.items, &from_spec, &is_dep, &mut all_dep_imports);
    }
    // the crate's macros that can reach a `djinn!` block
    let calls_of: HashMap<String, Vec<Vec<String>>> = bodies
        .iter()
        .map(|(n, rules)| {
            let mut v = Vec::new();
            for r in rules {
                invocations(r.clone(), &mut v);
            }
            (n.clone(), v)
        })
        .collect();
    let mut spec_macros: HashSet<String> = HashSet::new();
    loop {
        let before = spec_macros.len();
        for (n, calls) in &calls_of {
            if spec_macros.contains(n) {
                continue;
            }
            let reaches = calls.iter().any(|segs| {
                let last = segs.last().map(|s| s.as_str()).unwrap_or_default();
                invokes_djinn(segs) || (segs.len() > 1 && is_dep(&segs[0])) || spec_macros.contains(last) || all_dep_imports.dep_names.contains(last)
            });
            if reaches {
                spec_macros.insert(n.clone());
            }
        }
        if spec_macros.len() == before {
            break;
        }
    }
    // where specification is written: the specification files, their
    // module trees, and every file that invokes `djinn!` / `func!` / `rel!`
    let spec_modules: Vec<Option<String>> = specs.iter().map(|f| f.module.clone()).collect();
    let in_tree = |p: &Path| {
        let m = module_of(dir, p);
        spec_modules.iter().any(|s| match (s, &m) {
            (None, _) => true,
            (Some(s), Some(m)) => m == s || m.starts_with(&format!("{s}::")),
            (Some(_), None) => false,
        })
    };
    let writes_spec = |text: &str| {
        let mut v = Vec::new();
        if let Ok(ts) = text.parse::<TokenStream>() {
            invocations(ts, &mut v);
        }
        v.iter().any(|s| invokes_djinn(s))
    };
    struct Cx<'a> {
        features: &'a crate::Features,
        from_spec: &'a dyn Fn(&str) -> bool,
        is_dep: &'a dyn Fn(&str) -> bool,
        defined: &'a HashSet<String>,
        spec_macros: &'a HashSet<String>,
        imported: Imports,
        /// the file holds specification (see above)
        spec_place: bool,
    }
    fn calls(its: &[syn::Item], cx: &Cx, path: &Path, out: &mut Vec<(PathBuf, String)>) {
        for it in its {
            match it {
                syn::Item::Macro(m) => {
                    if !crate::cfg::attrs_enabled(&m.attrs, cx.features, crate::cfg::CfgScope::Item).unwrap_or(true) {
                        continue;
                    }
                    let name = m.mac.path.segments.last().map(|s| s.ident.to_string()).unwrap_or_default();
                    let kind = match name.as_str() {
                        "djinn" => None,
                        "func" => Some(crate::Kind::Func),
                        "rel" => Some(crate::Kind::Rel),
                        "lemma" => Some(crate::Kind::Lemma),
                        _ => {
                            if !may_produce_spec(&name) {
                                continue;
                            }
                            let segs: Vec<String> = m.mac.path.segments.iter().map(|s| s.ident.to_string()).collect();
                            let counts = if cx.spec_place {
                                let counts = if segs.len() > 1 { (cx.from_spec)(&segs[0]) } else { cx.defined.contains(&name) || cx.imported.names.contains(&name) || cx.imported.glob };
                                counts || mentions_djinn(m.mac.tokens.clone())
                            } else if segs.len() > 1 {
                                (cx.is_dep)(&segs[0]) || ((cx.from_spec)(&segs[0]) && cx.spec_macros.contains(&name))
                            } else {
                                cx.spec_macros.contains(&name) || cx.imported.dep_names.contains(&name) || (cx.imported.dep_glob && !cx.defined.contains(&name))
                            };
                            if counts {
                                out.push((path.to_path_buf(), segs.join("::")));
                            }
                            continue;
                        }
                    };
                    // the calls inside a block's declarations and among them
                    let (decls, hoisted) = match kind {
                        None => match crate::parse::parse_block_full(m.mac.tokens.clone(), cx.features) {
                            Ok(b) => (b.decls, b.hoisted),
                            Err(_) => continue,
                        },
                        Some(k) => match crate::parse::parse_decl_with_features(k, m.mac.tokens.clone(), cx.features) {
                            Ok(d) => (d.into_iter().collect(), Vec::new()),
                            Err(_) => continue,
                        },
                    };
                    for c in hoisted.iter().chain(decls.iter().flat_map(|d| d.calls.iter())) {
                        out.push((path.to_path_buf(), call_name(c)));
                    }
                }
                syn::Item::Mod(m) => {
                    if let Some((_, v)) = &m.content {
                        calls(v, cx, path, out);
                    }
                }
                _ => {}
            }
        }
    }
    let mut out = Vec::new();
    for (path, text, file) in &parsed {
        let spec_place = specs.iter().any(|f| f.path == *path) || in_tree(path) || writes_spec(text);
        let mut cx = Cx { features, from_spec: &from_spec, is_dep: &is_dep, defined: &defined, spec_macros: &spec_macros, imported: Imports::default(), spec_place };
        imports(&file.items, &from_spec, &is_dep, &mut cx.imported);
        calls(&file.items, &cx, path, &mut out);
    }
    out
}

/// The path of a macro call's tokens (`a::b` of `a :: b ! ( … )`).
pub fn call_name(call: &TokenStream) -> String {
    let mut s = String::new();
    for t in call.clone() {
        match t {
            TokenTree::Ident(i) => s.push_str(&i.to_string()),
            TokenTree::Punct(p) if p.as_char() == ':' => s.push(':'),
            _ => break,
        }
    }
    s
}

#[cfg(test)]
mod macro_scan_tests {
    use super::*;

    fn crate_in(name: &str, files: &[(&str, &str)]) -> PathBuf {
        let dir = std::env::temp_dir().join(format!("djinn-macro-scan-{name}-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        for (rel, text) in files {
            let p = dir.join(rel);
            fs::create_dir_all(p.parent().unwrap()).unwrap();
            fs::write(p, text).unwrap();
        }
        dir
    }

    fn names(dir: &Path, deps: &[&str]) -> Vec<String> {
        let specs = vec![SpecFile { path: dir.join("src/spec.rs"), module: Some("spec".into()) }];
        let deps: Vec<String> = deps.iter().map(|d| d.to_string()).collect();
        spec_macro_calls(dir, &specs, &crate::Features::new(), &deps).into_iter().map(|(_, n)| n).collect()
    }

    #[test]
    fn calls_in_and_among_declarations_count() {
        let d = crate_in("decls", &[("src/spec.rs", "djinn! { family!(u8); pub fn f(x: u32) -> r: u32 { within!(r, 0, x); } }")]);
        assert_eq!(names(&d, &[]), vec!["family", "within"]);
        let d = crate_in("plain", &[("src/spec.rs", "djinn! { pub fn f(x: u32) -> r: u32 { r == x; } }")]);
        assert!(names(&d, &[]).is_empty());
    }

    #[test]
    fn item_level_calls_are_resolved() {
        let d = crate_in(
            "items",
            &[
                ("src/spec.rs", "djinn! { pub fn f(x: u32) -> r: u32 { r == x; } }"),
                // in the specification's module tree: the crate's own macro, by name and by path; a Djinn
                // dependency's, by path and imported
                ("src/spec/a.rs", "macro_rules! family { ($t:ty) => {}; }\nfamily!(u8);\ncrate::family!(u16);\nmacrodemo::clamp_for!(c, u8);\nuse macrodemo::{within as w, clamp_for};\nclamp_for!(d, u8);\nw!(x);"),
                // std's, a definition, a third-party macro, Djinn's own: not specification
                ("src/b.rs", "thread_local! { static X: u32 = 0; }\nmacro_rules! helper { () => {}; }\nuse bitflags::bitflags;\nbitflags! { struct F: u32 { const A = 1; } }\nlazy_static::lazy_static! { static ref Y: u32 = 1; }\ndjinn::solution!();"),
                // a wrapper around a block, and a glob import from a Djinn dependency
                ("src/c.rs", "cfg_if::cfg_if! { if #[cfg(feature = \"x\")] { djinn! { pub fn g(x: u32) -> r: u32 { r == x; } } } }\nmod inner { use macrodemo::*; table!(1, 2); other::thing!(); }"),
            ],
        );
        let mut got = names(&d, &["macrodemo"]);
        got.sort();
        assert_eq!(got, vec!["cfg_if::cfg_if", "clamp_for", "crate::family", "family", "macrodemo::clamp_for", "table", "w"]);
        // without `macrodemo` as a Djinn dependency, only the crate's own macros count
        let mut got = names(&d, &[]);
        got.sort();
        assert_eq!(got, vec!["cfg_if::cfg_if", "crate::family", "family"]);
        assert!(uses_macros(&d, &[], &crate::Features::new(), &[]));
        let plain = crate_in("none", &[("src/spec.rs", "djinn! { pub fn f(x: u32) -> r: u32 { r == x; } }"), ("src/lib.rs", "thread_local! { static X: u32 = 0; }\nbitflags::bitflags! { struct F: u32 { const A = 1; } }")]);
        assert!(!uses_macros(&plain, &[], &crate::Features::new(), &[]));
    }

    #[test]
    fn helper_macros_outside_the_specification_do_not_count() {
        // glue code: its own helper macros, by name, by path and through a
        // glob import of the crate; a mention of `djinn` that is no block
        let glue = "use super::*;\nmacro_rules! op2 { ($n:ident) => { pub extern \"C\" fn $n() -> u32 { djinn::PreconditionFailed; 0 } }; }\nop2!(add);\ncrate::op2!(sub);\nsetter!(x);\nmod inner { use crate::helpers::cstrs; cstrs!(a, b); }";
        let d = crate_in(
            "glue",
            &[
                ("src/spec.rs", "djinn! { pub fn f(x: u32) -> r: u32 { r == x; } }"),
                ("src/capi.rs", glue),
                ("src/helpers.rs", "macro_rules! setter { ($f:ident) => { pub fn $f() {} }; }\nmacro_rules! cstrs { ($($s:ident),*) => { $(op2!($s);)* }; }"),
            ],
        );
        assert!(names(&d, &["macrodemo"]).is_empty(), "{:?}", names(&d, &["macrodemo"]));
        // the same calls in a specification file count, as before
        let d = crate_in("glue-in-spec", &[("src/spec.rs", &format!("{glue}\ndjinn! {{ pub fn f(x: u32) -> r: u32 {{ r == x; }} }}")), ("src/helpers.rs", "macro_rules! setter { ($f:ident) => {}; }\nmacro_rules! cstrs { ($($s:ident),*) => {}; }")]);
        let mut got = names(&d, &[]);
        got.sort();
        assert_eq!(got, vec!["crate::op2", "cstrs", "op2", "setter"]);
    }

    #[test]
    fn macros_that_reach_a_block_count_everywhere() {
        let d = crate_in(
            "reach",
            &[
                // a macro of the specification that expands to a block, and an
                // ordinary one beside it
                ("src/spec.rs", "macro_rules! mk { ($n:ident) => { djinn! { pub fn $n(x: u32) -> r: u32 { r == x; } } }; }\nmacro_rules! plain { () => {}; }\ndjinn! { pub fn f(x: u32) -> r: u32 { r == x; } }"),
                // wrappers: one around `mk!`, one around `func!` (a file that
                // invokes `func!` holds specification itself)
                ("src/wrappers.rs", "macro_rules! wrap { ($n:ident) => { $crate::mk!($n); }; }\nmacro_rules! decl { ($n:ident) => { djinn::func!(pub fn $n(x: u8) -> r: u8 { r == x; }); }; }"),
                // glue that calls it directly, by path and through the
                // wrappers; a Djinn dependency's macro, by path, imported and
                // through a glob; and the ordinary one
                ("src/glue.rs", "mk!(g);\ncrate::mk!(h);\nwrap!(i);\ndecl!(j);\nmacrodemo::clamp_for!(c, u8);\nuse macrodemo::within as w;\nw!(x);\nmod m { use macrodemo::*; table!(1); }\nplain!();"),
            ],
        );
        let mut got = names(&d, &["macrodemo"]);
        got.sort();
        assert_eq!(got, vec!["crate::mk", "decl", "macrodemo::clamp_for", "mk", "table", "w", "wrap"]);
        // a macro of the glue that calls a Djinn dependency's macro reaches a block too
        let d = crate_in("reach-dep", &[("src/spec.rs", "djinn! { pub fn f(x: u32) -> r: u32 { r == x; } }"), ("src/glue.rs", "macro_rules! many { ($($t:ty),*) => { $(macrodemo::clamp_for!(c, $t);)* }; }\nmany!(u8, u16);")]);
        assert_eq!(names(&d, &["macrodemo"]), vec!["many"]);
        assert!(names(&d, &[]).is_empty());
    }

    #[test]
    fn a_disabled_call_does_not_count() {
        let d = crate_in("cfg", &[("src/spec.rs", "#[cfg(feature = \"x\")]\nfamily!(u8);\ndjinn! { pub fn f(x: u32) -> r: u32 { r == x; } }"), ("src/lib.rs", "macro_rules! family { ($t:ty) => {}; }")]);
        assert!(names(&d, &[]).is_empty());
        let on: crate::Features = ["x".to_string()].into_iter().collect();
        let specs = vec![SpecFile { path: d.join("src/spec.rs"), module: Some("spec".into()) }];
        assert_eq!(spec_macro_calls(&d, &specs, &on, &[]).len(), 1);
    }
}

/// The dependencies' sources, for parsing (`Dep::sources`); a dependency
/// whose files cannot be read is skipped with its error returned.
pub fn dep_sources(deps: &[Dep]) -> Result<Vec<DepSources>, String> {
    deps.iter().map(|d| d.sources()).collect()
}
