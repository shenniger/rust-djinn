//! The specification as rustc expands it: declarations that macros produce.
//!
//! Under `djinn-expand` (`rust-djinn/expand`: rustc as a library, stopped
//! after expansion) the `djinn!` macro leaves every declaration behind as a
//! trace (`macros::trace`), and the driver reads the traces back from the
//! expanded crate with the position and the hygiene of every token, together
//! with the crate's `struct`, `enum`, `const` and `fn` items and their module
//! paths. A block typed into a source file and one produced by a macro look
//! the same to it.
//!
//! A macro call inside a declaration is hoisted by `djinn!` to item position
//! right after the declaration's trace, where rustc expands it; its result
//! comes back through `djinn::stmts!` or `djinn::expr!`, whose traces follow
//! the declaration's in the expanded crate in the order of the calls
//! (pre-order, since an expansion is placed where the call was). `fill`
//! puts each piece back in the place of its call.
//!
//! The rest of `cargo djinn` keeps reading specification files. What the
//! expansion adds is written as *synthetic* specification files under
//! `.djinnscratch/expand/` (`synthesize`), which stand in for the user's in
//! `Config::specs`: a file whose declarations call macros, with each such
//! declaration replaced in place by its filled text (on its first line, the
//! line count kept), and the declarations and Rust items that macros
//! generate appended to the file of the call that produced them. A crate
//! whose expansion holds neither has no synthetic file, and every command
//! reads exactly the files it read before. Error positions inside a
//! synthetic file map back to the user's tokens (`locate`).
//!
//! The snapshot is taken once per process and feature set, with the
//! crate's active features (`Config::cargo_feature_args`): `#[cfg]` selects
//! the specification as it selects the rest of the crate. Without the
//! driver (not installed, or `DJINN_EXPAND=off`) nothing is synthesized; a
//! declaration that calls a macro is then an error (`require`).

use crate::config::Config;
use djinn_syntax::project::{Dep, SpecFile};
use serde::Deserialize;
use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex, OnceLock};
use std::{env, fs};

/// A source position: file (index into `Snapshot::files`; `usize::MAX`
/// when not a local file), 1-based line, 1-based column in characters.
#[derive(Deserialize, Clone, Copy, Debug, PartialEq, Eq)]
pub struct Pos(pub usize, pub usize, pub usize);

const NOWHERE: Pos = Pos(usize::MAX, 0, 0);

/// A trace: `decl` (a declaration), `stmts` or `expr` (a hoisted macro's
/// result), as token units with one position and one hygiene mark each.
#[derive(Deserialize, Clone, Debug)]
pub struct Trace {
    pub kind: String,
    pub name: String,
    /// `a::b` for `crate::a::b`; empty at the crate root.
    pub module: String,
    /// The user-visible macro call that produced it.
    pub call: Pos,
    /// Did a macro produce the `djinn!` block?
    pub generated: bool,
    /// rustc's tokens (an operator such as `->` is one), a group's open and
    /// close delimiters (an empty group is one unit).
    pub tokens: Vec<String>,
    pub positions: Vec<Pos>,
    #[serde(default)]
    pub hygiene: Vec<u32>,
}

/// A Rust item of the crate as rustc prints it after expansion, with the
/// traits its `#[derive]` named (gone from the expanded item).
#[derive(Deserialize, Clone, Debug)]
pub struct Item {
    pub kind: String,
    pub name: String,
    pub module: String,
    pub pos: Pos,
    pub generated: bool,
    pub text: String,
    pub derives: Vec<String>,
}

#[derive(Deserialize, Clone, Debug)]
pub struct Snapshot {
    #[serde(rename = "crate")]
    pub crate_name: String,
    /// Source files, relative to the crate directory.
    pub files: Vec<String>,
    /// In the order of the expanded crate.
    pub traces: Vec<Trace>,
    pub items: Vec<Item>,
}

/// A declaration with its macro calls filled in.
#[derive(Clone, Debug)]
pub struct Filled {
    /// Index into `Snapshot::traces`.
    pub trace: usize,
    pub units: Vec<String>,
    pub positions: Vec<Pos>,
    pub hygiene: Vec<u32>,
    /// Did it call a macro (so that the text differs from the trace's)?
    pub calls: bool,
    /// Did hygiene rename a binder apart (`hygiene_rename`; the text differs
    /// from the trace's then, calls or not)?
    pub renamed: bool,
    /// The canonical text as written, calls unexpanded: what the `djinn!`
    /// macro computes, and the build gate compares (`DeclStatus::written`).
    pub written: String,
    /// The canonical text of every piece it was filled with, as the
    /// `djinn::stmts!` / `djinn::expr!` macro sees it (`gate::check_piece`).
    pub pieces: Vec<String>,
}

impl Filled {
    pub fn text(&self) -> String {
        self.units.join(" ")
    }
}

/// An error in putting the pieces together, at a position of the snapshot.
#[derive(Debug)]
pub struct FillError(pub Pos, pub String);

impl Snapshot {
    /// Every declaration with its calls filled from the pieces that follow it.
    pub fn fill(&self) -> Result<Vec<Filled>, FillError> {
        let mut out = Vec::new();
        let mut i = 0;
        while i < self.traces.len() {
            let t = &self.traces[i];
            let idx = i;
            i += 1;
            if t.kind != "decl" {
                return Err(FillError(t.call, format!("a `djinn::{}!` that fills no macro call: it is what a macro called inside a declaration expands to, not an item of its own", t.kind)));
            }
            let mut pieces = Vec::new();
            let hyg = |t: &Trace| if t.hygiene.len() == t.tokens.len() { t.hygiene.clone() } else { vec![0; t.tokens.len()] };
            let (units, positions, hygiene) = self.fill_units(&t.tokens, &t.positions, &hyg(t), &mut i, t.call, &mut pieces)?;
            let mut f = Filled { trace: idx, calls: !pieces.is_empty(), renamed: false, units, positions, hygiene, written: canonical_units(&t.tokens), pieces };
            hygiene_rename(&mut f).map_err(|(p, m)| FillError(if p.0 == usize::MAX { t.call } else { p }, m))?;
            out.push(f);
        }
        Ok(out)
    }

    /// The units with each macro call replaced by the next piece (a piece's
    /// own calls are filled first: they come right after it). A piece is
    /// checked against its call: it records the user-visible call that
    /// produced it, which is the call itself when the user wrote it, or the
    /// call of the enclosing trace (`outer`) when a macro's expansion did.
    #[allow(clippy::type_complexity)]
    fn fill_units(&self, units: &[String], positions: &[Pos], hygiene: &[u32], i: &mut usize, outer: Pos, pieces: &mut Vec<String>) -> Result<(Vec<String>, Vec<Pos>, Vec<u32>), FillError> {
        let mut out_u = Vec::new();
        let mut out_p = Vec::new();
        let mut out_h = Vec::new();
        let mut k = 0;
        while k < units.len() {
            let Some(end) = call_end(units, k) else {
                out_u.push(units[k].clone());
                out_p.push(positions.get(k).copied().unwrap_or(NOWHERE));
                out_h.push(hygiene.get(k).copied().unwrap_or(0));
                k += 1;
                continue;
            };
            let call_pos = positions.get(k).copied().unwrap_or(NOWHERE);
            let call_text = units[k..end].join(" ");
            let p = match self.traces.get(*i) {
                Some(p) if p.kind == "stmts" || p.kind == "expr" => p,
                _ => return Err(FillError(call_pos, format!("`{call_text}` expands to no `djinn::stmts!` or `djinn::expr!`: a macro called in a constraint must expand to exactly one of them (plus any Rust items)"))),
            };
            if p.call.0 != usize::MAX && call_pos.0 != usize::MAX && p.call != call_pos && p.call != outer {
                return Err(FillError(call_pos, format!("`{call_text}` here should be followed by its own expansion, but the next `djinn::{}!` comes from the call at {}:{}:{}: a macro in a constraint must expand to exactly one `djinn::stmts!` or `djinn::expr!`", p.kind, self.files.get(p.call.0).cloned().unwrap_or_default(), p.call.1, p.call.2)));
            }
            *i += 1;
            pieces.push(canonical_units(&p.tokens));
            let ph = if p.hygiene.len() == p.tokens.len() { p.hygiene.clone() } else { vec![0; p.tokens.len()] };
            let (pu, pp, phy) = self.fill_units(&p.tokens, &p.positions, &ph, i, p.call, pieces)?;
            // an expression in parentheses, so that precedence is the macro
            // author's; statements as one `__djinn_splice { … }`, which stands
            // where the call stood (under its `#[cfg]`, after its `=>`)
            let (open, close) = if p.kind == "expr" { ("(", ")") } else { ("{", "}") };
            if p.kind == "stmts" {
                out_u.push(djinn_syntax::parse::SPLICE.into());
                out_p.push(call_pos);
                out_h.push(0);
            }
            out_u.push(open.into());
            out_p.push(call_pos);
            out_h.push(0);
            out_u.extend(pu);
            out_p.extend(pp);
            out_h.extend(phy);
            out_u.push(close.into());
            out_p.push(call_pos);
            out_h.push(0);
            k = end;
            // a statement macro's call ends with `;`, as its statements do
            if p.kind == "stmts" && units.get(k).is_some_and(|u| u == ";") {
                k += 1;
            }
        }
        Ok((out_u, out_p, out_h))
    }
}

/// Identifiers that never name a macro called in a constraint: the same list
/// as the macro's (`djinn_syntax::parse::macro_call_end`).
const NOT_MACROS: &[&str] = &["if", "else", "match", "for", "in", "while", "loop", "return", "let", "as", "mut", "ref", "some", "exists", "any", "cases", "where", "not", "true", "false", "fn", "rel", "lemma", "pub", "vec"];

fn is_ident(u: &str) -> bool {
    let mut c = u.chars();
    c.next().is_some_and(|c| c.is_alphabetic() || c == '_') && c.all(|c| c.is_alphanumeric() || c == '_')
}

/// Is a macro call at `k` (`a::b ! (…)`)? The index past its group: the
/// rule the macro hoists calls by (`djinn_syntax::parse::macro_call_end`).
fn call_end(units: &[String], k: usize) -> Option<usize> {
    let mut i = k;
    if units.get(i).is_some_and(|u| u == "::") {
        i += 1;
    }
    loop {
        match units.get(i) {
            Some(u) if is_ident(u) && !NOT_MACROS.contains(&u.as_str()) => i += 1,
            _ => return None,
        }
        if units.get(i).is_some_and(|u| u == "::") {
            i += 1;
            continue;
        }
        break;
    }
    if !units.get(i).is_some_and(|u| u == "!") {
        return None;
    }
    i += 1;
    match units.get(i).map(|s| s.as_str()) {
        Some("()" | "[]" | "{}") => Some(i + 1),
        Some(o @ ("(" | "[" | "{")) => {
            let c = match o {
                "(" => ")",
                "[" => "]",
                _ => "}",
            };
            let mut depth = 0usize;
            for (j, u) in units.iter().enumerate().skip(i) {
                if u == o {
                    depth += 1;
                } else if u == c {
                    depth -= 1;
                    if depth == 0 {
                        return Some(j + 1);
                    }
                }
            }
            None
        }
        _ => None,
    }
}

/// Hygiene. rustc keeps two equal identifiers apart when a `macro_rules!`
/// wrote one of them (they carry different marks); the specification
/// language compares names. So a binder a macro introduces (`some k`,
/// `any k`, `for k in`, a closure's `|k|`) is renamed apart (`k_1`, …)
/// wherever its mark goes, when the declaration also holds a `k` with
/// another mark; a parameter or the result named like an identifier with
/// another mark is an error, as the same mismatch is in Rust. Declarations
/// without such a clash keep every name.
fn hygiene_rename(f: &mut Filled) -> Result<(), (Pos, String)> {
    let u = &f.units;
    let h = &f.hygiene;
    if h.iter().all(|&x| x == h.first().copied().unwrap_or(0)) {
        return Ok(());
    }
    // the header: parameters `( p : T , … )` and the result `-> r :`
    let kw = u.iter().position(|x| x == "fn" || x == "rel" || x == "lemma").unwrap_or(0);
    // a lemma has no header: its body (`{` or `:`) follows its name
    let lemma = u.get(kw).is_some_and(|x| x == "lemma");
    let params = if lemma { (kw + 2).min(u.len()) } else { (kw..u.len()).find(|&i| u[i] == "(" || u[i] == "()").unwrap_or(u.len()) };
    let body = if lemma { params } else { (params..u.len()).find(|&i| u[i] == "{").unwrap_or(u.len()) };
    // binders in the body
    let mut binders = Vec::new();
    let mut i = body;
    while i < u.len() {
        let w = u[i].as_str();
        if matches!(w, "some" | "exists" | "any" | "for") && i + 1 < u.len() && is_ident(&u[i + 1]) {
            // `exists a: T, b: U {` / `for a: T, b: U {`: every binder before
            // the brace; `for a in …` / `exists a in …`: the one before `in`
            let typed = w != "any";
            let mut j = i + 1;
            let mut expect = true;
            let mut d = 0i32;
            while j < u.len() {
                match u[j].as_str() {
                    "(" | "[" => d += 1,
                    ")" | "]" => d -= 1,
                    // commas inside `<…>` belong to a type
                    "<" if typed => d += 1,
                    ">" if typed => d -= 1,
                    "{" | ";" if d == 0 => break,
                    "in" if d == 0 && (w == "for" || w == "exists") => break,
                    "," if d == 0 && typed => {
                        expect = true;
                        j += 1;
                        continue;
                    }
                    _ => {}
                }
                if expect && is_ident(&u[j]) {
                    binders.push(j);
                }
                expect = false;
                j += 1;
            }
        } else if w == "|" && i > 0 && u[i - 1] == "(" {
            // a closure's parameters: `( | a , b | …`
            let mut j = i + 1;
            while j < u.len() && u[j] != "|" {
                if is_ident(&u[j]) && (u[j - 1] == "|" || u[j - 1] == ",") {
                    binders.push(j);
                }
                j += 1;
            }
        }
        i += 1;
    }
    for b in binders {
        let (name, mark) = (f.units[b].clone(), f.hygiene[b]);
        if mark == 0 || !(0..f.units.len()).any(|j| f.units[j] == name && f.hygiene[j] != mark) {
            continue;
        }
        let mut k = 1;
        let fresh = loop {
            let c = format!("{name}_{k}");
            if !f.units.contains(&c) {
                break c;
            }
            k += 1;
        };
        for j in 0..f.units.len() {
            if f.units[j] == name && f.hygiene[j] == mark {
                f.units[j] = fresh.clone();
            }
        }
        f.renamed = true;
    }
    // then the header, against what is left
    let u = &f.units;
    let h = &f.hygiene;
    let clash = |i: usize| (0..u.len()).any(|j| j != i && u[j] == u[i] && h[j] != h[i]);
    let mut depth = 0i32;
    for i in params..body {
        match u[i].as_str() {
            "(" | "[" | "{" => depth += 1,
            ")" | "]" | "}" => depth -= 1,
            _ => {}
        }
        let named = (depth == 1 && u.get(i + 1).is_some_and(|x| x == ":") && i > 0 && (u[i - 1] == "(" || u[i - 1] == ","))
            || (depth == 0 && i > 0 && u[i - 1] == "->" && u.get(i + 1).is_some_and(|x| x == ":"));
        if named && is_ident(&u[i]) && clash(i) {
            let j = (0..u.len()).find(|&j| j != i && u[j] == u[i] && h[j] != h[i]).unwrap();
            return Err((f.positions[j], format!("`{}` here is not the declaration's `{}`: one of the two comes from a macro's own text, and as in Rust (macro hygiene) a name a macro writes does not reach the other's; pass the name to the macro as an argument", u[j], u[i])));
        }
    }
    Ok(())
}

/// The canonical text (`project::canonical`) of units: what `djinn!` itself
/// computes from the same tokens.
fn canonical_units(units: &[String]) -> String {
    units.join(" ").parse::<proc_macro2::TokenStream>().map(|ts| djinn_syntax::project::canonical(&ts)).unwrap_or_else(|_| units.join(" "))
}

// ------------------------------------------------------------- the snapshot

/// `<crate>/.djinnscratch/expand`: the snapshot, the synthetic files and the
/// driver's target directory.
pub fn dir(cfg: &Config) -> PathBuf {
    cfg.crate_dir.join(".djinnscratch").join("expand")
}

pub fn snapshot_path(cfg: &Config) -> PathBuf {
    dir(cfg).join("snapshot.json")
}

/// The specification as the expansion makes it (see the module doc).
pub struct Synthetic {
    pub snap: Snapshot,
    /// `Config::specs` while the expansion is used: the user's files, the
    /// synthetic one in place of each the expansion changes, and synthetic
    /// files for macro output elsewhere.
    pub specs: Vec<SpecFile>,
    /// Per synthetic file (by path): where each filled declaration's text is.
    pub layouts: HashMap<PathBuf, Vec<Segment>>,
    /// Declarations with their macro calls filled in.
    pub filled: Vec<Filled>,
    /// How many declarations macros generated.
    pub generated: usize,
}

/// A filled declaration's text in a synthetic file: 1-based line, 0-based
/// character column, index into `Synthetic::filled`.
#[derive(Clone, Copy, Debug)]
pub struct Segment {
    pub line: usize,
    pub col: usize,
    pub filled: usize,
}

impl Synthetic {
    /// The text as written (`Filled::written`) of a declaration whose text
    /// differs from what the `djinn!` macro sees: its macro calls were filled
    /// in, or hygiene renamed a binder a macro introduced. `None` for one
    /// whose verified text is its written text.
    pub fn written(&self, name: &str) -> Option<String> {
        self.filled.iter().find(|f| (f.calls || f.renamed) && self.snap.traces[f.trace].name == name).map(|f| f.written.clone())
    }
    /// Did a macro generate the declaration (its `djinn!` block is a macro's
    /// output, with no text of its own in any file)?
    pub fn generated(&self, name: &str) -> bool {
        self.filled.iter().any(|f| self.snap.traces[f.trace].generated && self.snap.traces[f.trace].name == name)
    }
    /// The pieces a declaration was filled with.
    pub fn pieces(&self, name: &str) -> Vec<String> {
        self.filled.iter().find(|f| self.snap.traces[f.trace].name == name).map(|f| f.pieces.clone()).unwrap_or_default()
    }
}

type Cache = Mutex<HashMap<(PathBuf, String), Result<Option<Arc<Synthetic>>, String>>>;

fn cache() -> &'static Cache {
    static C: OnceLock<Cache> = OnceLock::new();
    C.get_or_init(|| Mutex::new(HashMap::new()))
}

fn key(cfg: &Config) -> (PathBuf, String) {
    (cfg.crate_dir.clone(), cfg.features.iter().cloned().collect::<Vec<_>>().join(","))
}

static DISABLED: AtomicBool = AtomicBool::new(false);

/// Read the source files only, in this process (the editor, which works on
/// unsaved buffers).
pub fn disable() {
    DISABLED.store(true, Ordering::Relaxed);
}

/// The driver, if it is to be used: `[package.metadata.djinn] expand`,
/// `DJINN_EXPAND` (`off` disables it), or `djinn-expand` on `PATH`.
pub fn driver(cfg: &Config) -> Option<PathBuf> {
    if cfg.expand == "off" || DISABLED.load(Ordering::Relaxed) {
        return None;
    }
    if cfg.expand.contains('/') {
        let p = PathBuf::from(&cfg.expand);
        return p.is_file().then_some(p);
    }
    env::var_os("PATH").and_then(|paths| env::split_paths(&paths).map(|d| d.join(&cfg.expand)).find(|p| p.is_file()))
}

/// The expansion of the crate, taken once per process and feature set.
/// `Ok(None)` without the driver; `Err` when the crate does not expand (a
/// compile error of the user's) or the pieces do not fit.
pub fn synthetic(cfg: &Config) -> Result<Option<Arc<Synthetic>>, String> {
    let k = key(cfg);
    if let Some(s) = cache().lock().unwrap().get(&k) {
        return s.clone();
    }
    let r = match driver(cfg) {
        None => Ok(None),
        Some(d) => run(cfg, &d).and_then(|snap| synthesize(cfg, snap)).map(|s| Some(Arc::new(s))),
    };
    cache().lock().unwrap().insert(k, r.clone());
    r
}

/// Before reading the specification: the expansion's error, if any; and
/// without the driver, an error when a declaration calls a macro (its
/// expansion cannot be read, and the declaration must not be read without
/// it).
pub fn require(cfg: &Config) -> Result<(), String> {
    if synthetic(cfg)?.is_some() {
        deps(cfg)?;
        return Ok(());
    }
    fn walk<'a>(ds: &'a [Dep], out: &mut Vec<&'a Dep>) {
        for d in ds {
            out.push(d);
            walk(&d.deps, out);
        }
    }
    let mut all = Vec::new();
    walk(&cfg.deps, &mut all);
    if let Some(d) = all.into_iter().find(|d| dep_uses_macros(d)) {
        return Err(format!(
            "the Djinn dependency `{}` produces part of its specification with macros, whose expansion `cargo djinn` reads through `djinn-expand`, but there is no driver: build rust-djinn/expand (docs/implementation-notes/MACROS.md) and name it with [package.metadata.djinn] expand, DJINN_EXPAND, or on PATH",
            d.name
        ));
    }
    let why = if cfg.expand == "off" || DISABLED.load(Ordering::Relaxed) { "the expansion is off (`DJINN_EXPAND=off`)".to_string() } else { format!("there is no `{}` driver", cfg.expand) };
    const HOW: &str = "build rust-djinn/expand (docs/implementation-notes/MACROS.md) and name it with [package.metadata.djinn] expand, DJINN_EXPAND, or on PATH";
    for (f, text) in cfg.spec_texts()? {
        if let Ok(p) = djinn_syntax::parse_program_with_features(&text, &cfg.features) {
            if let Some(d) = p.decls.iter().find(|d| !d.calls.is_empty()) {
                return Err(format!("{}: error: `{}` calls a macro, whose expansion `cargo djinn` reads from the crate through `djinn-expand`, but {why}: {HOW}", cfg.rel(&f.path), d.name));
            }
        }
    }
    // a macro called at item level or among a block's declarations may
    // produce declarations, which would be missing from the specification
    let names: Vec<String> = cfg.deps.iter().map(|d| d.name.clone()).collect();
    if let Some((file, call)) = djinn_syntax::project::spec_macro_calls(&cfg.crate_dir, &cfg.spec_sources(), &cfg.features, &names).into_iter().next() {
        return Err(format!(
            "{}: error: `{call}!` is called where it may produce specification, which `cargo djinn` reads from the crate's expansion through `djinn-expand`, but {why}: {HOW}",
            cfg.rel(&file)
        ));
    }
    Ok(())
}

/// The channel the driver is built on: `djinn-expand.toolchain` next to it
/// (written by its build script). The driver links librustc_driver
/// dynamically, so it cannot be asked: it does not start outside `rustup run
/// <channel>`.
fn toolchain(driver: &Path) -> Result<String, String> {
    // beside the binary as named, and beside the binary a symlink (one into
    // `~/.cargo/bin`, as the install guide puts the other tools) points at
    let mut dirs = vec![driver.parent().unwrap_or(Path::new(".")).to_path_buf()];
    if let Some(real) = fs::canonicalize(driver).ok().and_then(|p| p.parent().map(Path::to_path_buf)) {
        if !dirs.contains(&real) {
            dirs.push(real);
        }
    }
    for dir in &dirs {
        if let Ok(s) = fs::read_to_string(dir.join("djinn-expand.toolchain")) {
            return Ok(s.trim().to_string());
        }
    }
    Err(format!("{}: no `djinn-expand.toolchain` beside the driver says which toolchain it is built on", driver.display()))
}

/// The toolchain's own `cargo` and `rustc`, by path (`rustup which`).
/// `rustup run <channel> cargo` resolves `cargo` through PATH, where another
/// installation (Homebrew's) may stand in front of rustup's proxies: its
/// stable rustc would then compile the dependencies, which the driver's
/// nightly cannot read (E0514). `None` when rustup cannot say.
fn toolchain_bins(channel: &str) -> Option<(PathBuf, PathBuf)> {
    let which = |tool: &str| {
        let o = Command::new("rustup").args(["which", "--toolchain", channel, tool]).output().ok().filter(|o| o.status.success())?;
        let p = PathBuf::from(String::from_utf8_lossy(&o.stdout).trim());
        p.is_file().then_some(p)
    };
    Some((which("cargo")?, which("rustc")?))
}

/// Run the driver: `cargo check` of the library target on the driver's
/// toolchain, with the crate's features, with the driver as cargo's workspace
/// wrapper (it execs the real rustc for every other crate), into its own
/// target directory.
pub fn run(cfg: &Config, driver: &Path) -> Result<Snapshot, String> {
    // `djinn::solution!()` includes the solution module: a crate not yet
    // translated gets the placeholder `translate` would write
    let sol = cfg.solution_dir().join("mod.rs");
    if !sol.exists() {
        let _ = fs::create_dir_all(cfg.solution_dir());
        let _ = fs::write(&sol, "//! LLM-owned: the implementation of the `func`s of the specification.\n");
    }
    let features = cfg.features.iter().cloned().collect::<Vec<_>>().join(",");
    run_in(cfg, driver, &cfg.crate_name, &cfg.cargo_feature_args(), &features, &snapshot_path(cfg), false)
}

/// The driver's run for `package` (the crate, or one of its Djinn
/// dependencies, which cargo builds with the features the crate's
/// dependency graph gives it), from the crate's directory, writing the
/// snapshot to `out`.
fn run_in(cfg: &Config, driver: &Path, package: &str, feature_args: &[String], features: &str, out: &Path, dependency: bool) -> Result<Snapshot, String> {
    let channel = toolchain(driver)?;
    let d = dir(cfg);
    if let Some(p) = out.parent() {
        fs::create_dir_all(p).map_err(|e| format!("{}: {e}", p.display()))?;
    }
    let _ = fs::remove_file(out);
    // under `rustup run`, which exports the library path the driver loads
    // librustc_driver from; the toolchain's cargo and rustc by path where
    // rustup names them, so that no other cargo on PATH stands in
    let bins = toolchain_bins(&channel);
    let mut cmd = Command::new("rustup");
    cmd.args(["run", &channel]);
    match &bins {
        Some((cargo, rustc)) => cmd.arg(cargo).env("RUSTC", rustc),
        None => cmd.arg("cargo"),
    };
    // a dependency in a target directory of its own: in the crate's, cargo
    // compiled it as an ordinary dependency and would find it fresh (the
    // selected package never finishes under the driver, so it is always
    // compiled again)
    cmd.args(["check", "--quiet", "--lib", "-p", package, "--target-dir"])
        .arg(d.join(if dependency { "target-deps" } else { "target" }))
        .args(feature_args)
        .env("DJINN_EXPAND_OUT", out)
        .env("DJINN_GATE", "off")
        // the features the macros evaluate `#[cfg]` under, also when the
        // crate's build script does not forward them; the driver hands them
        // to the selected package alone (as `DJINN_ACTIVE_FEATURES`): set for
        // the whole build, they would reach every dependency whose build
        // script does not forward its own, and a Djinn dependency would
        // resolve its feature profile from this crate's features
        .env("DJINN_EXPAND_FEATURES", features)
        .env_remove("DJINN_ACTIVE_FEATURES")
        .env_remove("RUSTUP_TOOLCHAIN")
        .env_remove("DJINN_VERIFYING")
        .current_dir(&cfg.crate_dir);
    // a dependency outside the workspace is no workspace member: the driver
    // is every crate's wrapper then (it still compiles only the selected one)
    if dependency {
        cmd.env("RUSTC_WRAPPER", driver).env_remove("RUSTC_WORKSPACE_WRAPPER");
    } else {
        cmd.env("RUSTC_WORKSPACE_WRAPPER", driver).env_remove("RUSTC_WRAPPER");
    }
    let o = cmd.output().map_err(|e| format!("rustup run {channel} cargo check: {e}"))?;
    if !o.status.success() {
        let err = String::from_utf8_lossy(&o.stderr);
        let tail: Vec<&str> = err.lines().rev().take(40).collect::<Vec<_>>().into_iter().rev().collect();
        return Err(format!("`{package}` does not expand (cargo check on {channel}, with djinn-expand):\n{}", tail.join("\n")));
    }
    let text = fs::read_to_string(out).map_err(|e| format!("{}: {e} (the driver wrote no snapshot)", out.display()))?;
    serde_json::from_str(&text).map_err(|e| format!("{}: {e}", out.display()))
}

// ------------------------------------------------------------- Djinn dependencies

/// Does macro output make up part of a dependency's specification
/// (`djinn_syntax::project::uses_macros`)?
fn dep_uses_macros(dep: &Dep) -> bool {
    let features: djinn_syntax::Features = dep.features.iter().cloned().collect();
    let names: Vec<String> = dep.deps.iter().map(|d| d.name.clone()).collect();
    djinn_syntax::project::uses_macros(&dep.dir, &dep.specs, &features, &names)
}

/// The Cargo package name of a dependency (its directory's manifest), which
/// `-p` needs: `Dep::name` is the crate name (`-` → `_`).
fn package_name(dep: &Dep) -> String {
    fs::read_to_string(dep.dir.join("Cargo.toml"))
        .ok()
        .and_then(|t| t.parse::<toml::Value>().ok())
        .and_then(|v| v.get("package").and_then(|p| p.get("name")).and_then(|n| n.as_str()).map(|s| s.to_string()))
        .unwrap_or_else(|| dep.name.clone())
}

fn expand_dep(cfg: &Config, driver: &Path, dep: &Dep) -> Result<Dep, String> {
    let mut out = dep.clone();
    out.deps = dep.deps.iter().map(|d| expand_dep(cfg, driver, d)).collect::<Result<_, _>>()?;
    if !dep_uses_macros(dep) {
        return Ok(out);
    }
    let base = dir(cfg).join("deps").join(&dep.name);
    // no feature arguments: cargo gives a package selected with `-p` the
    // features the workspace's resolution activates for it — those this
    // crate's dependency edge enables, which `Dep::features` records from the
    // same resolution — and refuses `--features` for a package outside the
    // workspace
    let snap = run_in(cfg, driver, &package_name(dep), &[], &dep.features.join(","), &base.join("snapshot.json"), true)
        .map_err(|e| format!("the Djinn dependency `{}`: {e}", dep.name))?;
    let s = synthesize_at(cfg, &dep.dir, dep.specs.clone(), base.clone(), snap).map_err(|e| format!("the Djinn dependency `{}`: {e}", dep.name))?;
    // the list for the build gate, which reads it instead of expanding
    // (`macros::gate`): every file, synthetic or the dependency's own, with its module
    let list: Vec<serde_json::Value> = s.specs.iter().map(|f| serde_json::json!({ "path": f.path, "module": f.module })).collect();
    let _ = fs::write(base.join("specs.json"), serde_json::to_string_pretty(&list).unwrap_or_default());
    out.specs = s.specs;
    Ok(out)
}

type DepCache = Mutex<HashMap<(PathBuf, String), Result<Vec<Dep>, String>>>;

/// The crate's Djinn dependencies with each one whose specification macros
/// produce read from its expansion: its `specs` are then synthetic files
/// (under `.djinnscratch/expand/deps/<dep>/`), so that everything that reads
/// a dependency's sources (`Config::dep_sources`, its materials for the
/// implementer) reads the specification it was verified with. The others,
/// and every dependency without the driver, as they are.
pub fn deps(cfg: &Config) -> Result<Vec<Dep>, String> {
    static C: OnceLock<DepCache> = OnceLock::new();
    let c = C.get_or_init(|| Mutex::new(HashMap::new()));
    let k = key(cfg);
    if let Some(r) = c.lock().unwrap().get(&k) {
        return r.clone();
    }
    let r = match driver(cfg) {
        Some(d) if !cfg.deps.is_empty() => cfg.deps.iter().map(|dep| expand_dep(cfg, &d, dep)).collect(),
        _ => Ok(cfg.deps.clone()),
    };
    c.lock().unwrap().insert(k, r.clone());
    r
}

/// `path:line:col` of a position of the snapshot.
pub fn at(cfg: &Config, snap: &Snapshot, p: Pos) -> String {
    at_in(cfg, &cfg.crate_dir, snap, p)
}

/// `at`, for the snapshot of the crate in `crate_dir`.
pub fn at_in(cfg: &Config, crate_dir: &Path, snap: &Snapshot, p: Pos) -> String {
    let f = snap.files.get(p.0).cloned().unwrap_or_else(|| "<generated>".into());
    format!("{}:{}:{}", cfg.rel(&crate_dir.join(f)), p.1, p.2)
}

/// Byte offset of a 1-based line and 0-based character column in `text`.
fn offset(text: &str, line: usize, col: usize) -> Option<usize> {
    let mut start = 0;
    for _ in 1..line {
        start += text[start..].find('\n')? + 1;
    }
    let rest = &text[start..];
    let end = rest.find('\n').unwrap_or(rest.len());
    let l = &rest[..end];
    match l.char_indices().nth(col) {
        Some((b, _)) => Some(start + b),
        None if l.chars().count() == col => Some(start + l.len()),
        None => None,
    }
}

/// Where the snapshot puts what the expansion adds (see the module doc).
pub fn synthesize(cfg: &Config, snap: Snapshot) -> Result<Synthetic, String> {
    synthesize_at(cfg, &cfg.crate_dir, cfg.spec_sources(), dir(cfg), snap)
}

/// `synthesize` for the crate in `crate_dir` with the specification files
/// `real`, writing under `base` (a Djinn dependency's expansion is the
/// crate's own business, but its synthetic files are written in this
/// crate's scratch directory: a dependency's directory may be read-only).
pub fn synthesize_at(cfg: &Config, crate_dir: &Path, real: Vec<SpecFile>, base: PathBuf, snap: Snapshot) -> Result<Synthetic, String> {
    let fail = |FillError(p, m): FillError| format!("{}: error: {m}", at_in(cfg, crate_dir, &snap, p));
    let filled = snap.fill().map_err(fail)?;
    let rel_of = |p: &Path| p.strip_prefix(crate_dir).map(|r| r.to_string_lossy().replace('\\', "/")).unwrap_or_default();
    let real_rel: Vec<String> = real.iter().map(|f| rel_of(&f.path)).collect();
    let module_of = |m: &str| if m.is_empty() { None } else { Some(m.to_string()) };
    // a declaration of a user's specification file whose calls are filled in
    // replaces its text there; any other declaration a macro generated is
    // appended at its location (file of the call, module)
    let mut replace: HashMap<usize, Vec<usize>> = HashMap::new();
    let mut append: Vec<((usize, Option<String>), Vec<usize>)> = Vec::new();
    let mut generated = 0;
    for (fi, f) in filled.iter().enumerate() {
        let t = &snap.traces[f.trace];
        let file = snap.files.get(t.call.0).cloned().unwrap_or_default();
        let spec = real_rel.iter().position(|r| *r == file);
        match (t.generated, spec) {
            (false, Some(s)) if module_of(&t.module) == real[s].module => {
                if f.calls {
                    replace.entry(s).or_default().push(fi);
                }
            }
            // a handwritten block in a file that is not a specification file
            // is not part of the specification, as without the expansion
            (false, _) if !f.calls => {}
            _ => {
                generated += t.generated as usize;
                let k = (t.call.0, module_of(&t.module));
                match append.iter_mut().find(|(x, _)| *x == k) {
                    Some((_, v)) => v.push(fi),
                    None => append.push((k, vec![fi])),
                }
            }
        }
    }
    // the generated items of every place that holds specification
    let place_of_real = |s: usize| -> Option<(usize, Option<String>)> { snap.files.iter().position(|f| *f == real_rel[s]).map(|i| (i, real[s].module.clone())) };
    let mut places: Vec<(usize, Option<String>)> = (0..real.len()).filter_map(place_of_real).collect();
    for (k, _) in &append {
        if !places.contains(k) {
            places.push(k.clone());
        }
    }
    // — not what `djinn!` itself emits beside a declaration: its stub, its
    // companions (`_pre`, `_checked`, `__DJINN_NO_PRE_`), the gate's trackers
    let names: std::collections::HashSet<&str> = snap.traces.iter().filter(|t| t.kind == "decl").map(|t| t.name.as_str()).collect();
    let own = |n: &str| n.starts_with('_') || names.contains(n) || n.strip_suffix("_pre").or_else(|| n.strip_suffix("_checked")).is_some_and(|d| names.contains(d));
    let mut items: HashMap<(usize, Option<String>), Vec<&Item>> = HashMap::new();
    for it in snap.items.iter().filter(|it| it.generated && !own(&it.name) && it.pos.0 != usize::MAX) {
        let k = (it.pos.0, module_of(&it.module));
        if places.contains(&k) {
            items.entry(k).or_default().push(it);
        }
    }
    let mut specs = Vec::new();
    let mut layouts = HashMap::new();
    let mut written_paths = Vec::new();
    let mut emit = |path: PathBuf, text: String, segs: Vec<Segment>| -> Result<(), String> {
        if let Some(p) = path.parent() {
            fs::create_dir_all(p).map_err(|e| format!("{}: {e}", p.display()))?;
        }
        fs::write(&path, text).map_err(|e| format!("{}: {e}", path.display()))?;
        layouts.insert(path.clone(), segs);
        written_paths.push(path);
        Ok(())
    };
    // `djinn! { … }` with one declaration per line, after the generated items
    let tail = |text: &mut String, segs: &mut Vec<Segment>, its: &[&Item], decls: &[usize]| {
        if !text.is_empty() && !text.ends_with('\n') {
            text.push('\n');
        }
        if !its.is_empty() || !decls.is_empty() {
            text.push_str("\n// ---- generated by macros (cargo djinn expand) ----\n");
        }
        for it in its {
            if !it.derives.is_empty() && (it.kind == "struct" || it.kind == "enum") {
                text.push_str(&format!("#[derive({})]\n", it.derives.join(", ")));
            }
            text.push_str(&it.text);
            text.push('\n');
        }
        if !decls.is_empty() {
            text.push_str("djinn! {\n");
            for &fi in decls {
                segs.push(Segment { line: text.lines().count() + 1, col: 0, filled: fi });
                text.push_str(&filled[fi].text());
                text.push('\n');
            }
            text.push_str("}\n");
        }
    };
    for (s, f) in real.iter().enumerate() {
        let place = place_of_real(s);
        let reps = replace.get(&s).cloned().unwrap_or_default();
        let apps: Vec<usize> = place.as_ref().and_then(|k| append.iter().find(|(x, _)| x == k)).map(|(_, v)| v.clone()).unwrap_or_default();
        let its: Vec<&Item> = place.as_ref().and_then(|k| items.get(k)).cloned().unwrap_or_default();
        if reps.is_empty() && apps.is_empty() && its.is_empty() {
            specs.push(f.clone());
            continue;
        }
        let mut text = fs::read_to_string(&f.path).map_err(|e| format!("{}: {e}", f.path.display()))?;
        let mut segs = Vec::new();
        // from the last declaration to the first, so that the earlier ones'
        // positions stand; each on its first line, the lines it spanned kept
        let mut order = reps.clone();
        order.sort_by_key(|&fi| std::cmp::Reverse(snap.traces[filled[fi].trace].positions.first().map(|p| (p.1, p.2)).unwrap_or((0, 0))));
        for fi in order {
            let t = &snap.traces[filled[fi].trace];
            let (Some(first), Some(last)) = (t.positions.first().copied(), t.positions.last().copied()) else { continue };
            let (Some(a), Some(b)) = (offset(&text, first.1, first.2 - 1), offset(&text, last.1, last.2 - 1)) else {
                return Err(format!("{}: the expansion's position of `{}` is not in the file (edited since?): run `cargo djinn expand` again", cfg.rel(&f.path), t.name));
            };
            let b = b + text[b..].chars().next().map(|c| c.len_utf8()).unwrap_or(0);
            let replacement = format!("{}{}", filled[fi].text(), "\n".repeat(last.1 - first.1));
            text.replace_range(a..b, &replacement);
            segs.push(Segment { line: first.1, col: first.2 - 1, filled: fi });
        }
        // two declarations replaced on one line: each one's column in the
        // final text, found from the left
        let mut lines: Vec<usize> = segs.iter().map(|g| g.line).collect();
        lines.sort();
        for l in lines.windows(2).filter(|w| w[0] == w[1]).map(|w| w[0]).collect::<std::collections::BTreeSet<_>>() {
            let Some(line) = text.lines().nth(l - 1) else { continue };
            let chars: Vec<char> = line.chars().collect();
            let mut on: Vec<&mut Segment> = segs.iter_mut().filter(|g| g.line == l).collect();
            on.sort_by_key(|g| g.col);
            let mut from = 0;
            for g in on {
                let want: Vec<char> = filled[g.filled].text().chars().collect();
                if let Some(c) = (from..chars.len()).find(|&c| chars[c..].starts_with(&want)) {
                    g.col = c;
                    from = c + want.len();
                }
            }
        }
        tail(&mut text, &mut segs, &its, &apps);
        let path = base.join(&real_rel[s]);
        emit(path.clone(), text, segs)?;
        specs.push(SpecFile { path, module: f.module.clone() });
    }
    // macro output elsewhere: a synthetic file per place
    for (k, decls) in &append {
        if (0..real.len()).any(|s| place_of_real(s).as_ref() == Some(k)) {
            continue;
        }
        let its: Vec<&Item> = items.get(k).cloned().unwrap_or_default();
        let mut text = String::from("// Generated by `cargo djinn expand`: what macros produce here.\n");
        let mut segs = Vec::new();
        tail(&mut text, &mut segs, &its, decls);
        let src = snap.files.get(k.0).cloned().unwrap_or_else(|| "generated.rs".into());
        let stem = src.strip_suffix(".rs").unwrap_or(&src).to_string();
        // the file's own name when the output is in the file's module, else
        // one per module (an inline `mod m { … }`)
        let own = djinn_syntax::project::module_of(crate_dir, &crate_dir.join(&src));
        let path = if own == k.1 {
            base.join(&src)
        } else {
            let m = k.1.clone().unwrap_or_else(|| "crate".into());
            let inner = own.as_deref().and_then(|o| m.strip_prefix(&format!("{o}::"))).unwrap_or(&m);
            base.join(format!("{stem}.{}.rs", inner.replace("::", ".")))
        };
        emit(path.clone(), text, segs)?;
        specs.push(SpecFile { path, module: k.1.clone() });
    }
    Ok(Synthetic { snap, specs, layouts, filled, generated })
}

/// Where a position in a synthetic file (1-based line, 0-based column) is
/// in the user's files: the snapshot's position of the token there (`None`
/// when it is not in a filled declaration: then the file's own text is
/// there, at the same line).
pub fn locate_pos(s: &Synthetic, path: &Path, line: usize, column: usize) -> Option<Pos> {
    let segs = s.layouts.get(path)?;
    let seg = segs.iter().filter(|g| g.line == line && g.col <= column).max_by_key(|g| g.col)?;
    let f = &s.filled[seg.filled];
    let mut start = seg.col;
    let mut idx = None;
    for (k, u) in f.units.iter().enumerate() {
        let len = u.chars().count();
        if column < start + len {
            idx = Some(k);
            break;
        }
        start += len + 1;
    }
    let t = &s.snap.traces[f.trace];
    let p = idx.and_then(|k| f.positions.get(k).copied()).unwrap_or(t.call);
    Some(if p.0 == usize::MAX { t.call } else { p })
}

/// An error position in a specification file as `path:line:col` (`col`
/// 0-based), mapped back to the user's file when the file is synthetic.
pub fn locate(cfg: &Config, path: &Path, line: usize, column: usize) -> Option<String> {
    let s = synthetic(cfg).ok().flatten()?;
    if !s.layouts.contains_key(path) {
        return None;
    }
    match locate_pos(&s, path, line, column) {
        Some(p) => Some(at(cfg, &s.snap, p)),
        // the file's own text, which a synthetic file keeps line for line
        None => {
            let rel = path.strip_prefix(dir(cfg)).ok()?;
            let orig = cfg.crate_dir.join(rel);
            orig.is_file().then(|| format!("{}:{line}:{}", cfg.rel(&orig), column + 1))
        }
    }
}

/// The user's file a specification file stands for: itself, or for a
/// synthetic file the source file of the same relative path.
pub fn source_of(cfg: &Config, path: &Path) -> PathBuf {
    match path.strip_prefix(dir(cfg)) {
        Ok(rel) if cfg.crate_dir.join(rel).is_file() => cfg.crate_dir.join(rel),
        _ => path.to_path_buf(),
    }
}

/// `Synthetic::written` of the crate's expansion, if it is used.
pub fn written(cfg: &Config, name: &str) -> Option<String> {
    synthetic(cfg).ok().flatten().and_then(|s| s.written(name))
}

/// `Synthetic::pieces` of the crate's expansion, if it is used.
pub fn pieces(cfg: &Config, name: &str) -> Vec<String> {
    synthetic(cfg).ok().flatten().map(|s| s.pieces(name)).unwrap_or_default()
}

/// `Synthetic::generated` of the crate's expansion, if it is used.
pub fn generated(cfg: &Config, name: &str) -> bool {
    synthetic(cfg).ok().flatten().is_some_and(|s| s.generated(name))
}

/// A declaration that macros produced or filled in, for the human reading
/// the specification (status, the guide, `expand --show`).
#[derive(Clone, Debug)]
pub struct Origin {
    pub name: String,
    /// Generated by a macro (not only filled in).
    pub generated: bool,
    /// The user's macro call that produced it (`generated`), or the
    /// declaration itself (macro calls filled in), as `path:line:col`.
    pub call: String,
    /// Where its expanded text is: `path:line` in a synthetic file.
    pub expanded: String,
    /// Its expanded text, one line.
    pub text: String,
}

/// The crate's declarations that macros produced or filled in (none without
/// the driver).
pub fn origins(cfg: &Config) -> Vec<Origin> {
    let Some(s) = synthetic(cfg).ok().flatten() else { return Vec::new() };
    let mut out = Vec::new();
    for (path, segs) in &s.layouts {
        for g in segs {
            let f = &s.filled[g.filled];
            let t = &s.snap.traces[f.trace];
            // a declaration written in the file: where it is, not its block's `djinn!`
            let p = if t.generated { t.call } else { t.positions.first().copied().filter(|p| p.0 != usize::MAX).unwrap_or(t.call) };
            out.push(Origin { name: t.name.clone(), generated: t.generated, call: at(cfg, &s.snap, p), expanded: format!("{}:{}", cfg.rel(path), g.line), text: f.text() });
        }
    }
    out.sort_by(|a, b| a.name.cmp(&b.name));
    out
}

/// `cargo djinn expand --show NAME`: a declaration as the verifier reads it
/// (macro calls filled in; a dependency's `dep::name` from its expansion),
/// and where it comes from.
pub fn show(cfg: &Config, name: &str) -> Result<bool, String> {
    let prog = crate::verify::parse_spec(cfg)?;
    let Some(d) = prog.decls.iter().find(|d| d.name == name) else {
        return Err(format!("no declaration `{name}` in the specification"));
    };
    match origins(cfg).into_iter().find(|o| o.name == name) {
        Some(o) => {
            if o.generated {
                println!("// `{name}`: generated by the macro call at {}; expanded text at {}", o.call, o.expanded);
            } else {
                println!("// `{name}`: written at {}, its macro calls filled in; expanded text at {}", o.call, o.expanded);
            }
            println!("{}", o.text);
        }
        None => {
            match &d.krate {
                Some(k) => println!("// `{name}`: of the Djinn dependency `{k}` (canonical text, from its expansion when macros produce it)"),
                None => println!("// `{name}`: as written (no macro involved; canonical text)"),
            }
            println!("{}", d.source);
        }
    }
    Ok(true)
}

/// `cargo djinn expand`: take the snapshot afresh and say what it holds.
pub fn command(cfg: &Config) -> Result<bool, String> {
    let Some(driver) = driver(cfg) else {
        return Err(format!("no `djinn-expand` driver: build rust-djinn/expand (on its pinned nightly, see docs/implementation-notes/MACROS.md) and name it with [package.metadata.djinn] expand, DJINN_EXPAND, or on PATH (`{}`)", cfg.expand));
    };
    let snap = run(cfg, &driver)?;
    let s = synthesize(cfg, snap)?;
    let decls = s.filled.len();
    let calls = s.filled.iter().filter(|f| f.calls).count();
    println!("expanded {}: {decls} declaration(s), {} generated by macros, {calls} with macro calls filled in; snapshot in {}", s.snap.crate_name, s.generated, cfg.rel(&snapshot_path(cfg)));
    if s.layouts.is_empty() {
        println!("  no macro produces specification here: every command reads the source files as they are");
    }
    for f in &s.specs {
        let what = if s.layouts.contains_key(&f.path) { "synthetic" } else { "as written" };
        println!("  {} (crate{}): {what}", cfg.rel(&f.path), f.module.as_ref().map(|m| format!("::{m}")).unwrap_or_default());
    }
    cache().lock().unwrap().insert(key(cfg), Ok(Some(Arc::new(s))));
    // the Djinn dependencies whose specification macros produce
    fn list(cfg: &Config, ds: &[Dep], depth: usize) {
        for d in ds {
            if d.specs.iter().any(|f| f.path.starts_with(dir(cfg))) {
                println!("  {}dependency `{}`: read from its expansion ({})", "  ".repeat(depth), d.name, d.specs.iter().map(|f| cfg.rel(&f.path)).collect::<Vec<_>>().join(", "));
            }
            list(cfg, &d.deps, depth + 1);
        }
    }
    list(cfg, &deps(cfg)?, 0);
    Ok(true)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn trace(kind: &str, name: &str, text: &str, call: Pos, hyg: Option<Vec<u32>>) -> Trace {
        let tokens: Vec<String> = text.split(' ').map(|s| s.to_string()).collect();
        let positions = (0..tokens.len()).map(|i| Pos(0, 1, i + 1)).collect();
        let hygiene = hyg.unwrap_or_else(|| vec![0; tokens.len()]);
        Trace { kind: kind.into(), name: name.into(), module: String::new(), call, generated: false, tokens, positions, hygiene }
    }

    fn snap(traces: Vec<Trace>) -> Snapshot {
        Snapshot { crate_name: "t".into(), files: vec!["src/lib.rs".into()], traces, items: vec![] }
    }

    #[test]
    fn fills_statements_and_expressions_in_order() {
        let c = Pos(0, 1, 1);
        let s = snap(vec![
            trace("decl", "f", "pub fn f ( x : i32 ) -> r : i32 { within ! ( r , 0 , x ) ; r == half ! ( x ) ; }", c, None),
            trace("stmts", "", "0 <= r ; r <= x ;", c, None),
            trace("expr", "", "x / 2", c, None),
        ]);
        let f = s.fill().unwrap();
        assert_eq!(f.len(), 1);
        assert_eq!(f[0].text(), "pub fn f ( x : i32 ) -> r : i32 { __djinn_splice { 0 <= r ; r <= x ; } r == ( x / 2 ) ; }");
        assert!(f[0].calls);
        assert_eq!(f[0].pieces, vec!["0 < = r ; r < = x ;", "x / 2"]);
        // the filled text parses, and the splice is spliced
        let src = format!("djinn! {{ {} }}", f[0].text());
        let p = djinn_syntax::parse_program(&src).unwrap();
        assert_eq!(p.decls[0].body.len(), 3);
    }

    #[test]
    fn nested_pieces_and_missing_expansion() {
        let c = Pos(0, 1, 1);
        let s = snap(vec![
            trace("decl", "f", "fn f ( x : i32 ) -> r : i32 { outer ! ( r ) ; }", c, None),
            trace("stmts", "", "inner ! ( r ) ;", c, None),
            trace("stmts", "", "r == x ;", c, None),
        ]);
        assert_eq!(s.fill().unwrap()[0].text(), "fn f ( x : i32 ) -> r : i32 { __djinn_splice { __djinn_splice { r == x ; } } }");
        let bad = snap(vec![trace("decl", "f", "fn f ( x : i32 ) -> r : i32 { outer ! ( r ) ; }", c, None)]);
        assert!(bad.fill().unwrap_err().1.contains("expands to no"));
        let stray = snap(vec![trace("stmts", "", "r == x ;", c, None)]);
        assert!(stray.fill().unwrap_err().1.contains("fills no macro call"));
    }

    #[test]
    fn implied_and_cfg_gated_statement_macros() {
        let c = Pos(0, 1, 1);
        let s = snap(vec![
            trace("decl", "f", "fn f ( x : i32 ) -> r : i32 { x > 0 => pos ! ( r ) ; # [ cfg ( feature = \"wide\" ) ] pos ! ( x ) ; r == x ; }", c, None),
            trace("stmts", "", "r > 0 ; r < 100 ;", c, None),
            trace("stmts", "", "x > 0 ; x < 100 ;", c, None),
        ]);
        let src = format!("djinn! {{ {} }}", s.fill().unwrap()[0].text());
        let off = djinn_syntax::parse_program(&src).unwrap();
        // `=>` implies the whole expansion; the gated one is gone without the feature
        assert_eq!(off.decls[0].body.len(), 2);
        assert!(matches!(&off.decls[0].body[0].kind, djinn_syntax::StmtKind::If { then, els: None, .. } if then.len() == 2));
        let on = djinn_syntax::parse_program_with_features(&src, &["wide".to_string()].into_iter().collect()).unwrap();
        assert_eq!(on.decls[0].body.len(), 4);
    }

    #[test]
    fn hygiene_renames_a_macro_binder_apart() {
        let c = Pos(0, 1, 1);
        // the user's `k` (mark 0) and the macro's `some k` (mark 7)
        let text = "fn f ( k : u32 ) -> r : u32 { __djinn_splice { some k : u32 { k == r ; } } r >= k ; }";
        let n = text.split(' ').count();
        let mut hyg = vec![0; n];
        let toks: Vec<&str> = text.split(' ').collect();
        let open = toks.iter().position(|t| *t == "some").unwrap();
        for (i, h) in hyg.iter_mut().enumerate() {
            if i > open && i < open + 8 && toks[i] == "k" {
                *h = 7;
            }
        }
        let mut f = Filled { trace: 0, units: toks.iter().map(|s| s.to_string()).collect(), positions: vec![c; n], hygiene: hyg, calls: true, renamed: false, written: String::new(), pieces: vec![] };
        hygiene_rename(&mut f).unwrap();
        assert_eq!(f.text(), "fn f ( k : u32 ) -> r : u32 { __djinn_splice { some k_1 : u32 { k_1 == r ; } } r >= k ; }");
        assert!(f.renamed);
        // a parameter a macro wrote, mentioned by the user's own `x`: an error
        let toks: Vec<&str> = "fn f ( x : u32 ) -> r : u32 { r == x ; }".split(' ').collect();
        let mut hyg = vec![3; toks.len()];
        hyg[toks.len() - 3] = 0;
        let mut g = Filled { trace: 0, units: toks.iter().map(|s| s.to_string()).collect(), positions: vec![c; toks.len()], hygiene: hyg, calls: false, renamed: false, written: String::new(), pieces: vec![] };
        assert!(hygiene_rename(&mut g).unwrap_err().1.contains("macro hygiene"));
    }

    #[test]
    fn hygiene_renames_typed_quantifier_binders() {
        // `for k: T, m: U {` and `exists m: T {` bind like `some` did; a comma inside `<…>` is a type's
        let c = Pos(0, 1, 1);
        let text = "fn f ( k : u32 , m : u8 ) -> r : u32 { __djinn_splice { for k : u32 , m : Map < u8 , u8 > { k == r ; } exists m : u8 { m == r ; } } r >= k ; }";
        let toks: Vec<&str> = text.split(' ').collect();
        let open = toks.iter().position(|t| *t == "__djinn_splice").unwrap();
        let close = toks.len() - 5;
        let hyg: Vec<u32> = (0..toks.len()).map(|i| if i > open && i < close && matches!(toks[i], "k" | "m") { 7 } else { 0 }).collect();
        let mut f = Filled { trace: 0, units: toks.iter().map(|s| s.to_string()).collect(), positions: vec![c; toks.len()], hygiene: hyg, calls: true, renamed: false, written: String::new(), pieces: vec![] };
        hygiene_rename(&mut f).unwrap();
        assert_eq!(f.text(), "fn f ( k : u32 , m : u8 ) -> r : u32 { __djinn_splice { for k_1 : u32 , m_1 : Map < u8 , u8 > { k_1 == r ; } exists m_1 : u8 { m_1 == r ; } } r >= k ; }");
    }

    #[test]
    fn hygiene_renames_inside_a_lemma() {
        let c = Pos(0, 1, 1);
        let text = "lemma l : for k : u32 { __djinn_splice { exists k : u32 { k == 1 ; } } k == k ; }";
        let toks: Vec<&str> = text.split(' ').collect();
        let open = toks.iter().position(|t| *t == "__djinn_splice").unwrap();
        let close = toks.len() - 5;
        let hyg: Vec<u32> = (0..toks.len()).map(|i| if i > open && i < close && toks[i] == "k" { 7 } else { 0 }).collect();
        let mut f = Filled { trace: 0, units: toks.iter().map(|s| s.to_string()).collect(), positions: vec![c; toks.len()], hygiene: hyg, calls: true, renamed: false, written: String::new(), pieces: vec![] };
        hygiene_rename(&mut f).unwrap();
        assert_eq!(f.text(), "lemma l : for k : u32 { __djinn_splice { exists k_1 : u32 { k_1 == 1 ; } } k == k ; }");
    }

    #[test]
    fn calls_are_found_by_the_macro_rule() {
        let u = |s: &str| s.split(' ').map(|x| x.to_string()).collect::<Vec<_>>();
        assert_eq!(call_end(&u("a :: b ! ( x ) ;"), 0), Some(7));
        assert_eq!(call_end(&u("m ! { }"), 0), Some(4));
        assert_eq!(call_end(&u("if ! ( c )"), 0), None);
        assert_eq!(call_end(&u("x ! = y"), 0), None);
    }

    /// A crate without the driver (`expand = "off"`): its specification is
    /// `src/spec.rs`, `extra` one more file.
    fn crate_without_driver(name: &str, spec: &str, extra: (&str, &str)) -> Config {
        let dir = env::temp_dir().join(format!("djinn-require-{name}-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(dir.join("src")).unwrap();
        fs::write(dir.join("Cargo.toml"), "[package]\nname = \"t\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[package.metadata.djinn]\nspec = \"src/spec.rs\"\nexpand = \"off\"\n").unwrap();
        fs::write(dir.join("src/lib.rs"), "pub mod spec;\npub mod capi;\n").unwrap();
        fs::write(dir.join("src/spec.rs"), spec).unwrap();
        fs::write(dir.join("src").join(extra.0), extra.1).unwrap();
        crate::config::load_config(&dir.join("Cargo.toml")).unwrap()
    }

    #[test]
    fn without_the_driver_only_specification_macros_fail() {
        let spec = "macro_rules! mk { ($n:ident) => { djinn! { pub fn $n(x: u32) -> r: u32 { r == x; } } }; }\ndjinn! { pub fn f(x: u32) -> r: u32 { r == x; } }";
        // an ordinary helper macro of the glue: nothing to expand
        let glue = crate_without_driver("glue", spec, ("capi.rs", "macro_rules! op2 { ($n:ident) => { pub extern \"C\" fn $n() {} }; }\nop2!(add);\ncrate::op2!(sub);"));
        assert_eq!(require(&glue), Ok(()));
        // a call in the glue of a macro that expands to a `djinn!` block:
        // part of the specification, which cannot be read without the driver
        let gen = crate_without_driver("gen", spec, ("capi.rs", "crate::mk!(g);"));
        let e = require(&gen).unwrap_err();
        assert!(e.contains("`crate::mk!` is called where it may produce specification"), "{e}");
        // and so is any call of the crate's own macros in the specification file
        let own = crate_without_driver("own", &format!("{spec}\nmacro_rules! op2 {{ () => {{}}; }}\nop2!();"), ("capi.rs", ""));
        assert!(require(&own).unwrap_err().contains("`op2!` is called"));
    }

    #[test]
    fn offsets_are_in_characters() {
        let t = "ab\nçd fn\n";
        assert_eq!(offset(t, 2, 3), Some(t.find("fn").unwrap()));
        assert_eq!(offset(t, 1, 2), Some(2));
    }
}
