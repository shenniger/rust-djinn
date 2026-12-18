//! The Rocq backend: Charon, Aeneas `-backend coq`, and the Rocq kernel.
//!
//! The pipeline is the Lean backend's, with Rocq in place of Lean (docs/ROCQ.md):
//! 1. `cargo build`, only safe Rust;
//! 2. Charon translates what the specification names; Aeneas (`-backend coq
//!    -use-fuel -loops-to-rec`) writes the model `Code_Types.v`, `Code_Funs.v`
//!    into the Rocq project, and djinn models the externals it may use
//!    (`Code_FunsExternal.v`; anything else is refused);
//! 3. the trusted files are regenerated: `Primitives.v` and `Vocab.v` (shipped
//!    with djinn), `Spec.v`, `Statements.v`, `Obligations.v`, `Audit.v`;
//! 4. the implementer's `Proofs.v` and `Proofs/` are checked for escape hatches
//!    (no ML plugins, no checker flags, no `Axiom`, …);
//! 5. everything is compiled from scratch with `rocq compile`: `Obligations.v`
//!    gives each obligation its statement as type and the implementer's proof as
//!    term, so the kernel checks that the proof proves exactly the statement;
//! 6. `Audit.v` prints each obligation's assumptions (`Admitted` shows up as
//!    one), and `rocqchk` checks the whole library again, from the `.vo` files,
//!    and lists every axiom it holds: only the allowed ones may be there.

use crate::config::{now, Config};
use crate::verify::{run, run_capture, DeclStatus, Log, Report};
use djinn_syntax::emit_rocq::{self, RocqCx};
use djinn_syntax::lower::Lowered;
use djinn_syntax::types::TypeNames;
use djinn_syntax::{Kind, Program};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

/// The Aeneas model's module prefix: Charon writes `Code.llbc`, and Aeneas
/// names the modules after it (`Code_Types`, `Code_Funs`).
pub const CODE: &str = "Code";

/// The trusted Rocq library djinn ships.
const PRIMITIVES_V: &str = include_str!("rocq/Primitives.v");
const VOCAB_V: &str = include_str!("rocq/Vocab.v");

/// External functions Aeneas may leave to `Code_FunsExternal.v`, and their
/// models (trusted, like `Primitives.v`).
const EXTERNAL_MODELS: &[(&str, &str)] = &[
    // the panic inside a panic's cleanup: a failure, like any panic
    ("core_panicking_panic_in_cleanup", "Definition core_panicking_panic_in_cleanup : result Never := Fail_ Failure."),
];

/// The model of an external function Aeneas names `n`: `EXTERNAL_MODELS`, or
/// an integer type's `wrapping_add`/`_sub`/`_mul` (`core_num_I32_wrapping_add`):
/// the exact result, wrapped into the type (`mk_wrapped`), never a failure.
fn external_model(n: &str) -> Option<String> {
    if let Some((_, d)) = EXTERNAL_MODELS.iter().find(|(m, _)| *m == n) {
        return Some(d.to_string());
    }
    let rest = n.strip_prefix("core_num_")?;
    let (ty, op) = rest.split_once("_wrapping_")?;
    let tys = ["I8", "I16", "I32", "I64", "I128", "Isize", "U8", "U16", "U32", "U64", "U128", "Usize"];
    if !tys.contains(&ty) {
        return None;
    }
    let sym = match op {
        "add" => "Z.add",
        "sub" => "Z.sub",
        "mul" => "Z.mul",
        _ => return None,
    };
    let low = ty.to_lowercase();
    Some(format!("Definition {n} (x y : {low}) : result {low} := Ok (mk_wrapped {ty} ({sym} (to_Z x) (to_Z y)))."))
}

// ------------------------------------------------------------ Aeneas's names

/// One item of an Aeneas `.v` file: its Rust path (from the comment Aeneas
/// writes before it), its Rocq name, whether it takes fuel, and for a type its
/// constructors (an inductive's, in order) or fields (a record's, in order,
/// with the record constructor first).
#[derive(Debug, Default, Clone)]
pub struct Item {
    pub path: String,
    pub name: String,
    pub fuel: bool,
    pub ctors: Vec<String>,
    pub fields: Vec<String>,
    pub mk: Option<String>,
}

/// The items of an Aeneas `.v` file, in order. A loop's own function
/// (`(** [f]: loop 0:`) is not an item of its own.
pub fn parse_items(text: &str) -> Vec<Item> {
    let mut items = Vec::new();
    let lines: Vec<&str> = text.lines().collect();
    let mut i = 0;
    while i < lines.len() {
        let l = lines[i];
        let Some(rest) = l.strip_prefix("(** [") else {
            i += 1;
            continue;
        };
        let Some(end) = rest.find(']') else {
            i += 1;
            continue;
        };
        let path = rest[..end].to_string();
        let is_loop = rest[end..].contains("loop");
        // the definition after the comment
        let mut j = i;
        while j < lines.len() && !lines[j].contains("*)") {
            j += 1;
        }
        j += 1;
        while j < lines.len() && lines[j].trim().is_empty() {
            j += 1;
        }
        if j >= lines.len() || is_loop {
            i = j;
            continue;
        }
        // the header, up to `:=` (it may span lines)
        let mut header = String::new();
        let mut k = j;
        while k < lines.len() {
            header.push_str(lines[k]);
            header.push(' ');
            if lines[k].contains(":=") {
                break;
            }
            k += 1;
        }
        let words: Vec<&str> = header.split_whitespace().collect();
        let kw = words.first().copied().unwrap_or_default();
        // `with`: the second or a later member of a mutual `Inductive`
        if !matches!(kw, "Definition" | "Fixpoint" | "Record" | "Inductive" | "with") {
            // a comment that heads no definition (the file's own header):
            // look on from the next line
            i += 1;
            continue;
        }
        let name = words.get(1).copied().unwrap_or_default().to_string();
        let mut item = Item { path, name, ..Default::default() };
        match kw {
            "Definition" | "Fixpoint" => {
                let sig = header.split(":=").next().unwrap_or_default();
                item.fuel = sig.contains(": nat)");
            }
            "Record" => {
                // `Record T := mkT { f1 : A; f2 : B; }.`, possibly over several lines
                let mut body = String::new();
                let mut m = j;
                while m < lines.len() {
                    body.push_str(lines[m]);
                    body.push(' ');
                    if lines[m].contains("}.") || lines[m].trim_end().ends_with('}') {
                        break;
                    }
                    m += 1;
                }
                if let Some(after) = body.split(":=").nth(1) {
                    item.mk = after.split('{').next().map(|s| s.trim().to_string()).filter(|s| !s.is_empty());
                    if let Some(fs) = after.split('{').nth(1).and_then(|x| x.split('}').next()) {
                        item.fields = fs.split(';').filter_map(|f| f.split(':').next()).map(|f| f.trim().to_string()).filter(|f| !f.is_empty()).collect();
                    }
                }
                k = m;
            }
            "Inductive" | "with" => {
                // `Inductive T :=` then `| C : A -> T` lines and a `.` line;
                // a short one on one line: `Inductive T := | C : T.` In a
                // mutual group the next member (`with U :=`, after its doc
                // comment) ends this one instead of the `.`
                let mut body = String::new();
                let mut m = j;
                while m < lines.len() {
                    let next_member = |at: usize| {
                        let mut q = at;
                        if lines[q].starts_with("(**") {
                            while q < lines.len() && !lines[q].contains("*)") {
                                q += 1;
                            }
                            q += 1;
                            while q < lines.len() && lines[q].trim().is_empty() {
                                q += 1;
                            }
                        }
                        q < lines.len() && lines[q].starts_with("with ")
                    };
                    if m > j && next_member(m) {
                        m -= 1;
                        break;
                    }
                    body.push_str(lines[m]);
                    body.push('\n');
                    let t = lines[m].trim();
                    if t == "." || (m == j && t.ends_with('.')) {
                        break;
                    }
                    m += 1;
                }
                let after = body.split_once(":=").map(|x| x.1).unwrap_or_default();
                for c in after.split('|').skip(1) {
                    if let Some(n) = c.split_whitespace().next() {
                        item.ctors.push(n.to_string());
                    }
                }
                k = m;
            }
            _ => {}
        }
        if !item.name.is_empty() {
            items.push(item);
        }
        i = k + 1;
    }
    items
}

/// `to` relative to the directory `from`, both absolute, with `.` and `..`
/// resolved lexically.
fn relative_to(from: &Path, to: &Path) -> PathBuf {
    fn norm(p: &Path) -> Vec<std::ffi::OsString> {
        let mut out: Vec<std::ffi::OsString> = Vec::new();
        for c in p.components() {
            match c {
                std::path::Component::ParentDir => {
                    out.pop();
                }
                std::path::Component::CurDir => {}
                c => out.push(c.as_os_str().to_owned()),
            }
        }
        out
    }
    let (f, t) = (norm(from), norm(to));
    let common = f.iter().zip(&t).take_while(|(a, b)| a == b).count();
    let mut r = PathBuf::new();
    for _ in common..f.len() {
        r.push("..");
    }
    for c in &t[common..] {
        r.push(c);
    }
    if r.as_os_str().is_empty() { PathBuf::from(".") } else { r }
}

/// The model's files in the Rocq project.
fn code_file(cfg: &Config, what: &str) -> PathBuf {
    cfg.rocq_proofs().join(format!("{CODE}_{what}.v"))
}

/// The Rust path of a specification item: `crate::spec::Point`, as Aeneas
/// prints it (`clampdemo::spec::Point`).
fn rust_path(cfg: &Config, prog: &Program, n: &str) -> String {
    let specs = cfg.specs();
    cfg.rust_module(&cfg.crate_name.replace('-', "_"), crate::verify::module_of(&specs, prog, n).as_deref()) + "::" + n
}

fn items_of(cfg: &Config, what: &str) -> Vec<Item> {
    fs::read_to_string(code_file(cfg, what)).map(|t| parse_items(&t)).unwrap_or_default()
}

/// Aeneas's names for the specification's types (and their constructors and
/// fields), `Result`, and the ambient functions: read from the model once it
/// exists, predicted by Aeneas's rules before.
pub fn type_names(cfg: &Config, prog: &Program) -> TypeNames {
    let mut m = TypeNames::new();
    let specs = cfg.specs();
    let items: Vec<Item> = items_of(cfg, "Types").into_iter().chain(items_of(cfg, "Funs")).collect();
    let by_path: HashMap<&str, &Item> = items.iter().map(|i| (i.path.as_str(), i)).collect();
    for n in prog.types.enums.keys().chain(prog.types.structs.keys()) {
        // Aeneas's rule: the module path and the name, `_`-joined
        let module = crate::verify::module_of(&specs, prog, n);
        // a ghost type is the backend's own: named plainly (`Val_t`)
        let stem = match &module {
            Some(md) if !prog.types.ghost.contains(n) => format!("{}_{n}", md.replace("::", "_")),
            _ => n.clone(),
        };
        let item = by_path.get(rust_path(cfg, prog, n).as_str());
        let ty = item.map(|i| i.name.clone()).unwrap_or_else(|| format!("{stem}_t"));
        m.insert(n.clone(), ty.clone());
        if let Some(e) = prog.types.enums.get(n) {
            let mut cap = stem.chars();
            let cap = cap.next().map(|h| h.to_uppercase().collect::<String>() + cap.as_str()).unwrap_or_default();
            for (k, v) in e.variants.iter().enumerate() {
                let c = item.and_then(|i| i.ctors.get(k).cloned()).unwrap_or_else(|| format!("{cap}_{}", v.name));
                m.insert(format!("ctor:{n}::{}", v.name), c);
            }
        }
        if let Some(s) = prog.types.structs.get(n) {
            let mut low = stem.chars();
            let low = low.next().map(|h| h.to_lowercase().collect::<String>() + low.as_str()).unwrap_or_default();
            for (k, (f, _)) in s.fields.iter().enumerate() {
                let fname = item.and_then(|i| i.fields.get(k).cloned()).unwrap_or_else(|| format!("{low}_{f}"));
                m.insert(format!("field:{n}::{f}"), fname);
            }
            m.insert(format!("mk:{n}"), item.and_then(|i| i.mk.clone()).unwrap_or_else(|| format!("mk{ty}")));
        }
    }
    for t in mirrored_types(cfg) {
        m.insert(format!("mirror:{t}"), crate::mirror_rocq::Mirror::conv_name(&t));
    }
    if let Some(r) = by_path.get("core::result::Result") {
        m.insert("Result".into(), r.name.clone());
        if r.ctors.len() == 2 {
            m.insert("ctor:Result::Ok".into(), r.ctors[0].clone());
            m.insert("ctor:Result::Err".into(), r.ctors[1].clone());
        }
    }
    for n in prog.types.ambient.keys() {
        let module = crate::verify::module_of(&specs, prog, n);
        let predicted = match &module {
            Some(md) => format!("{}_{n}", md.replace("::", "_")),
            None => n.clone(),
        };
        let item = by_path.get(rust_path(cfg, prog, n).as_str());
        m.insert(format!("fn:{n}"), item.map(|i| i.name.clone()).unwrap_or(predicted));
        if item.is_some_and(|i| i.fuel) {
            m.insert(format!("fuel:{n}"), "1".into());
        }
    }
    m
}

/// The implemented `fn`s' models (`crate::spec::f`, the stub delegating to the
/// solution), and those that take fuel. Empty before Aeneas has run.
pub fn impl_names(cfg: &Config) -> (HashMap<String, String>, HashSet<String>) {
    let mut names = HashMap::new();
    let mut fuel = HashSet::new();
    let items = items_of(cfg, "Funs");
    if items.is_empty() {
        return (names, fuel);
    }
    let implemented = crate::verify::solution_fns(cfg);
    if let Ok(prog) = crate::verify::parse_spec(cfg) {
        for d in prog.decls.iter().filter(|d| d.kind == Kind::Func && implemented.contains(&d.name)) {
            let path = rust_path(cfg, &prog, &d.name);
            if let Some(i) = items.iter().find(|i| i.path == path) {
                names.insert(d.name.clone(), i.name.clone());
                if i.fuel {
                    fuel.insert(d.name.clone());
                }
            }
        }
    }
    (names, fuel)
}

/// Parse and lower the specification for Rocq.
pub fn lower(cfg: &Config, prog: &Program) -> Result<(TypeNames, Vec<Lowered>), String> {
    let tn = type_names(cfg, prog);
    let lowered = djinn_syntax::lower_rocq::lower_program(prog, &tn).map_err(|e| crate::verify::fail_at(cfg, e))?;
    Ok((tn, lowered))
}

fn rocq_cx<'a>(cfg: &'a Config, prog: &'a Program, tn: &'a TypeNames, names: &'a HashMap<String, String>, fuel: &'a HashSet<String>, requires: &'a [String]) -> RocqCx<'a> {
    RocqCx { ns: &cfg.ns, code: CODE, impl_names: names, fuel, type_names: tn, has_types: code_file(cfg, "Types").exists(), has_funs: code_file(cfg, "Funs").exists(), types: &prog.types, requires }
}

/// The trusted definitions of `#[rocq(..)]` rels: `Defs/*.v` in the proof
/// project (written by the specification's author; `<ns>.Defs.<File>`).
pub fn defs_files(cfg: &Config) -> Vec<PathBuf> {
    let mut v: Vec<PathBuf> = fs::read_dir(cfg.rocq_proofs().join("Defs")).into_iter().flatten().flatten().map(|e| e.path()).filter(|p| p.extension().is_some_and(|x| x == "v")).collect();
    v.sort();
    v
}

/// What every generated file requires beyond djinn's own modules: the
/// mirror's libraries and conversions, and the `Defs`.
fn requires(cfg: &Config) -> Vec<String> {
    let mut v = Vec::new();
    if let Ok(Some(m)) = crate::mirror_rocq::config(cfg) {
        for r in &m.require {
            v.push(format!("Require {r}."));
        }
        v.push(format!("Require Import {}.Mirror.", cfg.ns));
    }
    for f in defs_files(cfg) {
        if let Some(stem) = f.file_stem().and_then(|s| s.to_str()) {
            v.push(format!("Require {}.Defs.{stem}.", cfg.ns));
        }
    }
    v
}

/// The Rust types the mirror generated (`pub enum`/`pub struct` of its file).
fn mirrored_types(cfg: &Config) -> Vec<String> {
    let Ok(Some(m)) = crate::mirror_rocq::config(cfg) else { return Vec::new() };
    let text = fs::read_to_string(cfg.crate_dir.join(&m.rust)).unwrap_or_default();
    text.lines().filter_map(|l| l.strip_prefix("pub enum ").or_else(|| l.strip_prefix("pub struct "))).filter_map(|r| r.split(|c: char| !(c.is_alphanumeric() || c == '_')).next()).map(|s| s.to_string()).collect()
}

/// Every allowed axiom: djinn's own, the crate's `rocq_axioms`, and what the
/// specification itself declares (`#[open]` rels and `#[assume]`
/// properties, which a reader of the specification sees and trusts).
fn allowed_axioms(cfg: &Config) -> Vec<String> {
    let mut v: Vec<String> = emit_rocq::ALLOWED_AXIOMS.iter().map(|s| s.to_string()).chain(cfg.rocq_axioms.iter().cloned()).collect();
    if let Ok(prog) = crate::verify::parse_spec(cfg) {
        for d in &prog.decls {
            if d.abstract_rel {
                v.push(format!("{}.Spec.{}_spec", cfg.ns, d.name));
            }
            if d.assumption {
                v.push(format!("{}.Spec.{}_holds", cfg.ns, d.name));
            }
        }
    }
    v
}

/// The `#[assume]` properties among the allowed axioms: not allowed to a
/// `consistent` obligation, which says that the assumptions hold of some
/// instance of the open rels. Assuming them would prove it of any.
fn assumed_axioms(cfg: &Config) -> Vec<String> {
    let Ok(prog) = crate::verify::parse_spec(cfg) else { return Vec::new() };
    prog.decls.iter().filter(|d| d.assumption).map(|d| format!("{}.Spec.{}_holds", cfg.ns, d.name)).collect()
}

/// An obligation's status from the assumptions `Print Assumptions` printed
/// for it: `admitted` (with the `Admitted` ones), `axioms ..` (those not
/// allowed to it) or `proved`.
fn verdict<'a>(ns: &str, name: &str, assumptions: &'a [String], allowed: &[String], assumed: &[String]) -> (String, Vec<&'a String>) {
    let admitted: Vec<&String> = assumptions.iter().filter(|a| a.starts_with("Proofs.") || a.starts_with(&format!("{ns}.Proofs")) || a.contains(".Proofs.")).collect();
    let other: Vec<&String> = assumptions.iter().filter(|a| !admitted.contains(a) && (!is_allowed(allowed, a) || (name.ends_with(".consistent") && is_allowed(assumed, a)))).collect();
    let st = if !admitted.is_empty() {
        "admitted".to_string()
    } else if !other.is_empty() {
        format!("axioms {}", other.iter().map(|s| s.as_str()).collect::<Vec<_>>().join(" "))
    } else {
        "proved".to_string()
    };
    (st, admitted)
}

/// Is the assumption `a` (as `Print Assumptions` prints it) one of `allowed`?
fn is_allowed(allowed: &[String], a: &str) -> bool {
    allowed.iter().any(|x| x == a || x.ends_with(&format!(".{a}")))
}

pub fn decl_statuses(cfg: &Config, lowered: &[Lowered]) -> Vec<DeclStatus> {
    let fns = crate::verify::solution_fns(cfg);
    let Ok(prog) = crate::verify::parse_spec(cfg) else { return Vec::new() };
    let tn = type_names(cfg, &prog);
    let (names, fuel) = impl_names(cfg);
    let reqs = requires(cfg);
    let cx = rocq_cx(cfg, &prog, &tn, &names, &fuel, &reqs);
    let entries: HashMap<String, djinn_syntax::project::Entry> = crate::verify::spec_entries(cfg).into_iter().map(|e| (e.name.clone(), e)).collect();
    let mut v: Vec<DeclStatus> = lowered
        .iter()
        .map(|d| DeclStatus {
            name: d.name.clone(),
            kind: d.kind.word().into(),
            implemented: d.kind == Kind::Rel || fns.contains(&d.name),
            obligations: emit_rocq::obligations(&cx, d).into_iter().map(|o| o.name).collect(),
            tokens: entries.get(&d.name).map(|e| e.tokens.clone()).unwrap_or_default(),
            written: crate::expand::written(cfg, &d.name),
            pieces: crate::expand::pieces(cfg, &d.name),
            generated: crate::expand::generated(cfg, &d.name),
            uses: entries.get(&d.name).map(|e| e.uses.clone()).unwrap_or_default(),
            ok: false,
            weak: d.weakly_specified,
        })
        .collect();
    let mut ambient: Vec<&djinn_syntax::project::Entry> = entries.values().filter(|e| e.kind == "ambient" && lowered.iter().any(|d| d.ambient_calls.contains(&e.name))).collect();
    ambient.sort_by(|a, b| a.name.cmp(&b.name));
    for e in ambient {
        v.push(DeclStatus { name: e.name.clone(), kind: "ambient".into(), implemented: true, obligations: vec![], tokens: e.tokens.clone(), written: None, pieces: vec![], generated: false, uses: e.uses.clone(), ok: true, weak: false });
    }
    v
}

// ------------------------------------------------------------ translate

/// The ids (`f_impl_correct`) of the theorems and lemmas a Rocq text declares.
fn declared_ids(text: &str) -> HashSet<String> {
    let mut out = HashSet::new();
    for l in text.lines() {
        let t = l.trim_start();
        for kw in ["Theorem ", "Lemma ", "Definition ", "Corollary ", "Proposition ", "Fact ", "Remark ", "Example "] {
            if let Some(r) = t.strip_prefix(kw) {
                if let Some(n) = r.split(|c: char| c.is_whitespace() || c == ':' || c == '(').next() {
                    out.insert(n.to_string());
                }
            }
        }
    }
    out
}

/// Regenerate the trusted files (and write the implementer's `Proofs.v`, or
/// append the stubs of new obligations to it). Errs, with what to do, when
/// `Proofs.v` proves an obligation that no longer exists.
fn write_trusted(cfg: &Config, prog: &Program, lowered: &[Lowered], tn: &TypeNames, mirror: Option<&crate::mirror_rocq::Mirror>, log: &mut Log) -> Result<(), String> {
    let dir = cfg.rocq_proofs();
    fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    match mirror {
        Some(m) => {
            crate::mirror_rocq::write_rocq(cfg, m, CODE, tn)?;
        }
        None => {
            let _ = fs::remove_file(dir.join("Mirror.v"));
        }
    }
    let (names, fuel) = impl_names(cfg);
    let reqs = requires(cfg);
    let cx = rocq_cx(cfg, prog, tn, &names, &fuel, &reqs);
    let w = |f: &str, text: String| fs::write(dir.join(f), text).map_err(|e| format!("{f}: {e}"));
    w("Primitives.v", PRIMITIVES_V.to_string())?;
    w("Vocab.v", VOCAB_V.to_string())?;
    w("Spec.v", emit_rocq::spec_v(&cx, lowered))?;
    w("Statements.v", emit_rocq::statements_v(&cx, lowered))?;
    w("Obligations.v", emit_rocq::obligations_v(&cx, lowered))?;
    w("Audit.v", emit_rocq::audit_v(&cx, lowered))?;
    // relative paths: the file is committed, and must not name a home directory
    let libs = cfg.rocq_lib_flags()?.chunks(3).map(|c| format!("{} {} {}", c[0], relative_to(&cfg.rocq_proofs(), Path::new(&c[1])).display(), c[2])).map(|l| l + "\n").collect::<String>();
    w("_RocqProject", format!("# generated by `cargo djinn`: for editors (`rocq` LSPs read it)\n-R . {}\n{libs}", cfg.ns))?;
    let proofs = cfg.proof_main();
    let obligations: Vec<emit_rocq::Obligation> = lowered.iter().flat_map(|d| emit_rocq::obligations(&cx, d)).filter(|o| o.generated_proof.is_none()).collect();
    match fs::read_to_string(&proofs) {
        Err(_) => {
            fs::write(&proofs, emit_rocq::proofs_skeleton(&cx, lowered)).map_err(|e| e.to_string())?;
            log.line(&format!("wrote the proof skeleton {}", cfg.rel(&proofs)));
        }
        Ok(text) => {
            let have = declared_ids(&text);
            let missing: Vec<&emit_rocq::Obligation> = obligations.iter().filter(|o| !have.contains(&emit_rocq::ob_ident(&o.name))).collect();
            if !missing.is_empty() {
                let mut t = text.clone();
                if !t.ends_with('\n') {
                    t.push('\n');
                }
                t.push_str("\n(** Obligations added by `cargo djinn translate`. *)\n\n");
                for o in &missing {
                    t.push_str(&emit_rocq::stub_text(&cx, o));
                }
                fs::write(&proofs, t).map_err(|e| e.to_string())?;
                log.line(&format!("{}: added {} stub(s): {}", cfg.rel(&proofs), missing.len(), missing.iter().map(|o| o.name.as_str()).collect::<Vec<_>>().join(", ")));
            }
            // a theorem whose statement is gone would not compile: say so
            let current: HashSet<String> = lowered.iter().flat_map(|d| emit_rocq::obligations(&cx, d)).map(|o| emit_rocq::ob_ident(&o.name)).collect();
            let stale: Vec<String> = text
                .lines()
                .filter_map(|l| l.split_once(&format!("{}.Statements.", cfg.ns)).map(|(_, r)| r.split(|c: char| !(c.is_alphanumeric() || c == '_' || c == '\'')).next().unwrap_or_default().to_string()))
                .filter(|id| !id.is_empty() && !current.contains(id))
                .collect();
            if !stale.is_empty() {
                return Err(format!("{} refers to obligation(s) that no longer exist: {}. The specification changed: delete (or rework) those theorems.", cfg.rel(&proofs), stale.join(", ")));
            }
        }
    }
    Ok(())
}

/// `cargo djinn translate` for Rocq: lower the specification and regenerate the
/// trusted files (the model itself comes with the next verify).
pub fn translate_opts(cfg: &Config, log: &mut Log, _archive_rust: bool) -> Result<Vec<Lowered>, String> {
    let mirror = crate::mirror_rocq::prepare(cfg, log)?;
    let prog = crate::verify::parse_spec(cfg)?;
    let (tn, lowered) = lower(cfg, &prog)?;
    fs::create_dir_all(cfg.solution_dir()).map_err(|e| e.to_string())?;
    if !cfg.solution_dir().join("mod.rs").exists() {
        fs::write(cfg.solution_dir().join("mod.rs"), "//! LLM-owned.\n").map_err(|e| e.to_string())?;
    }
    crate::verify::gate_build_script(cfg, log)?;
    write_trusted(cfg, &prog, &lowered, &tn, mirror.as_ref(), log)?;
    let _ = fs::create_dir_all(cfg.state_dir());
    fs::write(cfg.guide_path(), crate::guide_rocq::guide(cfg, &lowered)).map_err(|e| format!("{}: {e}", cfg.guide_path().display()))?;
    Ok(lowered)
}

// ------------------------------------------------------------ the model

/// What in Charon's output Aeneas's Rocq backend cannot print faithfully.
/// Aeneas prints string literals with OCaml's escapes, which Rocq reads
/// differently (`\"` ends a Rocq string), and the Rocq library has no string
/// type anyway: so string and char literals are refused outright, as are byte
/// strings and floats. Names and source paths go into `(* … *)` comments, so
/// `(*` and `*)` in them are refused. Rustdoc (`DocComment`) is never printed,
/// nor are Charon's options and the files' source text.
pub(crate) fn unprintable_literals(v: &serde_json::Value) -> Vec<String> {
    fn comment_breaker(s: &str) -> bool {
        s.contains("(*") || s.contains("*)")
    }
    fn walk(v: &serde_json::Value, out: &mut Vec<String>) {
        use serde_json::Value as J;
        match v {
            J::Object(m) => {
                for (k, x) in m {
                    match (k.as_str(), x) {
                        // never printed by Aeneas: options, file contents,
                        // doc comments, an item's source text
                        ("options" | "contents" | "DocComment" | "source_text", _) => {}
                        ("Str" | "Char", J::String(_)) => out.push("a string or char literal in the solution cannot be translated: the Rocq backend has no string type".into()),
                        ("ByteStr", J::Array(_)) => out.push("a byte string literal (`b\"…\"`) in the solution cannot be translated: Aeneas has no Rocq form for it. Use an array of `u8`".into()),
                        ("Float", J::Object(_)) => out.push("a float literal in the solution cannot be translated: Aeneas has no Rocq form for it".into()),
                        _ => walk(x, out),
                    }
                }
            }
            J::Array(a) => a.iter().for_each(|x| walk(x, out)),
            J::String(s) if comment_breaker(s) => out.push(format!("{s:?} (a name or source path in the translated program) holds `(*` or `*)`, which Aeneas would print into a Rocq comment: rename it")),
            _ => {}
        }
    }
    let mut out = Vec::new();
    walk(v, &mut out);
    out
}

/// Charon, then Aeneas into the Rocq project, then the externals.
fn aeneas_pipeline(cfg: &Config, prog: &Program, log: &mut Log) -> Result<(), (String, String)> {
    let stage = |s: &str, e: String| (s.to_string(), e);
    let _ = fs::create_dir_all(cfg.state_dir());
    let llbc = cfg.state_dir().join(format!("{CODE}.llbc"));
    let _ = fs::remove_file(&llbc);
    run(&mut crate::verify::charon_command(cfg, prog, &llbc), "charon", log).map_err(|e| stage("charon", e))?;
    let llbc_text = fs::read_to_string(&llbc).map_err(|e| stage("charon", format!("{}: {e}", llbc.display())))?;
    let llbc_json: serde_json::Value = serde_json::from_str(&llbc_text).map_err(|e| stage("charon", format!("{}: {e}", llbc.display())))?;
    if let Some(bad) = unprintable_literals(&llbc_json).into_iter().next() {
        return Err(stage("literals", format!("FAIL: {bad}")));
    }
    // Aeneas into a fresh scratch directory; the model's files are copied over
    let out = cfg.state_dir().join("aeneas-rocq");
    let _ = fs::remove_dir_all(&out);
    fs::create_dir_all(&out).map_err(|e| stage("aeneas", e.to_string()))?;
    run(crate::verify::guarded_tool(&cfg.aeneas).args(["-backend", "coq", "-use-fuel", "-loops-to-rec", "-split-files"]).arg(&llbc).arg("-dest").arg(&out), "aeneas", log).map_err(|e| stage("aeneas", e))?;
    let dir = cfg.rocq_proofs();
    fs::create_dir_all(&dir).map_err(|e| stage("aeneas", e.to_string()))?;
    for what in ["Types", "Funs", "FunsExternal"] {
        let _ = fs::remove_file(code_file(cfg, what));
    }
    for what in ["Types", "Funs"] {
        let src = out.join(format!("{CODE}_{what}.v"));
        if src.exists() {
            let text = fs::read_to_string(&src).map_err(|e| stage("aeneas", e.to_string()))?;
            // no escape hatch in the model: an opaque local function would be an axiom
            if let Some(l) = text.lines().find(|l| l.trim_start().starts_with("Axiom ") || l.trim_start().starts_with("Parameter ") || l.contains("Admitted")) {
                return Err(stage("escape hatch", format!("FAIL: the Aeneas model holds an assumption (an opaque function?): `{}`", l.trim())));
            }
            fs::write(code_file(cfg, what), text).map_err(|e| stage("aeneas", e.to_string()))?;
        }
    }
    if out.join(format!("{CODE}_TypesExternal_Template.v")).exists() {
        return Err(stage("externals", "FAIL: the solution uses a standard-library type Aeneas leaves external; the Rocq backend models none yet (docs/ROCQ.md)".into()));
    }
    let tpl = out.join(format!("{CODE}_FunsExternal_Template.v"));
    if tpl.exists() {
        let text = fs::read_to_string(&tpl).map_err(|e| stage("externals", e.to_string()))?;
        let mut defs = Vec::new();
        let mut unknown = Vec::new();
        for l in text.lines() {
            if let Some(r) = l.trim_start().strip_prefix("Axiom ") {
                let n = r.split(|c: char| c.is_whitespace() || c == ':').next().unwrap_or_default();
                match external_model(n) {
                    Some(d) => defs.push(d),
                    None => unknown.push(n.to_string()),
                }
            }
        }
        if !unknown.is_empty() {
            return Err(stage("externals", format!("FAIL: the solution calls standard-library functions the Rocq backend has no model of yet: {}. Write them in the solution itself (in safe Rust), or use the Lean backend, whose model library is larger.", unknown.join(", "))));
        }
        let ext = format!(
            "(** {CODE}_FunsExternal.v — generated by `cargo djinn`: the models of the standard-library\n    functions the solution uses. TRUSTED, like `Primitives.v`. *)\nFrom Stdlib Require Import ZArith.\nRequire Import Primitives.\nImport Primitives.\nRequire Import {CODE}_Types.\nInclude {CODE}_Types.\nModule {CODE}_FunsExternal.\n{}\nEnd {CODE}_FunsExternal.\n",
            defs.join("\n")
        );
        fs::write(code_file(cfg, "FunsExternal"), ext).map_err(|e| stage("externals", e.to_string()))?;
    }
    Ok(())
}

// ------------------------------------------------------------ the implementer's files

/// The implementer's Rocq files: `Proofs.v` and every `.v` under `Proofs/`.
fn implementer_files(cfg: &Config) -> Vec<PathBuf> {
    let mut v = vec![cfg.proof_main()];
    fn walk(d: &Path, out: &mut Vec<PathBuf>) {
        let mut es: Vec<PathBuf> = fs::read_dir(d).into_iter().flatten().flatten().map(|e| e.path()).collect();
        es.sort();
        for p in es {
            if p.is_dir() {
                walk(&p, out);
            } else if p.extension().is_some_and(|x| x == "v") {
                out.push(p);
            }
        }
    }
    walk(&cfg.proof_helpers(), &mut v);
    v
}

/// Vernacular that would change what the kernel checks, load code, or add
/// assumptions: refused in the implementer's files. (Assumptions would show in
/// the audit anyway; refusing them early gives the clearer message.)
const BANNED: &[&str] = &[
    "Declare ML Module",
    "Load",
    "Add LoadPath",
    "Add Rec LoadPath",
    "Add ML Path",
    "Unset Guard Checking",
    "Unset Positivity Checking",
    "Unset Universe Checking",
    "Set Typing Flags",
    "Unset Typing Flags",
    "bypass_check",
    "Typing Flags",
    "Axiom",
    "Axioms",
    "Parameter",
    "Parameters",
    "Conjecture",
    "Extract",
    "Extraction",
    "Redirect",
    "Drop",
    "Back",
    "BackTo",
    "Reset",
    "Register",
    "Primitive",
    "Rewrite Rule",
    "Symbol",
];

/// The text of `src` without its comments and string literals (Rocq's
/// comments nest).
fn strip_comments(src: &str) -> String {
    let b = src.as_bytes();
    let mut out = String::with_capacity(src.len());
    let mut i = 0;
    let mut depth = 0usize;
    while i < b.len() {
        if b[i] == b'"' && depth == 0 {
            // a string literal: `""` escapes a quote
            i += 1;
            while i < b.len() {
                if b[i] == b'"' {
                    if i + 1 < b.len() && b[i + 1] == b'"' {
                        i += 2;
                        continue;
                    }
                    break;
                }
                i += 1;
            }
            i += 1;
            out.push_str("\"\"");
            continue;
        }
        if i + 1 < b.len() && b[i] == b'(' && b[i + 1] == b'*' {
            depth += 1;
            i += 2;
            continue;
        }
        if depth > 0 && i + 1 < b.len() && b[i] == b'*' && b[i + 1] == b')' {
            depth -= 1;
            i += 2;
            out.push(' ');
            continue;
        }
        if depth == 0 {
            // the bytes of a UTF-8 character together
            let c = src[i..].chars().next().unwrap_or(' ');
            out.push(c);
            i += c.len_utf8();
        } else {
            i += 1;
        }
    }
    out
}

/// The phrase of `BANNED` that `text` (comments stripped) uses as words, if any.
fn banned_in(text: &str) -> Option<&'static str> {
    let words: Vec<&str> = text.split(|c: char| !(c.is_alphanumeric() || c == '_' || c == '\'' || c == '#' || c == '[')).filter(|w| !w.is_empty()).collect();
    for b in BANNED {
        let bw: Vec<&str> = b.split(' ').collect();
        if words.windows(bw.len()).any(|w| w.iter().zip(&bw).all(|(a, b)| a == b || a.trim_start_matches("#[") == *b)) {
            return Some(b);
        }
    }
    None
}

/// The implementer's files may not use `BANNED` vernacular, nor shadow a
/// trusted module by its name.
pub fn audit_sources(cfg: &Config) -> Result<(), String> {
    let trusted: Vec<String> = emit_rocq::TRUSTED_MODULES.iter().map(|s| s.to_string()).chain(["Types", "Funs", "FunsExternal"].iter().map(|w| format!("{CODE}_{w}"))).collect();
    // the trusted definitions are held to the same rules: no assumptions, no
    // checker flags (an assumption would show in the audit, but say it here)
    for f in defs_files(cfg) {
        let Ok(text) = fs::read_to_string(&f) else { continue };
        if let Some(b) = banned_in(&strip_comments(&text)).or_else(|| strip_comments(&text).contains("Admitted").then_some("Admitted")) {
            return Err(format!("FAIL: {} uses `{b}`, which the trusted definitions may not", cfg.rel(&f)));
        }
    }
    for f in implementer_files(cfg) {
        let Ok(text) = fs::read_to_string(&f) else { continue };
        if let Some(b) = banned_in(&strip_comments(&text)) {
            return Err(format!("FAIL: {} uses `{b}`, which the Rocq backend does not allow in proofs (it could change what is checked, or assume what is to be proved)", cfg.rel(&f)));
        }
        if f != cfg.proof_main() {
            let stem = f.file_stem().map(|s| s.to_string_lossy().into_owned()).unwrap_or_default();
            if trusted.contains(&stem) {
                return Err(format!("FAIL: {} has the name of a trusted module (`{stem}`); rename it", cfg.rel(&f)));
            }
        }
    }
    Ok(())
}

// ------------------------------------------------------------ compiling

/// `rocq <sub> -R . <ns>` with the libraries' load paths, in the proof project.
fn rocq_cmd(cfg: &Config, sub: &str) -> Command {
    let mut c = Command::new(&cfg.rocq);
    c.arg(sub).args(["-R", ".", &cfg.ns]).args(cfg.rocq_lib_flags().unwrap_or_default()).current_dir(cfg.rocq_proofs());
    c
}

/// Remove what an earlier build left (so that everything is compiled from the
/// sources, and nothing stale is loaded).
pub fn clean_build(dir: &Path) {
    for e in fs::read_dir(dir).into_iter().flatten().flatten() {
        let p = e.path();
        if p.is_dir() {
            clean_build(&p);
        } else if p.file_name().and_then(|n| n.to_str()).is_some_and(|n| [".vo", ".vok", ".vos", ".glob", ".aux"].iter().any(|x| n.ends_with(x))) {
            let _ = fs::remove_file(&p);
        }
    }
}

/// Compile the project: the model, the trusted files, the implementer's files
/// (in dependency order), `Obligations.v`. Returns the output of `Audit.v`.
fn compile(cfg: &Config, log: &mut Log) -> Result<String, (String, String)> {
    let stage = |s: &str, e: String| (s.to_string(), e);
    let dir = cfg.rocq_proofs();
    clean_build(&dir);
    let rel = |p: &Path| p.strip_prefix(&dir).unwrap_or(p).to_string_lossy().replace('\\', "/");
    let mut files: Vec<String> = vec!["Primitives.v".into()];
    for what in ["Types", "FunsExternal", "Funs"] {
        if code_file(cfg, what).exists() {
            files.push(format!("{CODE}_{what}.v"));
        }
    }
    if dir.join("Mirror.v").exists() {
        files.push("Mirror.v".into());
    }
    // files in the order their `Require`s need
    let mut sorted = |list: Vec<String>, files: &mut Vec<String>| -> Result<(), (String, String)> {
        if list.is_empty() {
            return Ok(());
        }
        let (ok, out) = run_capture(rocq_cmd(cfg, "dep").arg("-sort").args(&list), "rocq dep", log).map_err(|e| stage("rocq", e))?;
        if !ok {
            return Err(stage("rocq", format!("FAIL: rocq dep\n{out}")));
        }
        let order: Vec<String> = out.split_whitespace().map(|f| f.trim_end_matches(".vo").trim_start_matches("./").to_string()).map(|f| if f.ends_with(".v") { f } else { format!("{f}.v") }).filter(|f| list.contains(f)).collect();
        files.extend(order.iter().cloned());
        for f in &list {
            if !files.contains(f) {
                files.push(f.clone());
            }
        }
        Ok(())
    };
    sorted(defs_files(cfg).iter().map(|p| rel(p)).collect(), &mut files)?;
    files.extend(["Vocab.v", "Spec.v", "Statements.v"].iter().map(|s| s.to_string()));
    let mine: Vec<String> = implementer_files(cfg).iter().filter(|p| p.exists()).map(|p| rel(p)).collect();
    sorted(mine.clone(), &mut files)?;
    files.push("Obligations.v".into());
    for f in &files {
        let (ok, out) = run_capture(rocq_cmd(cfg, "compile").arg(f), &format!("rocq compile {f}"), log).map_err(|e| stage("rocq", e))?;
        if !ok {
            let st = if mine.contains(f) { "proofs" } else if f == "Obligations.v" { "obligations" } else { "rocq" };
            let hint = if f == "Obligations.v" { "\n(a theorem of Proofs does not prove exactly its obligation's statement)" } else { "" };
            return Err(stage(st, format!("FAIL: {f} does not compile{hint}\n{}", out.lines().take(60).collect::<Vec<_>>().join("\n"))));
        }
    }
    let (ok, out) = run_capture(rocq_cmd(cfg, "compile").arg("Audit.v"), "axiom audit", log).map_err(|e| stage("axiom audit", e))?;
    if !ok {
        return Err(stage("axiom audit", format!("FAIL: Audit.v\n{out}")));
    }
    Ok(out)
}

/// `rocqchk` over the compiled library: the kernel checks every module again
/// from the `.vo` files and reports the axioms and unsafe flags.
fn rocqchk(cfg: &Config, log: &mut Log) -> Result<(), (String, String)> {
    let stage = |s: &str, e: String| (s.to_string(), e);
    let mut c = Command::new(cfg.rocqchk());
    c.args(["-o", "-silent", "-R", ".", &cfg.ns]).args(cfg.rocq_lib_flags().map_err(|e| stage("rocqchk", e))?).arg(format!("{}.Obligations", cfg.ns)).current_dir(cfg.rocq_proofs());
    let (ok, out) = run_capture(&mut c, "rocqchk", log).map_err(|e| stage("rocqchk", e))?;
    if !ok {
        return Err(stage("rocqchk", format!("FAIL: rocqchk rejects the compiled library\n{}", out.lines().take(40).collect::<Vec<_>>().join("\n"))));
    }
    let summary = parse_rocqchk(&out);
    let allowed = allowed_axioms(cfg);
    let bad_axioms: Vec<&String> = summary.axioms.iter().filter(|a| !allowed.contains(a)).collect();
    if !bad_axioms.is_empty() {
        return Err(stage("axiom audit", format!("FAIL: rocqchk: axioms beyond the allowed ones: {}", bad_axioms.iter().map(|s| s.as_str()).collect::<Vec<_>>().join(", "))));
    }
    if !summary.unsafe_.is_empty() {
        return Err(stage("axiom audit", format!("FAIL: rocqchk: unsafe declarations: {}", summary.unsafe_.join("; "))));
    }
    if !summary.complete {
        return Err(stage("axiom audit", format!("FAIL: rocqchk printed no context summary\n{out}")));
    }
    log.line(&format!("rocqchk: OK ({} axiom(s), all allowed)", summary.axioms.len()));
    Ok(())
}

#[derive(Debug, Default)]
struct ChkSummary {
    axioms: Vec<String>,
    /// Lines of the sections that must be `<none>` (type-in-type, unsafe
    /// fixpoints, assumed positivity), and an impredicative `Set`.
    unsafe_: Vec<String>,
    complete: bool,
}

fn parse_rocqchk(out: &str) -> ChkSummary {
    let mut s = ChkSummary::default();
    let mut section = String::new();
    for l in out.lines() {
        let t = l.trim();
        if t == "CONTEXT SUMMARY" {
            s.complete = true;
        }
        if let Some(h) = t.strip_prefix("* ") {
            section = h.trim_end_matches(':').to_string();
            if let Some(th) = h.strip_prefix("Theory: ") {
                if th.contains("impredicative") || th.contains("Rewrite rules are allowed") {
                    s.unsafe_.push(th.to_string());
                }
            }
            if let Some((name, rest)) = h.split_once(':') {
                section = name.to_string();
                let rest = rest.trim();
                if !rest.is_empty() && rest != "<none>" && !name.starts_with("Theory") && name != "Axioms" {
                    s.unsafe_.push(format!("{name}: {rest}"));
                }
            }
            continue;
        }
        if t.is_empty() || t == "<none>" || t.starts_with('=') || t == "CONTEXT SUMMARY" {
            continue;
        }
        if section == "Axioms" {
            s.axioms.push(t.to_string());
        } else if section.starts_with("Constants/Inductives") || section.starts_with("Inductives whose") {
            s.unsafe_.push(format!("{section}: {t}"));
        }
    }
    s
}

// ------------------------------------------------------------ verify

pub fn verify(cfg: &Config, jail: Option<&Path>, log: &mut Log, mut report: Report) -> Report {
    let start = now();
    let result = verify_inner(cfg, jail, log, &mut report);
    match result {
        Ok(()) => {
            report.pass = true;
            report.stage = "done".into();
            let missing = report.unimplemented();
            if missing.is_empty() {
                log.line("PASS");
            } else {
                log.line(&format!("SPECIFICATION VERIFIED: every obligation so far is proved; not implemented yet: {}", missing.join(", ")));
            }
        }
        Err((stage, msg)) => {
            report.pass = false;
            report.stage = stage;
            for l in msg.lines() {
                log.line(l);
            }
            if report.errors.is_empty() {
                report.errors = msg.lines().filter(|l| l.contains("rror") || l.starts_with("FAIL")).map(|s| s.to_string()).collect();
            }
        }
    }
    report.duration_secs = now() - start;
    report.log_tail = log.text.lines().rev().take(80).map(|s| s.to_string()).collect::<Vec<_>>().into_iter().rev().collect();
    report.finalize();
    report.save(cfg);
    // the jail gets the regenerated files (and their compiled form), whatever the verdict
    if let Some(j) = jail {
        if let Err(e) = crate::jail::sync_forward(cfg, j) {
            log.line(&format!("warning: could not refresh the jail: {e}"));
        }
    }
    report
}

fn set_statuses(report: &mut Report, decls: Vec<DeclStatus>) {
    report.declarations = decls;
    report.obligations = BTreeMap::new();
    for d in &report.declarations {
        for o in &d.obligations {
            report.obligations.insert(o.clone(), "unverified".into());
        }
    }
}

fn verify_inner(cfg: &Config, jail: Option<&Path>, log: &mut Log, report: &mut Report) -> Result<(), (String, String)> {
    let stage = |s: &str, e: String| (s.to_string(), e);
    // the agent's files, from its jail
    if let Some(j) = jail {
        for note in crate::jail::sync_back(cfg, j).map_err(|e| stage("jail sync", e))? {
            log.line(&note);
        }
    }
    // 0. the mirror's Rust types (a specification file), then the specification
    crate::mirror_rocq::prepare(cfg, log).map_err(|e| stage("mirror", e))?;
    let prog = crate::verify::parse_spec(cfg).map_err(|e| stage("specification", e))?;
    let (_, lowered) = lower(cfg, &prog).map_err(|e| stage("specification", e))?;
    set_statuses(report, decl_statuses(cfg, &lowered));
    let sources = crate::verify::source_snapshot(cfg);
    // 1. the crate builds, in safe Rust
    let feat_args = cfg.cargo_feature_args();
    run(Command::new("cargo").args(["build", "--quiet"]).args(&feat_args).env("DJINN_VERIFYING", "1").current_dir(&cfg.crate_dir), "cargo build", log).map_err(|e| stage("cargo build", e))?;
    crate::verify::no_std_check(cfg, log).map_err(|e| stage("no_std", e))?;
    crate::verify::check_safe(cfg).map_err(|e| stage("unsafe", e))?;
    // 2. the model
    aeneas_pipeline(cfg, &prog, log)?;
    // 3. the trusted files, named after the model just written
    let lowered = translate_opts(cfg, log, true).map_err(|e| stage("translate", e))?;
    if crate::verify::source_snapshot(cfg) != sources {
        return Err(stage("translate", "the solution changed during translate: verify again".into()));
    }
    set_statuses(report, decl_statuses(cfg, &lowered));
    // 4. the implementer's files
    audit_sources(cfg).map_err(|e| stage("escape hatch", e))?;
    report.evidence = crate::verify::evidence(cfg);
    if let Some(why) = report.evidence.strip_prefix("invalid: ") {
        return Err(stage("evidence", format!("FAIL: the solution and proof files cannot be fingerprinted: {why}")));
    }
    // 5. compile; 6. the audit
    let out = compile(cfg, log)?;
    let verdicts = emit_rocq::parse_audit(&out);
    let allowed = allowed_axioms(cfg);
    let assumed = assumed_axioms(cfg);
    let expected: Vec<String> = report.obligations.keys().cloned().collect();
    let mut bad = Vec::new();
    let mut seen = HashSet::new();
    for (name, assumptions) in &verdicts {
        seen.insert(name.clone());
        let (st, admitted) = verdict(&cfg.ns, name, assumptions, &allowed, &assumed);
        if st != "proved" {
            bad.push(format!("{name}: {}", if st == "admitted" { format!("not proved (Admitted: {})", admitted.iter().map(|s| s.as_str()).collect::<Vec<_>>().join(", ")) } else { st.clone() }));
        }
        report.obligations.insert(name.clone(), st);
    }
    for e in &expected {
        if !seen.contains(e) {
            bad.push(format!("{e}: missing from the audit"));
        }
    }
    if !bad.is_empty() {
        return Err(stage("axiom audit", format!("FAIL: axiom audit\n  {}", bad.join("\n  "))));
    }
    rocqchk(cfg, log)?;
    log.line(&format!("audit: {} obligation(s), every one proved", verdicts.len()));
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_consistent_obligation_may_not_use_the_assumptions() {
        let allowed: Vec<String> = ["Stdlib.Logic.Classical_Prop.classic", "R.Spec.ext_spec", "R.Spec.a_holds", "R.Spec.b_holds"].iter().map(|s| s.to_string()).collect();
        let assumed: Vec<String> = ["R.Spec.a_holds", "R.Spec.b_holds"].iter().map(|s| s.to_string()).collect();
        let printed: Vec<String> = ["R.Spec.ext_spec", "R.Spec.a_holds"].iter().map(|s| s.to_string()).collect();
        // any other obligation may use them
        assert_eq!(verdict("R", "lem.holds", &printed, &allowed, &assumed).0, "proved");
        // the consistency of the assumptions may not (`exist _ ext_spec a_holds`)
        assert_eq!(verdict("R", "a.consistent", &printed, &allowed, &assumed).0, "axioms R.Spec.a_holds");
        let short: Vec<String> = vec!["b_holds".to_string()];
        assert_eq!(verdict("R", "a.consistent", &short, &allowed, &assumed).0, "axioms b_holds");
        assert_eq!(verdict("R", "a.consistent", &printed[..1], &allowed, &assumed).0, "proved");
        let adm: Vec<String> = vec!["R.Proofs.a_consistent".to_string()];
        assert_eq!(verdict("R", "a.consistent", &adm, &allowed, &assumed).0, "admitted");
    }

    #[test]
    fn relative_paths() {
        use std::path::Path;
        assert_eq!(super::relative_to(Path::new("/a/ex/c/djinn/rocq/proofs"), Path::new("/a/ex/c/../../tools/cc/lib")), Path::new("../../../../../tools/cc/lib"));
        assert_eq!(super::relative_to(Path::new("/a/b"), Path::new("/a/b/./c")), Path::new("c"));
        assert_eq!(super::relative_to(Path::new("/a/b"), Path::new("/a/b")), Path::new("."));
    }

    #[test]
    fn items_of_a_mutual_group() {
        // the second member starts with `with`; each member keeps its own
        // constructors (Aeneas drops the `_` of `EXPR_SIZEOF`)
        let mutual = "(** [p::Expr]\n    Source: x *)\nInductive Expr_t :=\n| Expr_EXPRSIZEOF : Ty_t -> Expr_t\n| Expr_Var : u64 -> Expr_t\n\n(** [p::Ty]\n    Source: y *)\nwith Ty_t :=\n| Ty_TYPEOF : Expr_t -> Ty_t\n| Ty_Tint : Ty_t\n.\n\n(** [p::Size]\n    Source: z *)\nInductive Size_t := | Size_I32 : Size_t.\n";
        let it = parse_items(mutual);
        assert_eq!(
            it.iter().map(|i| (i.path.as_str(), i.name.as_str(), i.ctors.clone())).collect::<Vec<_>>(),
            vec![
                ("p::Expr", "Expr_t", vec!["Expr_EXPRSIZEOF".to_string(), "Expr_Var".to_string()]),
                ("p::Ty", "Ty_t", vec!["Ty_TYPEOF".to_string(), "Ty_Tint".to_string()]),
                ("p::Size", "Size_t", vec!["Size_I32".to_string()]),
            ]
        );
    }

    #[test]
    fn items_of_an_aeneas_file() {
        let types = "(** [probe::Point]\n    Source: 'src/lib.rs', lines 1:0-1:42\n    Visibility: public *)\nRecord Point_t := mkPoint_t { point_x : i32; point_y : u8; }.\n\n(** [probe::Shape]\n    Source: 'src/lib.rs', lines 2:0-2:60\n    Visibility: public *)\nInductive Shape_t :=\n| Shape_Dot : Shape_t\n| Shape_Circle : u32 -> Shape_t\n.\n";
        let it = parse_items(types);
        assert_eq!(it.len(), 2);
        assert_eq!(it[0].name, "Point_t");
        assert_eq!(it[0].mk.as_deref(), Some("mkPoint_t"));
        assert_eq!(it[0].fields, vec!["point_x", "point_y"]);
        assert_eq!(it[1].ctors, vec!["Shape_Dot", "Shape_Circle"]);
        // the file's header comment heads no definition
        let headed = "(** THIS FILE WAS AUTOMATICALLY GENERATED BY AENEAS *)\n(** [p]: type definitions *)\nRequire Import Primitives.\nModule Code_Types.\n\n(** [p::Init]\n    Source: x *)\nInductive Init_t :=\n| Init_InitInt8 : i32 -> Init_t\n.\n";
        assert_eq!(parse_items(headed).iter().map(|i| (i.path.clone(), i.ctors.clone())).collect::<Vec<_>>(), vec![("p::Init".to_string(), vec!["Init_InitInt8".to_string()])]);
        let one = "(** [p::Size]\n    Source: x *)\nInductive Size_t := | Size_I32 : Size_t.\n\n(** [p::Ty]\n    Source: y *)\nInductive Ty_t :=\n| Ty_Tint :\n  Size_t -> Ty_t\n| Ty_Tvoid : Ty_t\n.\n";
        let it = parse_items(one);
        assert_eq!(it.iter().map(|i| i.ctors.clone()).collect::<Vec<_>>(), vec![vec!["Size_I32"], vec!["Ty_Tint", "Ty_Tvoid"]]);
        let funs = "(** [c::solution::count]: loop 0:\n    Source: x *)\nFixpoint solution_count_loop\n  (n : nat) (v : slice i32) : result usize :=\n  x.\n\n(** [c::spec::count]:\n    Source: y *)\nDefinition spec_count (n : nat) (v : slice i32) : result usize :=\n  z.\n(** [c::spec::id]:\n    Source: y *)\nDefinition spec_id (x : i32) : result i32 :=\n  Ok x.\n";
        let it = parse_items(funs);
        assert_eq!(it.iter().map(|i| (i.path.as_str(), i.name.as_str(), i.fuel)).collect::<Vec<_>>(), vec![("c::spec::count", "spec_count", true), ("c::spec::id", "spec_id", false)]);
    }

    #[test]
    fn literals_for_rocq() {
        let j = |s: &str| serde_json::from_str::<serde_json::Value>(s).unwrap();
        assert!(super::unprintable_literals(&j(r#"{"options": {"dest_file": "/tmp/(*x"}, "files": [{"name": {"Local": "src/lib.rs"}, "contents": "a (* b"}], "attr_info": {"attributes": [{"DocComment": " x /- (* y"}]}, "item_meta": {"source_text": "Some(*n)"}, "n": "a/-b", "t": {"Float": "F64"}}"#)).is_empty());
        for bad in [r#"{"v": {"Value": {"Str": "q"}}}"#, r#"{"v": {"Value": {"Char": "q"}}}"#, r#"{"t": {"Float": {"value": "1.0"}}}"#, r#"{"b": {"ByteStr": [1]}}"#, r#"{"n": "x*)y"}"#, r#"["(*"]"#] {
            assert_eq!(super::unprintable_literals(&j(bad)).len(), 1, "{bad}");
        }
    }

    #[test]
    fn banned_vernacular() {
        assert_eq!(banned_in(&strip_comments("Lemma x : True. Proof. exact I. Qed.")), None);
        assert_eq!(banned_in(&strip_comments("(* Axiom in a comment *) Lemma x : True. Proof. exact I. Qed.")), None);
        assert_eq!(banned_in(&strip_comments("Axiom cheat : False.")), Some("Axiom"));
        assert_eq!(banned_in(&strip_comments("Unset Guard Checking.")), Some("Unset Guard Checking"));
        assert_eq!(banned_in(&strip_comments("#[bypass_check(guard)] Fixpoint f (n : nat) : nat := f n.")), Some("bypass_check"));
        assert_eq!(banned_in(&strip_comments("Lemma axiom_free : True. Proof. idtac \"Axiom\". exact I. Qed.")), None);
    }

    #[test]
    fn rocqchk_summary() {
        let out = "\nCONTEXT SUMMARY\n===============\n\n* Theory: Set is predicative\n  \n* Theory: Rewrite rules are not allowed\n  \n* Axioms:\n    Stdlib.Logic.ClassicalEpsilon.constructive_indefinite_description\n    Stdlib.Logic.Classical_Prop.classic\n  \n* Constants/Inductives relying on type-in-type: <none>\n  \n* Constants/Inductives relying on unsafe (co)fixpoints: <none>\n  \n* Inductives whose positivity is assumed: <none>\n";
        let s = parse_rocqchk(out);
        assert!(s.complete);
        assert_eq!(s.axioms, vec!["Stdlib.Logic.ClassicalEpsilon.constructive_indefinite_description", "Stdlib.Logic.Classical_Prop.classic"]);
        assert!(s.unsafe_.is_empty(), "{:?}", s.unsafe_);
        let bad = out.replace("unsafe (co)fixpoints: <none>", "unsafe (co)fixpoints:\n    Foo.f");
        assert!(!parse_rocqchk(&bad).unsafe_.is_empty());
    }
}
