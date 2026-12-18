//! Rendering the Rocq backend's files from lowered declarations (`lower_rocq`):
//! `Spec.v`, `Statements.v`, `Obligations.v`, the `Proofs.v` skeleton and
//! `Audit.v`. `Primitives.v` and `Vocab.v` are shipped as they are, by
//! `cargo djinn`.
//!
//! The trust story, as in the Lean backend: `Statements.v` states every
//! obligation (a `Definition … : Prop`), elaborated without the implementer's
//! `Proofs.v`; `Obligations.v` gives each obligation the type `Statements.X`
//! and takes its term from `Proofs.X`, so the kernel checks that the proof
//! proves exactly the statement; `Audit.v` prints the assumptions of each, and
//! `rocqchk` checks the whole library again and lists its axioms.

use crate::ast::*;
use crate::lower::Lowered;
use crate::lower_rocq::*;
use crate::types::{needs_view, TypeNames};
use std::collections::{HashMap, HashSet};

pub struct RocqCx<'a> {
    /// The logical path of the Rocq project (`-R . <ns>`), e.g. `Clamp`.
    pub ns: &'a str,
    /// The prefix of the Aeneas modules: `<code>_Types`, `<code>_Funs`.
    pub code: &'a str,
    /// Rust function name → Rocq name of the Aeneas model of its
    /// implementation (the `crate::spec::f` delegation).
    pub impl_names: &'a HashMap<String, String>,
    /// The declarations whose model takes fuel (it loops or recurses).
    pub fuel: &'a HashSet<String>,
    /// Names of the Aeneas types, constructors and fields (see `lower_rocq`).
    pub type_names: &'a TypeNames,
    /// Is the Aeneas `Types` module available?
    pub has_types: bool,
    /// Is the Aeneas `Funs` module available?
    pub has_funs: bool,
    /// The user types of the specification, for their defaults.
    pub types: &'a TypeDefs,
    /// Further `Require`s every generated file starts with: the crate's
    /// Rocq libraries (`rocq_libs`), the mirror's conversions and the
    /// trusted definitions of `#[rocq(..)]` rels.
    pub requires: &'a [String],
}

/// The allowed axioms, by the fully qualified names `rocqchk` prints. The
/// counterparts of Lean's propext, Classical.choice and Quot.sound: classical
/// logic, the choice the classical `djinn_decide` makes, and (for the
/// implementer's convenience) functional extensionality and proof irrelevance.
pub const ALLOWED_AXIOMS: &[&str] = &[
    "Stdlib.Logic.Classical_Prop.classic",
    "Stdlib.Logic.ClassicalEpsilon.constructive_indefinite_description",
    "Stdlib.Logic.IndefiniteDescription.constructive_indefinite_description",
    "Stdlib.Logic.FunctionalExtensionality.functional_extensionality_dep",
    "Stdlib.Logic.ProofIrrelevance.proof_irrelevance",
];

/// The files `cargo djinn` writes (and so the implementer may not shadow):
/// module names, without `.v`.
pub const TRUSTED_MODULES: &[&str] = &["Primitives", "Vocab", "Mirror", "Spec", "Statements", "Obligations", "Audit"];

fn binders(cx: &RocqCx, vars: &[(String, RType)], view: bool) -> String {
    vars.iter()
        .map(|(n, t)| format!("({} : {})", rocq_ident(n), if view { rocq_view_type(t, cx.type_names) } else { rocq_type(t, cx.type_names) }))
        .collect::<Vec<_>>()
        .join(" ")
}

/// A leading space before a non-empty list.
fn sp(s: &str) -> String {
    if s.trim().is_empty() {
        String::new()
    } else {
        format!(" {}", s.trim())
    }
}

fn names(vars: &[(String, RType)]) -> String {
    vars.iter().map(|(n, _)| rocq_ident(n)).collect::<Vec<_>>().join(" ")
}

fn choice_binders(choices: &[(String, String)]) -> String {
    choices.iter().map(|(n, t)| format!("({n} : {t})")).collect::<Vec<_>>().join(" ")
}

fn choice_names(choices: &[(String, String)]) -> String {
    choices.iter().map(|(n, _)| n.clone()).collect::<Vec<_>>().join(" ")
}

/// `forall binders, ` — or nothing, without binders.
fn forall(binders: &str) -> String {
    if binders.trim().is_empty() {
        String::new()
    } else {
        format!("forall {}, ", binders.trim())
    }
}

/// `forall binders,` before a line break (no trailing space).
fn forall_nl(binders: &str) -> String {
    forall(binders).trim_end().to_string()
}

fn conj_lines(ps: &[String]) -> String {
    if ps.is_empty() {
        "True".into()
    } else {
        ps.iter().map(|p| if ps.len() > 1 { format!("({p})") } else { p.clone() }).collect::<Vec<_>>().join(" /\\\n  ")
    }
}

/// The Rocq identifier of an obligation `f.kind`.
pub fn ob_ident(name: &str) -> String {
    name.replace('.', "_")
}

/// `Spec.v` and `Statements.v` need the crate's Rocq libraries only when a
/// `#[rocq(..)]` rel refers to them: otherwise the specification stands on
/// its own (and a library may in turn be built on it).
fn uses_libs(decls: &[Lowered]) -> bool {
    decls.iter().any(|d| d.rocq_bridge)
}

fn header(cx: &RocqCx, funs: bool, extra: &str) -> String {
    header_with(cx, funs, extra, true)
}

fn header_with(cx: &RocqCx, funs: bool, extra: &str, libs: bool) -> String {
    let mut s = String::new();
    s.push_str("From Stdlib Require Import ZArith List.\n");
    s.push_str(&format!("Require Import {0}.Primitives.\nImport Primitives.\nRequire Import {0}.Vocab.\n", cx.ns));
    if funs && cx.has_funs {
        s.push_str(&format!("Require Import {0}.{1}_Funs.\nImport {1}_Funs.\n", cx.ns, cx.code));
    } else if cx.has_types {
        s.push_str(&format!("Require Import {0}.{1}_Types.\nImport {1}_Types.\n", cx.ns, cx.code));
    }
    for r in cx.requires.iter().filter(|_| libs) {
        s.push_str(r);
        s.push('\n');
    }
    s.push_str(extra);
    s.push_str("Import ListNotations.\nLocal Open Scope Z_scope.\n\n");
    s
}

/// The defaults of the user types `named` (for `djinn_at` on a list of
/// them), as `Instance` lines in an order Rocq accepts: each after the
/// instances it uses. A struct's default is the record of its fields'
/// defaults. An enum's is a variant applied to its fields' defaults: the
/// first variant that does not hold the type itself whose fields all have
/// defaults by then, else the first variant (holding it only through a
/// list, an option, …) that does. Lists, options, slices and `Vec`s have
/// defaults whatever their element; an array needs its element's, a
/// `TotalMap` its codomain's.
///
/// Emitting in `named`'s own order (the post-order of `named_closure`) is
/// right when the types do not recurse through each other. On a cycle
/// (`enum E { Node(P), Leaf }`, `struct P { e: E }`) the walk entered at `E`
/// emits `P` first, whose default needs `E`'s; and the first variant without
/// the type itself may need a type of the cycle that has no default yet,
/// though a later variant needs none. Here a type is emitted once some
/// variant can be, keeping `named`'s order among the ready ones (so nothing
/// changes for types without such a cycle). A type that never becomes ready
/// gets its first variant without the type itself, as before, and Rocq
/// reports it.
fn default_instances(cx: &RocqCx, named: &[String]) -> Vec<String> {
    fn has(t: &RType, named: &[String], done: &[String]) -> bool {
        match t {
            RType::Named(n) => done.contains(n) || !named.contains(n),
            RType::Seq(e, SeqKind::Array(_)) => has(e, named, done),
            RType::Fun(_, b) => has(b, named, done),
            RType::Result(a, b) => has(a, named, done) && has(b, named, done),
            _ => true,
        }
    }
    fn mentions(t: &RType, n: &str) -> bool {
        match t {
            RType::Named(x) => x == n,
            RType::Seq(e, _) | RType::Option(e) => mentions(e, n),
            RType::Result(a, b) | RType::Map(a, b) => mentions(a, n) || mentions(b, n),
            _ => false,
        }
    }
    // the variants in order of preference: without the type itself first
    let candidates = |n: &str| -> Vec<usize> {
        let e = &cx.types.enums[n];
        let holds = |k: usize| e.variants[k].fields.iter().any(|(_, t)| mentions(t, n));
        let mut v: Vec<usize> = (0..e.variants.len()).filter(|&k| !holds(k)).collect();
        v.extend((0..e.variants.len()).filter(|&k| holds(k)));
        v
    };
    // a type's choice once it can have a default: `None` for a struct
    let ready = |n: &String, done: &[String]| -> Option<Option<usize>> {
        if let Some(st) = cx.types.structs.get(n) {
            st.fields.iter().all(|(_, t)| has(t, named, done)).then_some(None)
        } else if let Some(e) = cx.types.enums.get(n) {
            candidates(n).into_iter().find(|&k| e.variants[k].fields.iter().all(|(_, t)| has(t, named, done))).map(Some)
        } else {
            Some(None)
        }
    };
    let mut done: Vec<String> = Vec::new();
    let mut out = Vec::new();
    loop {
        let next = named.iter().filter(|n| !done.contains(n)).find_map(|n| ready(n, &done).map(|c| (n, c)));
        let Some((n, choice)) = next else { break };
        done.push(n.clone());
        if let Some(i) = default_instance(cx, n, choice) {
            out.push(i);
        }
    }
    for n in named {
        if !done.contains(n) {
            let first = cx.types.enums.get(n).and_then(|e| candidates(n).into_iter().find(|&k| !e.variants[k].fields.iter().any(|(_, t)| mentions(t, n))));
            if let Some(i) = default_instance(cx, n, first) {
                out.push(i);
            }
        }
    }
    out
}

/// The default of the user type `n`: the record of its fields' defaults, or
/// variant `variant` of the enum applied to its fields' defaults.
fn default_instance(cx: &RocqCx, n: &str, variant: Option<usize>) -> Option<String> {
    let ty = rocq_type_name(n, cx.type_names);
    let val = if let Some(s) = cx.types.structs.get(n) {
        let fields = s.fields.iter().map(|_| "djinn_default").collect::<Vec<_>>();
        format!("{}{}", rocq_mk(n, cx.type_names), sp(&fields.join(" ")))
    } else if let Some(e) = cx.types.enums.get(n) {
        let v = &e.variants[variant?];
        let fields = v.fields.iter().map(|_| "djinn_default").collect::<Vec<_>>();
        format!("{}{}", rocq_ctor(n, &v.name, cx.type_names), sp(&fields.join(" ")))
    } else {
        return None;
    };
    Some(format!("#[global] Instance djinn_default_{ty} : Djinn_default {ty} := {val}.\n"))
}

/// The ghost types (`#[djinn::ghost]`), which no Rust code defines: one
/// `Inductive` per group of mutually recursive types, dependencies first,
/// sequences as lists. A struct is a one-constructor type with a projection
/// per field (a `Record` when it is alone), and each type gets a default.
pub fn ghost_types_v(cx: &RocqCx) -> String {
    let types = cx.types;
    let mut ghosts: Vec<String> = types.ghost.iter().cloned().collect();
    ghosts.sort();
    if ghosts.is_empty() {
        return String::new();
    }
    let field_types = |n: &str| -> Vec<RType> {
        if let Some(st) = types.structs.get(n) {
            st.fields.iter().map(|(_, t)| t.clone()).collect()
        } else if let Some(e) = types.enums.get(n) {
            e.variants.iter().flat_map(|v| v.fields.iter().map(|(_, t)| t.clone())).collect()
        } else {
            vec![]
        }
    };
    fn mentions(t: &RType, out: &mut Vec<String>) {
        match t {
            RType::Named(x) => out.push(x.clone()),
            RType::Seq(e, _) | RType::Option(e) | RType::Stream(e) => mentions(e, out),
            RType::Result(a, b) | RType::Map(a, b) | RType::Fun(a, b) => {
                mentions(a, out);
                mentions(b, out);
            }
            _ => {}
        }
    }
    let deps = |n: &str| -> Vec<String> {
        let mut out = Vec::new();
        for t in field_types(n) {
            mentions(&t, &mut out);
        }
        out.retain(|m| types.ghost.contains(m));
        out.sort();
        out.dedup();
        out
    };
    // Tarjan's strongly connected components, emitted dependencies first
    struct T<'a> {
        index: HashMap<String, usize>,
        low: HashMap<String, usize>,
        stack: Vec<String>,
        on: HashSet<String>,
        next: usize,
        out: Vec<Vec<String>>,
        deps: &'a dyn Fn(&str) -> Vec<String>,
    }
    fn visit(t: &mut T, v: &str) {
        t.index.insert(v.into(), t.next);
        t.low.insert(v.into(), t.next);
        t.next += 1;
        t.stack.push(v.into());
        t.on.insert(v.into());
        for w in (t.deps)(v) {
            if !t.index.contains_key(&w) {
                visit(t, &w);
                let lw = t.low[&w];
                let lv = t.low[v];
                t.low.insert(v.into(), lv.min(lw));
            } else if t.on.contains(&w) {
                let iw = t.index[&w];
                let lv = t.low[v];
                t.low.insert(v.into(), lv.min(iw));
            }
        }
        if t.low[v] == t.index[v] {
            let mut comp = Vec::new();
            while let Some(w) = t.stack.pop() {
                t.on.remove(&w);
                let done = w == v;
                comp.push(w);
                if done {
                    break;
                }
            }
            comp.sort();
            t.out.push(comp);
        }
    }
    let mut t = T { index: HashMap::new(), low: HashMap::new(), stack: vec![], on: HashSet::new(), next: 0, out: vec![], deps: &deps };
    for g in &ghosts {
        if !t.index.contains_key(g) {
            visit(&mut t, g);
        }
    }
    let names = cx.type_names;
    let ty = |t: &RType| rocq_view_type(t, names);
    let mut s = String::from("(** ** The ghost types (specification only) *)\n\n");
    for comp in t.out {
        let recursive = comp.len() > 1 || deps(&comp[0]).contains(&comp[0]);
        let lone_struct = !recursive && types.structs.contains_key(&comp[0]);
        if lone_struct {
            let n = &comp[0];
            let st = &types.structs[n];
            let fields: Vec<String> = st.fields.iter().map(|(f, ft)| format!("{} : {}", rocq_field(n, f, names), ty(ft))).collect();
            s.push_str(&format!("Record {} : Type := {} {{ {} }}.\n", rocq_type_name(n, names), rocq_mk(n, names), fields.join("; ")));
        } else {
            let mut parts = Vec::new();
            for n in &comp {
                let tn = rocq_type_name(n, names);
                let ctors: Vec<(String, Vec<RType>)> = if let Some(st) = types.structs.get(n) {
                    vec![(rocq_mk(n, names), st.fields.iter().map(|(_, t)| t.clone()).collect())]
                } else {
                    types.enums[n].variants.iter().map(|v| (rocq_ctor(n, &v.name, names), v.fields.iter().map(|(_, t)| t.clone()).collect())).collect()
                };
                let cs: Vec<String> = ctors
                    .iter()
                    .map(|(c, fs)| {
                        let args: String = fs.iter().map(|f| format!("{} -> ", rparen(ty(f)))).collect();
                        format!("\n  | {c} : {args}{tn}")
                    })
                    .collect();
                parts.push(format!("{tn} : Type :={}", cs.join("")));
            }
            s.push_str(&format!("Inductive {}.\n", parts.join("\nwith ")));
            for n in &comp {
                if let Some(st) = types.structs.get(n) {
                    let k = st.fields.len();
                    for (i, (f, ft)) in st.fields.iter().enumerate() {
                        let pats: Vec<String> = (0..k).map(|j| if j == i { "y".to_string() } else { "_".to_string() }).collect();
                        s.push_str(&format!("Definition {} (x : {}) : {} := match x with {} {} => y end.\n", rocq_field(n, f, names), rocq_type_name(n, names), ty(ft), rocq_mk(n, names), pats.join(" ")));
                    }
                }
            }
        }
        // defaults: a variant (or the struct) that holds none of the group
        for n in &comp {
            let tn = rocq_type_name(n, names);
            let holds = |fs: &[RType]| {
                let mut m = Vec::new();
                for f in fs {
                    mentions(f, &mut m);
                }
                m.iter().any(|x| comp.contains(x))
            };
            let val = if let Some(st) = types.structs.get(n) {
                let fs: Vec<RType> = st.fields.iter().map(|(_, t)| t.clone()).collect();
                if holds(&fs) {
                    None
                } else {
                    Some(format!("{}{}", rocq_mk(n, names), " djinn_default".repeat(fs.len())))
                }
            } else {
                types.enums[n].variants.iter().find(|v| !holds(&v.fields.iter().map(|(_, t)| t.clone()).collect::<Vec<_>>())).map(|v| format!("{}{}", rocq_ctor(n, &v.name, names), " djinn_default".repeat(v.fields.len())))
            };
            if let Some(v) = val {
                s.push_str(&format!("#[global] Instance djinn_default_{tn} : Djinn_default {tn} := {v}.\n"));
            }
        }
        s.push('\n');
    }
    s
}

/// `Spec.v`: every declaration's `_pre` and `_spec` (`_body` too, with choices).
pub fn spec_v(cx: &RocqCx, decls: &[Lowered]) -> String {
    let mut s = String::new();
    s.push_str("(** Spec.v — generated by `cargo djinn`. TRUSTED: do not edit.\n");
    s.push_str("    Regenerated from the specification on every `cargo djinn verify`.\n\n");
    s.push_str("    Every Rust parameter appears here in its mathematical view: sequences\n");
    s.push_str("    as `list`, numbers compared through `to_Z`. The Aeneas types reappear\n");
    s.push_str("    in the `impl_correct` obligations. *)\n");
    let ambient = decls.iter().any(|d| !d.ambient_calls.is_empty());
    s.push_str(&header_with(cx, ambient, "", uses_libs(decls)));
    // `djinn_at` on a list of a user type needs a default; Aeneas defines none
    let mut named: Vec<String> = Vec::new();
    for d in decls {
        for n in &d.named_types {
            if !named.contains(n) {
                named.push(n.clone());
            }
        }
    }
    // the non-ghost types the ghost types hold need defaults too
    {
        let mut ghosts: Vec<&String> = cx.types.ghost.iter().collect();
        ghosts.sort();
        let mut seen = Vec::new();
        let mut more = Vec::new();
        for g in ghosts {
            crate::lower::named_closure(&RType::Named(g.clone()), cx.types, &mut seen, &mut more);
        }
        for n in more {
            if !named.contains(&n) {
                named.push(n);
            }
        }
    }
    if cx.has_types {
        let mut any = false;
        let plain: Vec<String> = named.iter().filter(|n| !cx.types.ghost.contains(*n)).cloned().collect();
        for i in default_instances(cx, &plain) {
            s.push_str(&i);
            any = true;
        }
        if any {
            s.push('\n');
        }
    }
    s.push_str(&ghost_types_v(cx));
    for d in decls {
        s.push_str(&format!("(** ** {} {} *)\n\n", d.kind.word(), d.name));
        s.push_str(&format!("Definition {}_pre{} : Prop :=\n  {}.\n\n", d.name, sp(&binders(cx, &d.inputs, true)), conj_lines(&d.pre)));
        if d.abstract_rel {
            // left open: a parameter of the specification
            let tys: Vec<String> = d.inputs.iter().chain(d.outputs.iter()).map(|(_, t)| rparen(rocq_view_type(t, cx.type_names))).collect();
            s.push_str(&format!("(** Left open by the specification (`#[open]`): what is known of it is
    stated by its `#[assume]` rels. *)
Parameter {}_spec : {}.

", d.name, if tys.is_empty() { "Prop".to_string() } else { format!("{} -> Prop", tys.join(" -> ")) }));
            continue;
        }
        if let Some(params) = &d.assumption {
            // assumed: an axiom, over its abstract rels (bound in `_of`, so
            // that its consistency obligation can quantify over them)
            let bs: String = params.iter().map(|(n, t)| format!(" ({n} : {t})")).collect();
            let ns: String = params.iter().map(|(n, _)| format!(" {n}")).collect();
            s.push_str(&format!("Definition {}_spec_of{bs} : Prop :=
  {}.
", d.name, conj_lines(&d.spec)));
            s.push_str(&format!("Definition {}_spec : Prop := {}_spec_of{ns}.
", d.name, d.name));
            s.push_str(&format!("(** Assumed by the specification (`#[assume]`). *)
Axiom {}_holds : {}_spec.

", d.name, d.name));
            continue;
        }
        let pre_app = format!("{}_pre{}", d.name, sp(&names(&d.inputs)));
        let mut all = vec![pre_app];
        all.extend(d.spec.iter().cloned());
        if !d.rec_group.is_empty() {
            // a recursive group: one (mutual) `Inductive`, once all its members'
            // `_pre` are defined, at the place of its last member
            let last = decls.iter().rposition(|e| d.rec_group.contains(&e.name));
            if last.map(|i| decls[i].name == d.name).unwrap_or(false) {
                s.push_str(&rec_group_inductive(cx, decls, &d.rec_group));
            }
            s.push('\n');
            continue;
        }
        let rel = if d.choices.is_empty() { "spec" } else { "body" };
        s.push_str(&format!(
            "Definition {}_{rel}{}{}{} : Prop :=\n  {}.\n",
            d.name,
            sp(&binders(cx, &d.inputs, true)),
            sp(&choice_binders(&d.choices)),
            sp(&binders(cx, &d.outputs, true)),
            conj_lines(&all)
        ));
        if !d.choices.is_empty() {
            s.push_str(&format!(
                "\n(** `{}` is weakly specified: the implementer chooses {}, each a function of\n    the inputs and of the `for` variables around its statement (or call site). *)\nDefinition {}_spec{}{} : Prop :=\n  exists {}, {}_body{}{}{}.\n",
                d.name,
                d.choices.iter().map(|(n, _)| format!("`{n}`")).collect::<Vec<_>>().join(", "),
                d.name,
                sp(&binders(cx, &d.inputs, true)),
                sp(&binders(cx, &d.outputs, true)),
                choice_binders(&d.choices),
                d.name,
                sp(&names(&d.inputs)),
                sp(&choice_names(&d.choices)),
                sp(&names(&d.outputs))
            ));
        }
        s.push('\n');
    }
    s
}

/// A group of mutually recursive declarations as one `Inductive`: the least
/// relations closed under their bodies. Each has one constructor, `f_spec_intro`,
/// whose premises are the precondition and the body's top-level statements.
/// Rocq checks that the calls are strictly positive (a call under a negation,
/// or on the left of `=>`, is not).
fn rec_group_inductive(cx: &RocqCx, decls: &[Lowered], group: &[String]) -> String {
    let mut parts = Vec::new();
    for n in group {
        let Some(d) = decls.iter().find(|e| &e.name == n) else { continue };
        let tys: Vec<String> = d.inputs.iter().chain(d.outputs.iter()).map(|(_, t)| rocq_view_type(t, cx.type_names)).collect();
        let arity = tys.iter().map(|t| format!("{t} -> ")).collect::<String>();
        let mut prem = vec![format!("{}_pre{}", d.name, sp(&names(&d.inputs)))];
        prem.extend(d.spec.iter().map(|p| format!("({p})")));
        let all: Vec<(String, RType)> = d.inputs.iter().chain(d.outputs.iter()).cloned().collect();
        parts.push(format!(
            "{}_spec : {arity}Prop :=\n  | {}_spec_intro : {}\n      {} ->\n      {}_spec{}",
            d.name,
            d.name,
            forall_nl(&binders(cx, &all, true)),
            prem.join(" ->\n      "),
            d.name,
            sp(&names(&all)),
        ));
    }
    format!("#[warnings=\"-register-all\"]\nInductive {}.\n", parts.join("\nwith "))
}

/// One obligation: its name (`f.kind`, as in the Lean backend), statement,
/// and the generator's own proof, when it has one.
pub struct Obligation {
    pub name: String,
    pub doc: String,
    pub statement: String,
    pub generated_proof: Option<String>,
}

/// The view of an implementation value `n` of type `t`.
fn view_of(n: &str, t: &RType, names: &TypeNames) -> String {
    if needs_view(t) {
        rocq_view_term(n, t, names)
    } else {
        n.to_string()
    }
}

pub fn obligations(cx: &RocqCx, d: &Lowered) -> Vec<Obligation> {
    let mut v = Vec::new();
    let ins = binders(cx, &d.inputs, true);
    let in_names = names(&d.inputs);
    let out_names = names(&d.outputs);
    let spec = format!("{}_spec", d.name);
    let pre = format!("{}_pre", d.name);
    let body = if d.choices.is_empty() { spec.clone() } else { format!("{}_body", d.name) };
    let ch_binders = choice_binders(&d.choices);
    let ch_names = choice_names(&d.choices);
    let app = |outs: &str| format!("{body}{}{}{}", sp(&in_names), sp(&ch_names), sp(outs));

    // one obligation per group of assumptions sharing open rels, on its
    // first: the others are consistent as part of it (`emit::consistent_obligation`)
    if let Some(o) = crate::emit::consistent_obligation(d, "exists", "/\\", "open") {
        v.push(Obligation { name: o.name, doc: o.doc, statement: o.statement, generated_proof: None });
    }
    if d.kind == Kind::Func {
        // no Rust name has a `'`: these binders capture nothing
        let one = d.outputs.len() == 1;
        let o1: Vec<(String, RType)> = d.outputs.iter().enumerate().map(|(i, (_, t))| (if one { "o1'".to_string() } else { format!("o{i}_1'") }, t.clone())).collect();
        let o2: Vec<(String, RType)> = d.outputs.iter().enumerate().map(|(i, (_, t))| (if one { "o2'".to_string() } else { format!("o{i}_2'") }, t.clone())).collect();
        let eqs: Vec<String> = o1.iter().zip(&o2).map(|((a, _), (b, _))| format!("{a} = {b}")).collect();
        let doc = if d.choices.is_empty() {
            "GUARANTEE: for fixed inputs, any two outputs satisfying the relation are\n    equal: the declaration denotes a (partial) function.".to_string()
        } else {
            format!(
                "GUARANTEE: unambiguous MODULO the implementer's choices ({}): for fixed\n    inputs and fixed choices, any two outputs satisfying `_body` are equal.",
                d.choices.iter().map(|(n, _)| format!("`{n}`")).collect::<Vec<_>>().join(", ")
            )
        };
        v.push(Obligation {
            name: format!("{}.unambiguous", d.name),
            doc,
            statement: format!("{}\n      {} -> {} -> {}", forall_nl(&format!("{ins}{} {} {}", sp(&ch_binders), binders(cx, &o1, true), binders(cx, &o2, true))), app(&names(&o1)), app(&names(&o2)), eqs.join(" /\\ ")),
            generated_proof: None,
        });
    }
    // a lemma: it holds, from the relations alone (its own `_pre` is `True`
    // unless a `cfg` keeps one; a dependency's lemma is the dependency's)
    if d.kind == Kind::Lemma && d.dep.is_none() {
        let hyp = if d.pre.is_empty() { String::new() } else { format!("{pre}{} -> ", sp(&in_names)) };
        v.push(Obligation {
            name: format!("{}.holds", d.name),
            doc: "GUARANTEE: the lemma holds: a fact about the specification, proved from the\n    relations alone (a `fn` or `rel` named in it means its relation, never an\n    implementation). It is cited, never assumed: no relation mentions it.".into(),
            statement: format!("{}{hyp}{spec}{}", forall(&ins), sp(&in_names)),
            generated_proof: None,
        });
    }
    for (i, e) in d.ensures.iter().enumerate() {
        v.push(Obligation {
            name: format!("{}.ens_{i}", d.name),
            doc: format!("GUARANTEE: `ensures` clause {i} follows from the relation itself."),
            statement: format!("{}\n      {spec}{}{} -> {e}", forall_nl(&format!("{ins} {}", binders(cx, &d.outputs, true))), sp(&in_names), sp(&out_names)),
            generated_proof: None,
        });
    }
    if !d.wf.is_empty() {
        let items: Vec<String> = d.wf.iter().map(|w| if d.wf.len() == 1 { w.clone() } else { format!("({w})") }).collect();
        v.push(Obligation {
            name: format!("{}.wf", d.name),
            doc: "GUARANTEE: well-formedness and call sites: every partial operation is in\n    its domain and every callee's precondition holds, wherever its side matters.".into(),
            statement: format!("{}\n      {} ->\n      {}", forall_nl(&format!("{ins}{} {}", sp(&ch_binders), binders(cx, &d.outputs, true))), app(&out_names), items.join(" /\\\n      ")),
            generated_proof: None,
        });
    }
    if d.kind == Kind::Func && cx.impl_names.contains_key(&d.name) {
        let impl_name = cx.impl_names[&d.name].clone();
        let fuel = cx.fuel.contains(&d.name);
        let params = binders(cx, &d.impl_params, false);
        let pnames = names(&d.impl_params);
        let in_views: Vec<String> = d.impl_params.iter().map(|(n, t)| view_of(&rocq_ident(n), t, cx.type_names)).collect();
        // the return value, then each `&mut` parameter's final value, `n'`
        let mut outs: Vec<(String, RType)> = Vec::new();
        if let Some((n, t)) = d.outputs.iter().find(|(n, _)| !d.impl_params.iter().any(|(p, _)| p == n)) {
            outs.push((rocq_ident(n), t.clone()));
        }
        for (n, t) in &d.impl_params {
            if d.outputs.iter().any(|(on, _)| on == n) {
                outs.push((format!("{n}'"), t.clone()));
            }
        }
        let out_views: Vec<String> = outs.iter().map(|(n, t)| view_of(n, t, cx.type_names)).collect();
        let out_binders: Vec<String> = outs.iter().map(|(n, t)| format!("({n} : {})", rocq_type(t, cx.type_names))).collect();
        let tuple = match outs.len() {
            0 => "tt".to_string(),
            1 => outs[0].0.clone(),
            _ => format!("({})", outs.iter().map(|(n, _)| n.as_str()).collect::<Vec<_>>().join(", ")),
        };
        let call = format!("{impl_name}{}{}", if fuel { " djinn_fuel" } else { "" }, sp(&pnames));
        let pre_app = format!("{pre}{}", sp(&in_views.join(" ")));
        let mut ex_binders = out_binders.clone();
        if fuel {
            ex_binders.insert(0, "(djinn_fuel : nat)".into());
        }
        let exists = |bs: &[String]| if bs.is_empty() { String::new() } else { format!("exists {}, ", bs.join(" ")) };
        let spec_app = format!("{spec}{}{}", sp(&in_views.join(" ")), sp(&out_views.join(" ")));
        v.push(Obligation {
            name: format!("{}.impl_correct", d.name),
            doc: "GUARANTEE: the implementation meets the relation, TERMINATES and NEVER\n    PANICS on the precondition domain: Aeneas's model returns `Ok` (with\n    enough fuel, for a model that loops), never `Fail_`.".into(),
            statement: format!("{}{pre_app} ->\n      {}{call} = Ok {tuple} /\\ {spec_app}", forall(&params), exists(&ex_binders)),
            generated_proof: None,
        });
        // existence, derived: the outputs `impl_correct` gives
        if !outs.is_empty() {
            let ex_names: Vec<String> = outs.iter().map(|(n, _)| n.clone()).collect();
            let mut pat = "[_ h_post']".to_string();
            for n in ex_names.iter().rev() {
                pat = format!("[{n} {pat}]");
            }
            if fuel {
                pat = format!("[djinn_fuel {pat}]");
            }
            v.push(Obligation {
                name: format!("{}.exists", d.name),
                doc: "Existence for a func is derived mechanically from `impl_correct`\n    (the generator writes this proof; the implementer owes nothing).".into(),
                statement: format!("{}{pre_app} ->\n      {}{spec_app}", forall(&params), exists(&out_binders)),
                generated_proof: Some(format!("Proof.\n  intros{} h_pre'.\n  destruct (@@IMPL_CORRECT@@{} h_pre') as {pat}.\n  exists {}. exact h_post'.\nQed.", sp(&pnames), sp(&pnames), ex_names.join(", "))),
            });
        }
    } else if d.total {
        v.push(Obligation {
            name: format!("{}.exists", d.name),
            doc: "GUARANTEE: realizability: for every input satisfying the preconditions,\n    at least one output satisfies the relation.".into(),
            statement: format!("{}{pre}{} -> exists {}, {spec}{}{}", forall(&ins), sp(&in_names), binders(cx, &d.outputs, true), sp(&in_names), sp(&out_names)),
            generated_proof: None,
        });
    }
    v
}

/// `Statements.v`: every obligation's statement, elaborated without the
/// implementer's `Proofs.v`.
pub fn statements_v(cx: &RocqCx, decls: &[Lowered]) -> String {
    let mut s = String::new();
    s.push_str("(** Statements.v — generated by `cargo djinn`. TRUSTED: do not edit.\n");
    s.push_str("    Every obligation, stated without the implementer's `Proofs.v`:\n");
    s.push_str("    `Obligations.v` requires each proof to have exactly this type. *)\n");
    s.push_str(&header_with(cx, true, &format!("Require Import {}.Spec.\n", cx.ns), uses_libs(decls)));
    for d in decls {
        s.push_str(&format!("(** ** {}  ({}{}) *)\n\n", d.name, d.kind.word(), if d.total { ", total" } else { "" }));
        for o in obligations(cx, d) {
            s.push_str(&format!("(** {} *)\nDefinition {} : Prop :=\n  {}.\n\n", o.doc, ob_ident(&o.name), o.statement));
        }
    }
    s
}

/// `Obligations.v`: each obligation, its type pinned to `Statements.X`, its
/// proof `Proofs.X` (or the generator's own).
pub fn obligations_v(cx: &RocqCx, decls: &[Lowered]) -> String {
    let mut s = String::new();
    s.push_str("(** Obligations.v — generated by `cargo djinn`. TRUSTED: do not edit.\n");
    s.push_str("    Each obligation is PINNED by its type, `Statements.X`, and takes its proof\n");
    s.push_str("    from `Proofs.X`: the kernel checks that the proof proves exactly the\n");
    s.push_str("    statement. `Audit.v` then prints each one's assumptions, and `rocqchk`\n");
    s.push_str("    checks the whole library again. *)\n");
    s.push_str(&header(cx, true, &format!("Require Import {0}.Spec.\nRequire {0}.Statements {0}.Proofs.\n", cx.ns)));
    for d in decls {
        s.push_str(&format!("(** ** {} *)\n\n", d.name));
        for o in obligations(cx, d) {
            let id = ob_ident(&o.name);
            match &o.generated_proof {
                Some(p) => {
                    let impl_ob = format!("{}_impl_correct", d.name);
                    s.push_str(&format!("Lemma {id} : {}.Statements.{id}.\n{}\n\n", cx.ns, p.replace("@@IMPL_CORRECT@@", &impl_ob)));
                }
                None => s.push_str(&format!("Definition {id} : {0}.Statements.{id} := {0}.Proofs.{id}.\n\n", cx.ns)),
            }
        }
    }
    s
}

/// The skeleton's text for one obligation: an `Admitted` theorem.
pub fn stub_text(cx: &RocqCx, o: &Obligation) -> String {
    let id = ob_ident(&o.name);
    format!("Theorem {id} : {}.Statements.{id}.\nProof.\n  unfold {}.Statements.{id}.\nAdmitted.\n\n", cx.ns, cx.ns)
}

/// `Proofs.v`: the implementer's file, written once.
pub fn proofs_skeleton(cx: &RocqCx, decls: &[Lowered]) -> String {
    let mut s = String::new();
    s.push_str("(** Proofs.v — the implementer's file. Written once by `cargo djinn`, never\n");
    s.push_str("    overwritten. Replace every `Admitted` with a proof; add any helper lemmas\n");
    s.push_str("    you need (loop invariants, bridging lemmas) here or in `Proofs/`.\n");
    s.push_str("    `Vocab.v` has lemmas for the Aeneas model: `scalar_ext`, `to_Z_bounds`,\n");
    s.push_str("    `scalar_add_ok` and kin, and the tactic `zify_cmp`. *)\n");
    // the model, which `verify` writes before it compiles this file: `Funs`
    // (which includes `Types`) once there is a `fn`, `Types` for user types
    let model = if decls.iter().any(|d| d.kind == Kind::Func) {
        format!("Require Import {0}.{1}_Funs.\nImport {1}_Funs.\n", cx.ns, cx.code)
    } else if decls.iter().any(|d| !d.named_types.is_empty()) {
        format!("Require Import {0}.{1}_Types.\nImport {1}_Types.\n", cx.ns, cx.code)
    } else {
        String::new()
    };
    s.push_str("From Stdlib Require Import ZArith List Lia.\n");
    s.push_str(&format!("Require Import {0}.Primitives.\nImport Primitives.\nRequire Import {0}.Vocab.\n{model}Require Import {0}.Spec.\nRequire {0}.Statements.\n", cx.ns));
    for r in cx.requires {
        s.push_str(r);
        s.push('\n');
    }
    s.push_str("Import ListNotations.\nLocal Open Scope Z_scope.\nLocal Open Scope Primitives_scope.\n\n");
    for d in decls {
        s.push_str(&format!("(** ** {} *)\n\n", d.name));
        for o in obligations(cx, d) {
            if o.generated_proof.is_none() {
                s.push_str(&stub_text(cx, &o));
            }
        }
    }
    s
}

/// The obligations' names, in the order `Audit.v` reports them.
pub fn audit_names(cx: &RocqCx, decls: &[Lowered]) -> Vec<String> {
    decls.iter().flat_map(|d| obligations(cx, d)).map(|o| o.name).collect()
}

/// `Audit.v`: per obligation a line `djinn-audit <name>`, then what
/// `Print Assumptions` says of it ("Closed under the global context", or
/// `Axioms:` and their names).
pub fn audit_v(cx: &RocqCx, decls: &[Lowered]) -> String {
    let mut s = String::new();
    s.push_str("(** Audit.v — generated by `cargo djinn`; compiled after `Obligations.v`. *)\n");
    s.push_str(&format!("Require {}.Obligations.\n\n", cx.ns));
    for n in audit_names(cx, decls) {
        s.push_str(&format!("Goal True. idtac \"djinn-audit {n}\". Abort.\nPrint Assumptions {}.Obligations.{}.\n", cx.ns, ob_ident(&n)));
    }
    s.push_str("Goal True. idtac \"djinn-audit end\". Abort.\n");
    s
}

/// What `Audit.v` printed, per obligation: the assumptions (as printed).
pub fn parse_audit(out: &str) -> Vec<(String, Vec<String>)> {
    let mut v: Vec<(String, Vec<String>)> = Vec::new();
    let mut cur: Option<(String, Vec<String>)> = None;
    for line in out.lines() {
        if let Some(n) = line.strip_prefix("djinn-audit ") {
            if let Some(c) = cur.take() {
                v.push(c);
            }
            if n.trim() != "end" {
                cur = Some((n.trim().to_string(), Vec::new()));
            }
            continue;
        }
        // an assumption: `name : type` at the start of a line (its type may
        // continue on the lines below, indented)
        if let Some(c) = cur.as_mut() {
            if !line.starts_with(' ') && !line.starts_with("Axioms:") && !line.starts_with("Closed under") {
                if let Some((name, _)) = line.split_once(" : ") {
                    if !name.contains(' ') && !name.is_empty() {
                        c.1.push(name.to_string());
                    }
                }
            }
        }
    }
    if let Some(c) = cur.take() {
        v.push(c);
    }
    v
}

#[cfg(test)]
mod tests {
    use super::*;

    const CLAMP: &str = r#"use djinn::djinn;
djinn! {
    #[requires(lo <= hi)]
    pub fn clamp(x: i32, lo: i32, hi: i32) -> r: i32 {
        lo <= r <= hi;
        x < lo => r == lo;
        x > hi => r == hi;
        lo <= x <= hi => r == x;
    }
    pub fn count_negative(v: &[i32]) -> r: usize {
        r == v.iter().filter(|y| y < 0).count();
    }
    pub fn min(a: i32, b: i32) -> r: i32 { r <= a; r <= b; r == a || r == b; }
    pub fn max(a: i32, b: i32) -> r: i32 { r >= a; r >= b; r == a || r == b; }
}
"#;

    #[test]
    fn defaults_in_dependency_order_through_mutual_recursion() {
        // entered at `E`, the walk finishes `P` (whose default needs `E`'s)
        // first; and `E`'s first variant without `E` itself, `Node`, needs
        // `P`'s default, so `E` takes `Leaf`
        let src = "pub enum E { Node(Box<P>), Leaf }\npub struct P { pub e: Box<E>, pub l: L }\npub enum L { Cons(Box<P>, Box<L>), Nil }\ndjinn! { pub rel f(e: E) -> r: int { r == 0; } }";
        let prog = crate::parse_program(src).unwrap();
        let names = TypeNames::new();
        let lowered = lower_program(&prog, &names).unwrap();
        let none = HashMap::new();
        let fuel = HashSet::new();
        let cx = RocqCx { ns: "T", code: "T", impl_names: &none, fuel: &fuel, type_names: &names, has_types: true, has_funs: false, types: &prog.types, requires: &[] };
        let spec = spec_v(&cx, &lowered);
        let at = |n: &str| spec.find(&format!("Instance djinn_default_{n}_t ")).unwrap_or_else(|| panic!("{n}: {spec}"));
        assert!(at("E") < at("P") && at("L") < at("P"), "{spec}");
        assert!(spec.contains(":= E_Leaf."), "{spec}");
        assert!(spec.contains(":= L_Nil."), "{spec}");
        // without a cycle, the choice and the order are as before
        let src = "pub enum S { Dot, Sq(u8) }\npub struct Q { pub s: S }\ndjinn! { pub rel f(q: Q) -> r: int { r == 0; } }";
        let prog = crate::parse_program(src).unwrap();
        let lowered = lower_program(&prog, &names).unwrap();
        let cx = RocqCx { types: &prog.types, ..cx };
        let spec = spec_v(&cx, &lowered);
        assert!(spec.find("djinn_default_S_t").unwrap() < spec.find("djinn_default_Q_t").unwrap(), "{spec}");
        assert!(spec.contains(":= S_Dot."), "{spec}");
    }

    /// The clamp example's files, for a look (`DJINN_ROCQ_DUMP=dir`).
    #[test]
    fn clamp_files() {
        let prog = crate::parse_program(CLAMP).unwrap();
        let names = TypeNames::new();
        let lowered = lower_program(&prog, &names).unwrap();
        let impl_names: HashMap<String, String> = ["clamp", "count_negative", "min", "max"].iter().map(|n| (n.to_string(), format!("spec_{n}"))).collect();
        let fuel: HashSet<String> = ["count_negative".to_string()].into_iter().collect();
        let cx = RocqCx { ns: "ClampDemo", code: "Clamp", impl_names: &impl_names, fuel: &fuel, type_names: &names, has_types: true, has_funs: true, types: &prog.types, requires: &[] };
        let spec = spec_v(&cx, &lowered);
        assert!(spec.contains("Definition clamp_spec (x : i32) (lo : i32) (hi : i32) (r : i32) : Prop"), "{spec}");
        let st = statements_v(&cx, &lowered);
        assert!(st.contains("exists (djinn_fuel : nat) (r : usize), spec_count_negative djinn_fuel v = Ok r"), "{st}");
        if let Ok(dir) = std::env::var("DJINN_ROCQ_DUMP") {
            std::fs::write(format!("{dir}/Spec.v"), spec).unwrap();
            std::fs::write(format!("{dir}/Statements.v"), st).unwrap();
            std::fs::write(format!("{dir}/Obligations.v"), obligations_v(&cx, &lowered)).unwrap();
            std::fs::write(format!("{dir}/Proofs.skel.v"), proofs_skeleton(&cx, &lowered)).unwrap();
            std::fs::write(format!("{dir}/Audit.v"), audit_v(&cx, &lowered)).unwrap();
        }
    }

    #[test]
    fn abstract_rels_and_assumptions() {
        let src = "djinn! {\n    #[open]\n    pub rel ext(x: int, y: int);\n    #[assume]\n    pub rel ext_det() { for x: int, y: int, z: int { ext(x, y) && ext(x, z) => y == z; } }\n    pub rel call(x: int) -> r: int { ext(x, r); }\n}";
        let prog = crate::parse_program(src).unwrap();
        let names = TypeNames::new();
        let lowered = lower_program(&prog, &names).unwrap();
        let impl_names = HashMap::new();
        let fuel = HashSet::new();
        let cx = RocqCx { ns: "R", code: "R", impl_names: &impl_names, fuel: &fuel, type_names: &names, has_types: false, has_funs: false, types: &prog.types, requires: &[] };
        let spec = spec_v(&cx, &lowered);
        assert!(spec.contains("Parameter ext_spec : Z -> Z -> Prop."), "{spec}");
        assert!(spec.contains("Definition ext_det_spec_of (ext_spec : Z -> Z -> Prop) : Prop :="), "{spec}");
        assert!(spec.contains("Axiom ext_det_holds : ext_det_spec."), "{spec}");
        let obs: Vec<Obligation> = lowered.iter().flat_map(|d| obligations(&cx, d)).collect();
        let c = obs.iter().find(|o| o.name == "ext_det.consistent").unwrap();
        assert_eq!(c.statement, "exists (ext_spec : Z -> Z -> Prop), ext_det_spec_of ext_spec");
        assert_eq!(c.doc, "GUARANTEE: the assumption is consistent: some instance of the open rels it\n    speaks of satisfies it, so assuming it proves nothing false.");
        // assumptions sharing open rels: one obligation over all of them
        let joint = "djinn! {\n    #[open]\n    pub rel ext(x: int, y: int);\n    #[open]\n    pub rel other(x: int);\n    #[assume]\n    pub rel a() { ext(0, 0); }\n    #[assume]\n    pub rel b() { !ext(0, 0); other(1); }\n    #[assume]\n    pub rel c() { other(2); }\n    #[assume]\n    pub rel d() { 1 + 1 == 2; }\n}";
        let jl = lower_program(&crate::parse_program(joint).unwrap(), &names).unwrap();
        let obs: Vec<Obligation> = jl.iter().flat_map(|d| obligations(&cx, d)).collect();
        assert_eq!(obs.iter().map(|o| o.name.as_str()).collect::<Vec<_>>(), ["a.consistent", "d.consistent"]);
        assert_eq!(obs[0].statement, "exists (ext_spec : Z -> Z -> Prop) (other_spec : Z -> Prop),\n      a_spec_of ext_spec /\\\n      b_spec_of ext_spec other_spec /\\\n      c_spec_of other_spec");
        assert!(obs[0].doc.contains("consistent together: `a`, `b`, `c`."), "{}", obs[0].doc);
        assert_eq!(obs[1].statement, "d_spec_of");
        // an assumption must name its open rels itself
        let bad = "djinn! {\n    #[open]\n    pub rel ext(x: int, y: int);\n    pub rel via(x: int) { ext(x, x); }\n    #[assume]\n    pub rel a() { via(0); }\n}";
        let e = lower_program(&crate::parse_program(bad).unwrap(), &names).unwrap_err();
        assert!(e.msg.contains("name the open rels in the assumption itself"), "{}", e.msg);
        if let Ok(dir) = std::env::var("DJINN_ROCQ_DUMP") {
            std::fs::write(format!("{dir}/Spec.v"), spec).unwrap();
        }
    }

    #[test]
    fn ghost_types_and_total_maps() {
        let src = "#[djinn::ghost]\npub enum Val { Vundef, Vint(i32), Vptr(int, u64) }\n#[djinn::ghost]\npub struct Mem { pub contents: TotalMap<int, TotalMap<int, Val>>, pub next: int }\n#[djinn::ghost]\npub enum Cont { Kstop, Kseq(u8, Box<Cont>), Kcall(Frame, Box<Cont>) }\n#[djinn::ghost]\npub struct Frame { pub temps: TotalMap<u64, Option<Val>>, pub k: Box<Cont>, pub trace: Vec<Val> }\ndjinn! {\n    pub rel store(m: &Mem, b: int, o: int, v: &Val) -> r: Mem { r == Mem { contents: m.contents.set(b, m.contents[b].set(o, *v)), ..*m }; }\n    pub rel load(m: &Mem, b: int, o: int) -> r: Val { r == m.contents[b][o]; }\n    pub rel empty() -> r: Mem { r == Mem { contents: TotalMap::constant(TotalMap::constant(Val::Vundef)), next: 1 }; }\n    pub rel tr(f: &Frame) -> r: Vec<Val> { r == [f.trace.clone(), vec![Val::Vundef], vec![]].concat(); }\n    pub rel push(f: &Frame) -> r: Cont { r == Cont::Kcall(f.clone(), Box::new(Cont::Kstop)); }\n    pub rel temp(f: &Frame, x: u64) -> r: Option<Val> { r == f.temps[x]; }\n    pub rel first_int(f: &Frame) -> r: int { match f.trace[0] { Val::Vptr(b, _) => { r == b; } _ => { r == 0; } } }\n}";
        let prog = crate::parse_program(src).unwrap();
        let names = TypeNames::new();
        let lowered = lower_program(&prog, &names).unwrap();
        let impl_names = HashMap::new();
        let fuel = HashSet::new();
        let cx = RocqCx { ns: "R", code: "R", impl_names: &impl_names, fuel: &fuel, type_names: &names, has_types: false, has_funs: false, types: &prog.types, requires: &[] };
        let spec = spec_v(&cx, &lowered);
        assert!(spec.contains("Inductive Cont_t : Type :="), "{spec}");
        assert!(spec.contains("with Frame_t : Type :="), "{spec}");
        assert!(spec.contains("Record Mem_t : Type := mkMem_t { mem_contents : (Z -> (Z -> Val_t)); mem_next : Z }."), "{spec}");
        assert!(spec.contains("(djinn_upd (mem_contents m) b (djinn_upd ((mem_contents m) b) o v))"), "{spec}");
        assert!(spec.contains("((frame_trace f) ++ ([Val_Vundef]) ++ ([]))"), "{spec}");
        assert!(spec.contains("(Cont_Kcall f Cont_Kstop)"), "{spec}");
        if let Ok(dir) = std::env::var("DJINN_ROCQ_DUMP") {
            std::fs::write(format!("{dir}/Spec.v"), spec).unwrap();
        }
    }

    #[test]
    fn recursive_groups_are_inductives() {
        let src = "djinn! {\n    #[inductive] pub rel even(n: int) -> b: bool { if n == 0 { b == true; } else { b == odd(n - 1); } }\n    #[inductive] pub rel odd(n: int) -> b: bool { if n == 0 { b == false; } else { b == even(n - 1); } }\n    #[inductive] pub rel sum(l: &[i32]) -> r: int { if l.len() == 0 { r == 0; } else { r == l[0] + sum(&l[1..]); } }\n    pub rel uses(n: int) -> b: bool { b == even(n); }\n}";
        let prog = crate::parse_program(src).unwrap();
        let names = TypeNames::new();
        let lowered = lower_program(&prog, &names).unwrap();
        let groups: Vec<(String, Vec<String>)> = lowered.iter().map(|l| (l.name.clone(), l.rec_group.clone())).collect();
        assert!(groups.contains(&("even".into(), vec!["even".into(), "odd".into()])), "{groups:?}");
        assert!(groups.contains(&("sum".into(), vec!["sum".into()])), "{groups:?}");
        assert!(groups.contains(&("uses".into(), vec![])), "{groups:?}");
        let impl_names = HashMap::new();
        let fuel = HashSet::new();
        let cx = RocqCx { ns: "R", code: "R", impl_names: &impl_names, fuel: &fuel, type_names: &names, has_types: false, has_funs: false, types: &prog.types, requires: &[] };
        let spec = spec_v(&cx, &lowered);
        assert_eq!(spec.matches("Inductive ").count(), 2, "{spec}");
        assert!(spec.contains("with "), "{spec}");
        assert!(spec.contains("| sum_spec_intro : forall (l : list i32) (r : Z),"), "{spec}");
        // `uses` comes after the group it calls
        assert!(spec.find("Inductive even_spec").or(spec.find("Inductive odd_spec")).unwrap() < spec.find("Definition uses_spec").unwrap(), "{spec}");
        if let Ok(dir) = std::env::var("DJINN_ROCQ_DUMP") {
            std::fs::write(format!("{dir}/Spec.v"), spec).unwrap();
        }
    }
}
