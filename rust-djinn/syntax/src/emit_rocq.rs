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
pub const TRUSTED_MODULES: &[&str] = &["Primitives", "Vocab", "Spec", "Statements", "Obligations", "Audit"];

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

fn header(cx: &RocqCx, funs: bool, extra: &str) -> String {
    let mut s = String::new();
    s.push_str("From Stdlib Require Import ZArith List.\n");
    s.push_str(&format!("Require Import {0}.Primitives.\nImport Primitives.\nRequire Import {0}.Vocab.\n", cx.ns));
    if funs && cx.has_funs {
        s.push_str(&format!("Require Import {0}.{1}_Funs.\nImport {1}_Funs.\n", cx.ns, cx.code));
    } else if cx.has_types {
        s.push_str(&format!("Require Import {0}.{1}_Types.\nImport {1}_Types.\n", cx.ns, cx.code));
    }
    s.push_str(extra);
    s.push_str("Import ListNotations.\nLocal Open Scope Z_scope.\n\n");
    s
}

/// A default of the user type `n` (for `djinn_at` on a list of it): the
/// record of its fields' defaults, or the first variant that does not hold
/// the type itself.
fn default_instance(cx: &RocqCx, n: &str) -> Option<String> {
    let ty = rocq_type_name(n, cx.type_names);
    let val = if let Some(s) = cx.types.structs.get(n) {
        let fields = s.fields.iter().map(|_| "djinn_default").collect::<Vec<_>>();
        format!("{}{}", rocq_mk(n, cx.type_names), sp(&fields.join(" ")))
    } else if let Some(e) = cx.types.enums.get(n) {
        let mentions = |t: &RType| -> bool {
            fn m(t: &RType, n: &str) -> bool {
                match t {
                    RType::Named(x) => x == n,
                    RType::Seq(e, _) | RType::Option(e) => m(e, n),
                    RType::Result(a, b) | RType::Map(a, b) => m(a, n) || m(b, n),
                    _ => false,
                }
            }
            m(t, n)
        };
        let v = e.variants.iter().find(|v| !v.fields.iter().any(|(_, t)| mentions(t)))?;
        let fields = v.fields.iter().map(|_| "djinn_default").collect::<Vec<_>>();
        format!("{}{}", rocq_ctor(n, &v.name, cx.type_names), sp(&fields.join(" ")))
    } else {
        return None;
    };
    Some(format!("#[global] Instance djinn_default_{ty} : Djinn_default {ty} := {val}.\n"))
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
    s.push_str(&header(cx, ambient, ""));
    // `djinn_at` on a list of a user type needs a default; Aeneas defines none
    let mut named: Vec<String> = Vec::new();
    for d in decls {
        for n in &d.named_types {
            if !named.contains(n) {
                named.push(n.clone());
            }
        }
    }
    if cx.has_types {
        let mut any = false;
        for n in &named {
            if let Some(i) = default_instance(cx, n) {
                s.push_str(&i);
                any = true;
            }
        }
        if any {
            s.push('\n');
        }
    }
    for d in decls {
        s.push_str(&format!("(** ** {} {} *)\n\n", d.kind.word(), d.name));
        s.push_str(&format!("Definition {}_pre{} : Prop :=\n  {}.\n\n", d.name, sp(&binders(cx, &d.inputs, true)), conj_lines(&d.pre)));
        let pre_app = format!("{}_pre{}", d.name, sp(&names(&d.inputs)));
        let mut all = vec![pre_app];
        all.extend(d.spec.iter().cloned());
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
    s.push_str(&header(cx, true, &format!("Require Import {}.Spec.\n", cx.ns)));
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

    /// The clamp example's files, for a look (`DJINN_ROCQ_DUMP=dir`).
    #[test]
    fn clamp_files() {
        let prog = crate::parse_program(CLAMP).unwrap();
        let names = TypeNames::new();
        let lowered = lower_program(&prog, &names).unwrap();
        let impl_names: HashMap<String, String> = ["clamp", "count_negative", "min", "max"].iter().map(|n| (n.to_string(), format!("spec_{n}"))).collect();
        let fuel: HashSet<String> = ["count_negative".to_string()].into_iter().collect();
        let cx = RocqCx { ns: "ClampDemo", code: "Clamp", impl_names: &impl_names, fuel: &fuel, type_names: &names, has_types: true, has_funs: true, types: &prog.types };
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
}
