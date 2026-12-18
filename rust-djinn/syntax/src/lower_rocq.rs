//! Lowering declarations to Rocq propositions: the Rocq backend's fork of
//! `lower.rs`, which lowers to Lean.
//!
//! The reading of the specification language is the same as `lower.rs`'s, written in
//! Rocq over the model Aeneas's `-backend coq` gives the implementation (`Primitives.v`,
//! which djinn ships):
//!
//! - A machine integer is an Aeneas `scalar` (a `Z` with its bounds), read through
//!   `to_Z`. A mathematical integer is a `Z`. `/` and `%` are Euclidean, as in the
//!   other backends (`djinn_div`, `djinn_mod` in `Vocab.v`).
//! - A sequence (a slice, `Vec` or array) is viewed as the `list` of its elements
//!   (`slice_to_list`, `alloc_vec_Vec_to_list`, `array_to_list`). The elements stay
//!   Aeneas values, as in Lean.
//! - A user type is the inductive Aeneas generates. Its constructors, fields and
//!   type are named from what Aeneas wrote (`names`, filled in by `cargo djinn` from
//!   the `.v` files), or by Aeneas's naming rule when `names` says nothing (the unit
//!   tests).
//!
//! The Rocq backend refuses some of the language for now, with a message at the
//! construct: `char`, `String`/`&str`, `HashMap`, bit counts and rotations, array
//! constants (tables), array lengths that are not literals, and recursive
//! declarations (`#[decreases]`). Loops and recursion in the *implementation* are
//! fine: Aeneas gives them fuel.

use crate::ast::*;
use crate::lower::{is_atom, undeclared_call, Cx, DeclInfo, Lowered, WfItem};
use crate::types::{needs_view, rust_type, TypeNames};
use std::collections::HashMap;

pub use crate::lower::decl_info;

// ------------------------------------------------------------------ naming

/// Identifiers that a Rust name may be but a Rocq binder may not, or that
/// would shadow a definition the generated text refers to unqualified.
const ROCQ_RESERVED: &[&str] = &[
    // keywords of Gallina and the vernacular that are not Rust keywords
    "at", "by", "cofix", "end", "exists", "exists2", "fix", "forall", "fun", "is", "then", "using", "with", "Prop", "Set", "SProp", "Type", "IF",
    // what the generated text names unqualified
    "to_Z", "Z", "nat", "bool", "list", "option", "unit", "tt", "prod", "fst", "snd", "Some", "None", "Ok", "Fail_", "True", "False", "slice", "array", "result", "scalar",
    "i8", "i16", "i32", "i64", "i128", "isize", "u8", "u16", "u32", "u64", "u128", "usize", "slice_to_list", "array_to_list", "alloc_vec_Vec", "alloc_vec_Vec_to_list", "option_map",
];

/// The Rocq form of a source name: primed when it is reserved (Rust names
/// never contain `'`, so a primed name is none of the source's).
pub fn rocq_ident(n: &str) -> String {
    if ROCQ_RESERVED.contains(&n) || n.starts_with("djinn_") {
        format!("{n}'")
    } else {
        n.to_string()
    }
}

/// The Rocq name of a declaration: a dependency's `ukanren::appendo` is
/// `ukanren__appendo` (`Spec.v` is flat).
pub fn rocq_decl(name: &str) -> String {
    name.replace("::", "__")
}

/// The Rocq name of the user type `n`, as Aeneas wrote it.
pub fn rocq_type_name(n: &str, names: &TypeNames) -> String {
    names.get(n).cloned().unwrap_or_else(|| format!("{n}_t"))
}

/// The constructor of `Enum::Variant`, as Aeneas wrote it.
pub fn rocq_ctor(e: &str, v: &str, names: &TypeNames) -> String {
    names.get(&format!("ctor:{e}::{v}")).cloned().unwrap_or_else(|| format!("{e}_{v}"))
}

/// The field projection of `Struct::f`, as Aeneas wrote it.
pub fn rocq_field(s: &str, f: &str, names: &TypeNames) -> String {
    names.get(&format!("field:{s}::{f}")).cloned().unwrap_or_else(|| {
        let mut c = s.chars();
        let low = c.next().map(|h| h.to_lowercase().collect::<String>() + c.as_str()).unwrap_or_default();
        format!("{low}_{f}")
    })
}

/// The record constructor of the struct `s`, as Aeneas wrote it.
pub fn rocq_mk(s: &str, names: &TypeNames) -> String {
    names.get(&format!("mk:{s}")).cloned().unwrap_or_else(|| format!("mk{}", rocq_type_name(s, names)))
}

/// `Result`'s type and constructors: Aeneas defines them in the crate's
/// `Types` file (`core_result_Result_t`).
fn result_ty(names: &TypeNames) -> String {
    names.get("Result").cloned().unwrap_or_else(|| "core_result_Result_t".into())
}
pub fn result_ctor(v: &str, names: &TypeNames) -> String {
    names.get(&format!("ctor:Result::{v}")).cloned().unwrap_or_else(|| format!("Core_result_Result_{v}"))
}

pub(crate) fn rparen(s: String) -> String {
    if is_atom(&s) {
        s
    } else {
        format!("({s})")
    }
}

/// `i32`, `usize`: the Aeneas name of a machine integer type.
pub fn int_ty(signed: bool, bits: u32) -> String {
    format!("{}{}", if signed { "i" } else { "u" }, if bits == 0 { "size".to_string() } else { bits.to_string() })
}

/// The Aeneas (Rocq) type of a Rust type.
pub fn rocq_type(t: &RType, names: &TypeNames) -> String {
    match t {
        RType::Int { signed, bits } => int_ty(*signed, *bits),
        RType::Bool => "bool".into(),
        RType::MathInt => "Z".into(),
        RType::Stream(e) => format!("nat -> {}", rparen(rocq_type(e, names))),
        RType::Fun(k, v) => format!("{} -> {}", rparen(rocq_view_type(k, names)), rparen(rocq_view_type(v, names))),
        RType::Unit => "unit".into(),
        RType::Char => "char".into(),
        RType::Seq(e, k) => match k {
            SeqKind::Slice => format!("slice {}", rparen(rocq_type(e, names))),
            SeqKind::Vec => format!("alloc_vec_Vec {}", rparen(rocq_type(e, names))),
            SeqKind::Array(n) => format!("array {} {}%usize", rparen(rocq_type(e, names)), n.trim().replace('_', "")),
            SeqKind::Str | SeqKind::String => "str".into(),
        },
        RType::Map(..) => "unit".into(),
        RType::Option(e) => format!("option {}", rparen(rocq_type(e, names))),
        RType::Result(a, b) => format!("{} {} {}", result_ty(names), rparen(rocq_type(a, names)), rparen(rocq_type(b, names))),
        RType::Named(n) => rocq_type_name(n, names),
    }
}

/// The type of a value's view in the specification: a sequence is the
/// `list` of its elements (themselves Aeneas values, viewed when they are
/// sequences), anything else its Aeneas type.
pub fn rocq_view_type(t: &RType, names: &TypeNames) -> String {
    match t {
        RType::Seq(e, _) => format!("list {}", rparen(rocq_view_type(e, names))),
        RType::Stream(e) => format!("(nat -> {})", rocq_view_type(e, names)),
        RType::Fun(k, v) => format!("({} -> {})", rparen(rocq_view_type(k, names)), rocq_view_type(v, names)),
        RType::Option(e) => format!("option {}", rparen(rocq_view_type(e, names))),
        RType::Result(a, b) => format!("{} {} {}", result_ty(names), rparen(rocq_view_type(a, names)), rparen(rocq_view_type(b, names))),
        _ => rocq_type(t, names),
    }
}

/// The list a sequence value (an Aeneas value) holds.
pub fn seq_to_list(term: &str, k: &SeqKind) -> String {
    let f = match k {
        SeqKind::Vec => "alloc_vec_Vec_to_list",
        SeqKind::Array(_) => "array_to_list",
        _ => "slice_to_list",
    };
    format!("({f} {})", rparen(term.to_string()))
}

/// The view of an Aeneas value `term` of type `t`.
pub fn rocq_view_term(term: &str, t: &RType, names: &TypeNames) -> String {
    match t {
        RType::Seq(e, k) if needs_view(e) => format!("(List.map (fun y => {}) {})", rocq_view_term("y", e, names), seq_to_list(term, k)),
        RType::Seq(_, k) => seq_to_list(term, k),
        RType::Option(e) if needs_view(e) => format!("(option_map (fun y => {}) {})", rocq_view_term("y", e, names), rparen(term.to_string())),
        RType::Result(a, b) if needs_view(a) || needs_view(b) => format!(
            "(match {term} with | {ok} y => {ok} {} | {err} y => {err} {} end)",
            rparen(rocq_view_term("y", a, names)),
            rparen(rocq_view_term("y", b, names)),
            ok = result_ctor("Ok", names),
            err = result_ctor("Err", names),
        ),
        _ => term.to_string(),
    }
}

/// Refuse what the Rocq backend does not translate yet, for a type the
/// declaration mentions (and the types inside it).
pub fn check_type(t: &RType, types: &TypeDefs, seen: &mut Vec<String>, span: proc_macro2::Span) -> Result<()> {
    let no = |what: &str| Err(Error::new(span, format!("{what} is not supported by the Rocq backend yet (docs/ROCQ.md lists what it covers); use the Lean backend for this specification")));
    match t {
        RType::Char => no("`char`"),
        RType::Seq(_, SeqKind::String | SeqKind::Str) => no("`String` / `&str`"),
        RType::Map(..) => no("`HashMap`"),
        RType::Seq(e, k) => {
            if let SeqKind::Array(n) = k {
                if !n.trim().chars().all(|c| c.is_ascii_digit() || c == '_') {
                    return Err(Error::new(span, format!("array length `{n}`: the Rocq backend needs a literal length for now")));
                }
            }
            check_type(e, types, seen, span)
        }
        RType::Option(e) | RType::Stream(e) => check_type(e, types, seen, span),
        RType::Result(a, b) | RType::Fun(a, b) => {
            check_type(a, types, seen, span)?;
            check_type(b, types, seen, span)
        }
        RType::Named(n) => {
            if seen.contains(n) {
                return Ok(());
            }
            seen.push(n.clone());
            if let Some(s) = types.structs.get(n) {
                for (_, ft) in &s.fields {
                    check_type(ft, types, seen, span)?;
                }
            }
            if let Some(e) = types.enums.get(n) {
                for v in &e.variants {
                    for (_, ft) in &v.fields {
                        check_type(ft, types, seen, span)?;
                    }
                }
            }
            Ok(())
        }
        _ => Ok(()),
    }
}

fn out_abstract(abstract_names: &[(String, String)], n: &str) -> bool {
    abstract_names.iter().any(|(a, _)| a == &format!("{n}_spec"))
}

/// The text of the context `c` around `p`, in Rocq.
pub fn around(c: &Cx, p: &str) -> String {
    match c {
        Cx::Forall(x, t) => format!("(forall {x} : {t}, {p})"),
        Cx::ForallRange(i, lo, hi) => format!("(forall {i} : Z, {lo} <= {i} -> {i} < {hi} -> {p})"),
        Cx::Guard(g) => format!("({g} -> {p})"),
        Cx::MatchArm(s, pat, prev, nvariants) => {
            // the item holds in this arm only: the earlier arms are vacuous,
            // and so is the rest unless this arm is the `_` (Rocq, like Lean,
            // rejects a redundant clause)
            let before: String = prev.iter().map(|q| format!("| {q} => True ")).collect();
            if pat == "_" {
                format!("(match {s} with {before}| _ => {p} end)")
            } else if prev.len() + 1 < *nvariants {
                format!("(match {s} with {before}| {pat} => {p} | _ => True end)")
            } else {
                format!("(match {s} with {before}| {pat} => {p} end)")
            }
        }
    }
}

/// A well-formedness item, in Rocq.
pub fn render(w: &WfItem) -> String {
    w.cx.iter().rev().fold(w.item.clone(), |p, c| around(c, &p))
}

/// The lowering environment of one declaration.
pub(crate) struct L<'a> {
    pub(crate) decls: &'a HashMap<String, DeclInfo>,
    pub(crate) types: &'a TypeDefs,
    pub(crate) names: &'a TypeNames,
    /// variable -> (Rocq term, type)
    pub(crate) env: HashMap<String, (String, SType)>,
    /// `v` -> `v_old` while lowering `requires`.
    pub(crate) pre_scope: bool,
    pub(crate) muts: Vec<String>,
    pub(crate) cx: Vec<Cx>,
    pub(crate) guards: Vec<String>,
    pub(crate) wf: Vec<WfItem>,
    pub(crate) fresh: usize,
    /// The inputs as the arguments of every choice function: names, and
    /// view types.
    pub(crate) input_names: Vec<String>,
    pub(crate) input_tys: Vec<String>,
    /// The `for` variables in scope: Rocq name and type. A choice made under
    /// them is a function of them (and of the inputs). `some` and `match`
    /// binders are determined by the rest: a choice depending on them would
    /// be circular, and unambiguous for no implementation.
    pub(crate) binders: Vec<(String, String)>,
    /// The choices met so far (see `Lowered::choices`).
    pub(crate) choices: Vec<(String, String)>,
    /// The source names bound by `any` in the blocks being lowered, for
    /// unbinding at the end of each block.
    pub(crate) any_scope: Vec<String>,
    pub(crate) uses_types: bool,
    pub(crate) ambient_calls: Vec<String>,
    /// Types met inside the body (`some` and `any` binders, lifted calls'
    /// outputs, pattern fields): their user types need a default too.
    pub(crate) seen_types: Vec<RType>,
    /// Every name of the declaration's source (`Decl::names`): the names the
    /// lowering makes up (`v_call0`, pattern binders `x_0`, …) avoid them.
    pub(crate) user_names: std::collections::HashSet<String>,
    /// The Rocq names of the pattern binders made so far: choices avoid them.
    pub(crate) pattern_names: Vec<String>,
    /// The `_spec` names of the declaration's recursion group (empty unless
    /// it is recursive): a `match` whose arms mention one of them is lowered
    /// without a Rocq `match` (see `match_stmt`).
    pub(crate) rec_specs: Vec<String>,
}

/// `n'`: Rust names never contain `'`, so a primed name is none of the
/// source's.
fn prime(n: &str) -> String {
    format!("{n}'")
}

/// Lower one declaration to Rocq (see `lower::lower`).
pub fn lower(d: &Decl, decls: &HashMap<String, DeclInfo>, types: &TypeDefs) -> Result<Lowered> {
    lower_with(d, decls, types, &TypeNames::new())
}

pub fn lower_with(d: &Decl, decls: &HashMap<String, DeclInfo>, types: &TypeDefs, names: &TypeNames) -> Result<Lowered> {
    lower_in_group(d, decls, types, names, &[])
}

/// `lower_with`, for a declaration of the recursion group `group` (its
/// members' names; empty if it is not recursive).
pub fn lower_in_group(d: &Decl, decls: &HashMap<String, DeclInfo>, types: &TypeDefs, names: &TypeNames, group: &[String]) -> Result<Lowered> {
    // recursion (direct or mutual) is fine: the group becomes an `Inductive`
    // (`emit_rocq::spec_v`), the least relation closed under the body; a
    // `#[decreases]` measure is then not needed, and not used
    if let Some(l) = d.callees().into_iter().find(|f| decls.get(f).is_some_and(|i| i.kind == Kind::Lemma)) {
        return Err(Error::new(d.name_span, crate::lower::lemma_call(&l)));
    }
    if d.krate.is_some() {
        return Err(Error::new(d.name_span, format!("`{}` comes from a Djinn dependency: dependencies are not supported by the Rocq backend yet", d.name)));
    }
    {
        let mut seen = Vec::new();
        for (_, t) in d.inputs().iter().chain(d.outputs().iter()) {
            check_type(t, types, &mut seen, d.name_span)?;
        }
        for c in d.choices() {
            check_type(&c.ty, types, &mut seen, d.name_span)?;
        }
    }
    // ambiguity is declared, never silent: a fn that leaves a choice to the
    // implementer, or calls one that does, carries `#[weakly_specified]`,
    // and nothing else does
    let own = !d.choices().is_empty();
    let is_weak = |f: &str| decls.get(f).map(|i| i.weakly_specified).unwrap_or(false);
    let inherits = d.inherits_ambiguity(is_weak);
    if d.kind == Kind::Func && inherits && !d.weakly_specified {
        let weak = d.callees().into_iter().find(|f| is_weak(f)).unwrap_or_default();
        return Err(Error::new(d.name_span, format!("`{}` calls `{weak}`, which is weakly specified, so it inherits the implementer's choices: mark it `#[weakly_specified]`, so that a human reviews it", d.name)));
    }
    if d.weakly_specified && !own && !inherits {
        return Err(Error::new(d.name_span, format!("`{}` is marked `#[weakly_specified]` but has no `any` and calls no weakly specified fn: drop the attribute", d.name)));
    }
    let mut env = HashMap::new();
    for (n, t) in d.inputs() {
        env.insert(n.clone(), (rocq_ident(&n), SType::Of(t)));
    }
    let muts: Vec<String> = d.params.iter().filter(|p| p.mut_ref).map(|p| p.name.clone()).collect();
    let mut l = L {
        decls,
        types,
        names,
        env,
        pre_scope: true,
        muts,
        cx: vec![],
        guards: vec![],
        wf: vec![],
        fresh: 0,
        input_names: d.inputs().into_iter().map(|(n, _)| rocq_ident(&n)).collect(),
        input_tys: d.inputs().iter().map(|(_, t)| rocq_view_type(t, names)).collect(),
        binders: Vec::new(),
        choices: Vec::new(),
        any_scope: Vec::new(),
        uses_types: d.params.iter().any(|p| p.ty.needs_code_types())
            || d.ret.as_ref().map(|(_, t)| t.needs_code_types()).unwrap_or(false)
            || d.choices().iter().any(|c| c.ty.needs_code_types()),
        ambient_calls: Vec::new(),
        seen_types: Vec::new(),
        user_names: d.names().into_iter().flat_map(|n| [rocq_ident(&n), n]).collect(),
        pattern_names: Vec::new(),
        rec_specs: group.iter().map(|g| format!("{g}_spec")).collect(),
    };
    let mut pre = Vec::new();
    // what Rust guarantees of its values and the mathematical view does not
    // say (see `implicit_facts`), for the inputs and the values inside them
    for (n, t) in d.inputs() {
        pre.extend(implicit_facts(&rocq_ident(&n), &t, true, types, names, &mut Vec::new(), 0, d.name_span)?);
    }
    for e in &d.requires {
        pre.push(l.constraint(e)?);
    }
    l.guards.clear();
    // outputs come into scope
    l.pre_scope = false;
    for (n, t) in d.outputs() {
        l.env.insert(n.clone(), (rocq_ident(&n), SType::Of(t)));
    }
    let mut spec = Vec::new();
    // an output array `[T; N]` holds exactly `N` elements: part of what the
    // implementation guarantees, and what makes the output unambiguous
    for (n, t) in d.outputs() {
        if let RType::Seq(_, SeqKind::Array(len)) = &t {
            spec.push(format!("Z.of_nat (List.length {}) = {}", rocq_ident(&n), array_len(len, types, d.name_span)?));
        }
    }
    for s in &d.body {
        spec.push(l.stmt(s)?);
    }
    // `#[rocq("t")] rel r(x..) -> b: bool;`: b is whether `t x..` holds, the
    // arguments of mirrored types converted to the Rocq library's values
    if let Some(term) = &d.rocq {
        let (b, _) = d.outputs().into_iter().next().ok_or_else(|| Error::new(d.name_span, "a `#[rocq(..)]` rel returns `bool`"))?;
        let args: Vec<String> = d.inputs().iter().map(|(n, t)| bridge(&rocq_ident(n), t, names)).collect();
        spec.push(format!("({} = true <-> ({term}{}))", rocq_ident(&b), args.iter().map(|a| format!(" {a}")).collect::<String>()));
    }
    let mut named_types = Vec::new();
    let mut seen = Vec::new();
    for (_, t) in d.inputs().iter().chain(d.outputs().iter()) {
        named_closure(t, types, &mut seen, &mut named_types);
    }
    for c in d.choices() {
        named_closure(&c.ty, types, &mut seen, &mut named_types);
    }
    for t in &l.seen_types {
        named_closure(t, types, &mut seen, &mut named_types);
    }
    let mut ensures = Vec::new();
    for e in &d.ensures {
        ensures.push(l.constraint(e)?);
    }
    let wf_items = l.wf;
    let wf: Vec<String> = wf_items.iter().map(render).collect();
    Ok(Lowered {
        name: rocq_decl(&d.name),
        dep: d.krate.clone(),
        kind: d.kind,
        total: d.total,
        inputs: d.inputs(),
        outputs: d.outputs(),
        impl_params: d.params.iter().map(|p| (p.name.clone(), p.ty.clone())).collect(),
        impl_shared: d.params.iter().filter(|p| p.shared_ref).map(|p| p.name.clone()).collect(),
        pre,
        spec,
        ensures,
        wf,
        wf_items,
        decreases: Vec::new(),
        choices: l.choices,
        weakly_specified: d.weakly_specified,
        uses_types: l.uses_types,
        ambient_calls: l.ambient_calls,
        tables: Vec::new(),
        named_types,
        helpers: Vec::new(),
        rec_group: Vec::new(),
        abstract_rel: d.abstract_rel,
        rocq_bridge: d.rocq.is_some(),
        assumption: if d.assumption { Some(Vec::new()) } else { None },
    })
}

/// The value a `#[rocq(..)]` term receives for the view `x` of type `t`: a
/// mirrored type's conversion (`mirror:T` in `names`, the function the
/// mirror generates), mapped through lists and options; any other value as is.
pub fn bridge(x: &str, t: &RType, names: &TypeNames) -> String {
    fn conv(t: &RType, names: &TypeNames) -> Option<String> {
        match t {
            RType::Named(n) => names.get(&format!("mirror:{n}")).cloned(),
            RType::Seq(e, _) => conv(e, names).map(|f| format!("(List.map {f})")),
            RType::Option(e) => conv(e, names).map(|f| format!("(option_map {f})")),
            _ => None,
        }
    }
    match conv(t, names) {
        Some(f) => format!("({f} {x})"),
        None => x.to_string(),
    }
}

/// Lower a whole program to Rocq, callees first (see `lower_program_named`).
pub fn lower_program(prog: &Program, names: &TypeNames) -> Result<Vec<Lowered>> {
    let mut infos = HashMap::new();
    for d in &prog.decls {
        if infos.insert(d.name.clone(), decl_info(d)).is_some() {
            return Err(Error::new(d.name_span, format!("duplicate declaration `{}`", d.name)).in_file(d.file));
        }
    }
    let groups = recursion_groups(&prog.decls);
    let mut out = Vec::with_capacity(prog.decls.len());
    for d in crate::dependency_order(&prog.decls) {
        let group = groups.get(&d.name).cloned().unwrap_or_default();
        let mut l = lower_in_group(d, &infos, &prog.types, names, &group).map_err(|e| e.in_file(d.file))?;
        if let Some(g) = groups.get(&d.name) {
            if !l.choices.is_empty() || d.weakly_specified {
                return Err(Error::new(d.name_span, format!("`{}` is recursive and weakly specified: not supported by the Rocq backend", d.name)).in_file(d.file));
            }
            if d.rocq.is_some() {
                return Err(Error::new(d.name_span, format!("`{}` is recursive and has `#[rocq(..)]`: not supported", d.name)).in_file(d.file));
            }
            l.rec_group = g.clone();
        }
        if let Some(i) = infos.get_mut(&d.name) {
            i.choices = l.choices.clone();
        }
        out.push(l);
    }
    // an assumption's abstract rels: those its statement names directly; one
    // reached only through another rel would escape its consistency obligation
    let abstract_names: Vec<(String, String)> = out
        .iter()
        .filter(|l| l.abstract_rel)
        .map(|l| {
            let tys: Vec<String> = l.inputs.iter().chain(l.outputs.iter()).map(|(_, t)| rparen(rocq_view_type(t, names))).collect();
            (format!("{}_spec", l.name), if tys.is_empty() { "Prop".to_string() } else { format!("{} -> Prop", tys.join(" -> ")) })
        })
        .collect();
    let mentions = |text: &str, id: &str| text.match_indices(id).any(|(i, _)| {
        let before = text[..i].chars().next_back();
        let after = text[i + id.len()..].chars().next();
        let word = |c: Option<char>| c.is_some_and(|c| c.is_alphanumeric() || c == '_' || c == '\'');
        !word(before) && !word(after)
    });
    let mut reaches: HashMap<String, bool> = HashMap::new();
    for l in &out {
        // callees come first: whether a rel reaches an abstract one, transitively
        let text = l.spec.join(" ");
        let r = l.abstract_rel || abstract_names.iter().any(|(a, _)| mentions(&text, a)) || reaches.iter().any(|(n, r)| *r && mentions(&text, &format!("{n}_spec")));
        reaches.insert(l.name.clone(), r);
    }
    for l in out.iter_mut() {
        if l.assumption.is_some() {
            let text = l.spec.join(" ");
            if let Some((n, _)) = reaches.iter().find(|(n, r)| **r && !out_abstract(&abstract_names, n) && mentions(&text, &format!("{n}_spec"))) {
                let d = prog.decls.iter().find(|d| d.name == l.name).unwrap();
                return Err(Error::new(d.name_span, format!("`{}` is an assumption about abstract rels, and `{n}` uses one: name the abstract rels in the assumption itself, so that its consistency obligation covers them", l.name)).in_file(d.file));
            }
            l.assumption = Some(abstract_names.iter().filter(|(a, _)| mentions(&text, a)).cloned().collect());
        }
    }
    Ok(out)
}

/// The groups of mutual recursion: every declaration on a cycle of calls (a
/// self-call included) mapped to its strongly connected component, in source
/// order. Tarjan's algorithm.
pub fn recursion_groups(decls: &[Decl]) -> HashMap<String, Vec<String>> {
    let index: HashMap<&str, usize> = decls.iter().enumerate().map(|(i, d)| (d.name.as_str(), i)).collect();
    let succ: Vec<Vec<usize>> = decls.iter().map(|d| d.callees().iter().filter_map(|c| index.get(c.as_str()).copied()).collect()).collect();
    struct T<'a> {
        succ: &'a [Vec<usize>],
        idx: Vec<Option<usize>>,
        low: Vec<usize>,
        on: Vec<bool>,
        stack: Vec<usize>,
        next: usize,
        comps: Vec<Vec<usize>>,
    }
    fn go(t: &mut T, v: usize) {
        t.idx[v] = Some(t.next);
        t.low[v] = t.next;
        t.next += 1;
        t.stack.push(v);
        t.on[v] = true;
        for &w in &t.succ[v].clone() {
            match t.idx[w] {
                None => {
                    go(t, w);
                    t.low[v] = t.low[v].min(t.low[w]);
                }
                Some(iw) if t.on[w] => t.low[v] = t.low[v].min(iw),
                _ => {}
            }
        }
        if Some(t.low[v]) == t.idx[v] {
            let mut c = Vec::new();
            loop {
                let w = t.stack.pop().unwrap();
                t.on[w] = false;
                c.push(w);
                if w == v {
                    break;
                }
            }
            t.comps.push(c);
        }
    }
    let n = decls.len();
    let mut t = T { succ: &succ, idx: vec![None; n], low: vec![0; n], on: vec![false; n], stack: Vec::new(), next: 0, comps: Vec::new() };
    for v in 0..n {
        if t.idx[v].is_none() {
            go(&mut t, v);
        }
    }
    let mut out = HashMap::new();
    for mut c in t.comps {
        if c.len() == 1 && !succ[c[0]].contains(&c[0]) {
            continue;
        }
        c.sort();
        let names: Vec<String> = c.iter().map(|&i| decls[i].name.clone()).collect();
        for &i in &c {
            out.insert(decls[i].name.clone(), names.clone());
        }
    }
    out
}

/// What Rust guarantees of a value of type `t` and its view does not say:
/// an array `[T; N]` holds exactly `N` elements; and so for the elements of
/// a sequence, the contents of an `Option` and the fields of a struct.
/// `term` is the value's view (`view`) or its Aeneas value (inside a struct,
/// whose fields are Aeneas values). `stack` holds the structs being unfolded
/// (a recursive one is not unfolded again).
#[allow(clippy::too_many_arguments)]
fn implicit_facts(term: &str, t: &RType, view: bool, types: &TypeDefs, names: &TypeNames, stack: &mut Vec<String>, depth: usize, span: proc_macro2::Span) -> Result<Vec<String>> {
    let mut out = Vec::new();
    // binders no Rust name can be, distinct at each depth
    let y = format!("e{}", "'".repeat(depth + 1));
    match t {
        RType::Seq(e, kind) => {
            if let (SeqKind::Array(len), true) = (kind, view) {
                out.push(format!("Z.of_nat (List.length {term}) = {}", array_len(len, types, span)?));
            }
            let inner = implicit_facts(&y, e, view, types, names, stack, depth + 1, span)?;
            if !inner.is_empty() {
                let elems = if view { term.to_string() } else { seq_to_list(term, kind) };
                out.push(format!("(forall {y}, List.In {y} {elems} -> {})", conj(inner)));
            }
        }
        RType::Option(e) => {
            let inner = implicit_facts(&y, e, view, types, names, stack, depth + 1, span)?;
            if !inner.is_empty() {
                out.push(format!("(forall {y}, {term} = Some {y} -> {})", conj(inner)));
            }
        }
        RType::Named(n) if !stack.contains(n) => {
            if let Some(sd) = types.structs.get(n) {
                stack.push(n.clone());
                for (f, ft) in &sd.fields {
                    out.extend(implicit_facts(&format!("{}.({})", rparen(term.to_string()), rocq_field(n, f, names)), ft, false, types, names, stack, depth, span)?);
                }
                stack.pop();
            }
        }
        _ => {}
    }
    Ok(out)
}

/// Does a value of type `t` carry implicit preconditions (`implicit_facts`)?
fn has_implicit_facts(t: &RType, types: &TypeDefs) -> bool {
    implicit_facts("x", t, true, types, &TypeNames::new(), &mut Vec::new(), 0, proc_macro2::Span::call_site()).map(|f| !f.is_empty()).unwrap_or(true)
}

/// Does the declaration owe a precondition (`_pre` is then more than `True`)?
pub fn has_pre(info: &DeclInfo, types: &TypeDefs) -> bool {
    info.has_pre || info.inputs.iter().any(|t| has_implicit_facts(t, types))
}

/// `t`'s user types and, first, those their fields mention (post-order).
fn named_closure(t: &RType, types: &TypeDefs, seen: &mut Vec<String>, out: &mut Vec<String>) {
    match t {
        RType::Named(n) => {
            if seen.contains(n) {
                return;
            }
            seen.push(n.clone());
            if let Some(s) = types.structs.get(n) {
                for (_, ft) in &s.fields {
                    named_closure(ft, types, seen, out);
                }
            }
            if let Some(e) = types.enums.get(n) {
                for v in &e.variants {
                    for (_, ft) in &v.fields {
                        named_closure(ft, types, seen, out);
                    }
                }
            }
            out.push(n.clone());
        }
        RType::Seq(e, _) | RType::Option(e) => named_closure(e, types, seen, out),
        RType::Result(a, b) | RType::Map(a, b) => {
            named_closure(a, types, seen, out);
            named_closure(b, types, seen, out);
        }
        _ => {}
    }
}

/// The length of an array type `[T; N]`: a literal, or an integer constant
/// of the specification file.
fn array_len(len: &str, types: &TypeDefs, span: proc_macro2::Span) -> Result<String> {
    let len = len.trim();
    if len.chars().all(|c| c.is_ascii_digit() || c == '_') {
        return Ok(len.replace('_', ""));
    }
    match types.consts.get(len).map(|c| &c.value.kind) {
        Some(ExprKind::Int(v)) => Ok(v.clone()),
        _ => Err(Error::new(span, format!("array length `{len}`: write a literal or an integer `const` of the specification file"))),
    }
}

pub(crate) fn conj(ps: Vec<String>) -> String {
    match ps.len() {
        0 => "True".into(),
        1 => ps.into_iter().next().unwrap(),
        _ => format!("({})", ps.join(" /\\ ")),
    }
}

/// `t`, parenthesized unless atomic.
fn paren(t: &str) -> String {
    if is_atom(t) {
        t.to_string()
    } else {
        format!("({t})")
    }
}

/// The value of a machine integer term, as a `Z`.
fn to_z(t: &str) -> String {
    format!("(to_Z {})", paren(t))
}

/// Is `s` a (non-negative) decimal literal?
fn is_lit(s: &str) -> bool {
    !s.is_empty() && s.chars().all(|c| c.is_ascii_digit())
}

/// A literal of the machine integer type `int_ty`: `5%u8`, `(-3)%i32`.
fn scalar_lit(s: &str, signed: bool, bits: u32) -> String {
    let ty = int_ty(signed, bits);
    if is_lit(s) {
        format!("{s}%{ty}")
    } else {
        format!("({s})%{ty}")
    }
}

/// What the lowering needs to know about something a constraint may call: a
/// declaration of the specification, or an ambient function of the file.
#[derive(Clone)]
pub(crate) enum Callee {
    Decl(DeclInfo),
    Ambient(Ambient),
}

impl Callee {
    fn inputs(&self) -> Vec<RType> {
        match self {
            Callee::Decl(i) => i.inputs.clone(),
            Callee::Ambient(a) => a.params.iter().map(|(_, t)| t.clone()).collect(),
        }
    }
    fn outputs(&self) -> Vec<RType> {
        match self {
            Callee::Decl(i) => i.outputs.clone(),
            Callee::Ambient(a) => vec![a.ret.clone()],
        }
    }
}

impl<'a> L<'a> {
    /// The callee named `f`, if a constraint may call it.
    pub(crate) fn callee(&self, f: &str) -> Option<Callee> {
        if let Some(i) = self.decls.get(f) {
            return Some(Callee::Decl(i.clone()));
        }
        self.types.ambient.get(f).map(|a| Callee::Ambient(a.clone()))
    }

    /// A made-up Rocq name, `base` unless the source uses that name (then
    /// primed until it is none of the source's).
    pub(crate) fn avoid(&self, base: String) -> String {
        let mut n = base;
        while self.user_names.contains(&n) {
            n = prime(&n);
        }
        n
    }

    /// The Rocq name of the Aeneas model of an ambient function, and whether
    /// it takes fuel (it loops or recurses).
    fn ambient_rocq(&self, f: &str) -> (String, bool) {
        let name = self.names.get(&format!("fn:{f}")).cloned().unwrap_or_else(|| f.to_string());
        (name, self.names.contains_key(&format!("fuel:{f}")))
    }

    pub(crate) fn flush_guards(&mut self) {
        if !self.guards.is_empty() {
            let gs: Vec<String> = self.guards.drain(..).map(|g| format!("({g})")).collect();
            let p = gs.join(" /\\ ");
            self.wf.push(WfItem { cx: self.cx.clone(), item: p });
        }
    }

    /// Bind names to Rocq terms for the duration of `f`.
    pub(crate) fn with_env<T>(&mut self, binds: &[(String, String, SType)], f: impl FnOnce(&mut Self) -> Result<T>) -> Result<T> {
        let mut saved = Vec::new();
        for (n, term, t) in binds {
            saved.push((n.clone(), self.env.insert(n.clone(), (term.clone(), t.clone()))));
        }
        let r = f(self);
        for (n, old) in saved {
            match old {
                Some(t) => self.env.insert(n, t),
                None => self.env.remove(&n),
            };
        }
        r
    }

    /// Bind names to themselves.
    pub(crate) fn with_vars<T>(&mut self, binds: &[(String, SType)], f: impl FnOnce(&mut Self) -> Result<T>) -> Result<T> {
        let b: Vec<(String, String, SType)> = binds.iter().map(|(n, t)| (n.clone(), rocq_ident(n), t.clone())).collect();
        self.with_env(&b, f)
    }

    pub(crate) fn stmts(&mut self, ss: &[Stmt]) -> Result<String> {
        let mut v = Vec::new();
        // a choice (`any`) is in scope to the end of its block
        let mark = self.any_scope.len();
        for s in ss {
            v.push(self.stmt(s)?);
        }
        for n in self.any_scope.split_off(mark) {
            self.env.remove(&n);
        }
        Ok(conj(v))
    }

    /// A fresh choice: a function of the inputs and of the binders in scope
    /// into `ty` (a Rocq type), named after `name`; returns its Rocq name
    /// and the term it stands for here (the function applied).
    fn new_choice(&mut self, name: &str, ty: &str) -> (String, String) {
        // distinct Rocq names for choices of the same source name in
        // sibling blocks, or lifted from several calls of the same callee
        // (and from the source's names and the pattern binders, which a
        // suffixed name could otherwise be)
        let mut rocq = rocq_ident(name);
        let mut k = 1;
        while self.choices.iter().any(|(n, _)| n == &rocq) || self.input_names.contains(&rocq) || self.pattern_names.contains(&rocq) || (k > 1 && self.user_names.contains(&rocq)) {
            rocq = rocq_ident(&format!("{name}_{k}"));
            k += 1;
        }
        let paren = |t: &str| if t.contains(' ') { format!("({t})") } else { t.to_string() };
        let mut fun_ty: Vec<String> = self.input_tys.iter().map(|t| paren(t)).collect();
        fun_ty.extend(self.binders.iter().map(|(_, t)| paren(t)));
        fun_ty.push(ty.to_string());
        self.choices.push((rocq.clone(), fun_ty.join(" -> ")));
        let args: Vec<String> = self.input_names.iter().cloned().chain(self.binders.iter().map(|(n, _)| n.clone())).collect();
        let term = if args.is_empty() { rocq.clone() } else { format!("({rocq} {})", args.join(" ")) };
        (rocq, term)
    }

    /// `any x: T where c;` — `x` is a fresh choice function applied to the
    /// inputs and binders; only `c` remains to be stated.
    fn any_stmt(&mut self, name: &str, ty: &RType, wherec: &Expr) -> Result<String> {
        let (_, term) = self.new_choice(name, &rocq_view_type(ty, self.names));
        self.env.insert(name.to_string(), (term, SType::Of(ty.clone())));
        self.any_scope.push(name.to_string());
        self.constraint(wherec)
    }

    pub(crate) fn stmt(&mut self, s: &Stmt) -> Result<String> {
        let span = s.span;
        match &s.kind {
            StmtKind::Constraint(e) => self.constraint(e),
            StmtKind::ForIn { var, seq, body } | StmtKind::ExistsIn { var, seq, body } => {
                let is_all = matches!(&s.kind, StmtKind::ForIn { .. });
                let mk_kind = |sq: Expr| {
                    if is_all {
                        StmtKind::ForIn { var: var.clone(), seq: sq, body: body.clone() }
                    } else {
                        StmtKind::ExistsIn { var: var.clone(), seq: sq, body: body.clone() }
                    }
                };
                // a value-`if` calling relations in the sequence: the loop of
                // the branch taken (`if c { for x in a … } else { for x in b … }`)
                if let Some((c, a, b)) = self.split_if(seq) {
                    let mk = |s: Expr| vec![Stmt { span, kind: mk_kind(s) }];
                    return self.split_stmt(&c, mk(a), mk(b), span);
                }
                // a relation called in the sequence: lifted around the loop
                let mut lifted = Vec::new();
                let seq2 = self.lift_calls(seq, &mut lifted)?;
                if !lifted.is_empty() {
                    let binds = lifted_binds(&lifted);
                    let s2 = Stmt { span, kind: mk_kind(seq2) };
                    return self.wrap_lifted(lifted, &binds, span, |l| l.stmt(&s2));
                }
                let (st, ty) = self.term(seq)?;
                let elem = match &ty {
                    SType::Of(RType::Seq(e, _)) => SType::Of((**e).clone()),
                    _ => return Err(Error::new(seq.span, format!("`{var} in ..` needs a sequence"))),
                };
                self.flush_guards();
                let et = stype_rocq(&elem, self.names);
                let v = rocq_ident(var);
                self.cx.push(Cx::Forall(v.clone(), et.clone()));
                self.binders.push((v.clone(), et.clone()));
                let b = self.with_vars(&[(var.clone(), elem)], |l| l.stmts(body))?;
                self.binders.pop();
                self.cx.pop();
                Ok(if is_all { format!("(forall {v} : {et}, List.In {v} {st} -> {b})") } else { format!("(exists {v} : {et}, List.In {v} {st} /\\ {b})") })
            }
            StmtKind::ForRange { var, lo, hi, body } | StmtKind::ExistsRange { var, lo, hi, body } => {
                let is_all = matches!(&s.kind, StmtKind::ForRange { .. });
                let mk_kind = |l2: Expr, h2: Expr| {
                    if is_all {
                        StmtKind::ForRange { var: var.clone(), lo: l2, hi: h2, body: body.clone() }
                    } else {
                        StmtKind::ExistsRange { var: var.clone(), lo: l2, hi: h2, body: body.clone() }
                    }
                };
                // a value-`if` calling relations in a bound: the loop of the
                // branch taken
                for (k, bound) in [lo, hi].into_iter().enumerate() {
                    if let Some((c, a, b)) = self.split_if(bound) {
                        let mk = |x: Expr| {
                            let (l2, h2) = if k == 0 { (x, hi.clone()) } else { (lo.clone(), x) };
                            vec![Stmt { span, kind: mk_kind(l2, h2) }]
                        };
                        return self.split_stmt(&c, mk(a), mk(b), span);
                    }
                }
                // relations called in the bounds: lifted around the loop
                let mut lifted = Vec::new();
                let lo2 = self.lift_calls(lo, &mut lifted)?;
                let hi2 = self.lift_calls(hi, &mut lifted)?;
                if !lifted.is_empty() {
                    let binds = lifted_binds(&lifted);
                    let s2 = Stmt { span, kind: mk_kind(lo2, hi2) };
                    return self.wrap_lifted(lifted, &binds, span, |l| l.stmt(&s2));
                }
                let lo = self.num(lo)?;
                let hi = self.num(hi)?;
                self.flush_guards();
                let v = rocq_ident(var);
                self.cx.push(Cx::ForallRange(v.clone(), lo.clone(), hi.clone()));
                self.binders.push((v.clone(), "Z".into()));
                let b = self.with_vars(&[(var.clone(), SType::Int)], |l| l.stmts(body))?;
                self.binders.pop();
                self.cx.pop();
                Ok(if is_all { format!("(forall {v} : Z, {lo} <= {v} -> {v} < {hi} -> {b})") } else { format!("(exists {v} : Z, {lo} <= {v} /\\ {v} < {hi} /\\ {b})") })
            }
            StmtKind::ForAll { binders, body } => {
                // `for x: T { … }`: the body under `forall x`; its
                // well-formedness items hold under the same binders
                self.seen_types.extend(binders.iter().map(|(_, t)| t.clone()));
                let binds: Vec<(String, SType)> = binders.iter().map(|(n, t)| (n.clone(), SType::Of(t.clone()))).collect();
                let bs: Vec<String> = binders.iter().map(|(n, t)| format!("({} : {})", rocq_ident(n), rocq_view_type(t, self.names))).collect();
                self.flush_guards();
                for (n, t) in &binds {
                    self.cx.push(Cx::Forall(rocq_ident(n), stype_rocq(t, self.names)));
                    self.binders.push((rocq_ident(n), stype_rocq(t, self.names)));
                }
                let b = self.with_vars(&binds, |l| l.stmts(body));
                self.flush_guards();
                for _ in &binds {
                    self.cx.pop();
                    self.binders.pop();
                }
                Ok(format!("(forall {}, {})", bs.join(" "), b?))
            }
            StmtKind::Exists { binders, body } => {
                self.seen_types.extend(binders.iter().map(|(_, t)| t.clone()));
                let binds: Vec<(String, SType)> = binders.iter().map(|(n, t)| (n.clone(), SType::Of(t.clone()))).collect();
                let bs: Vec<String> = binders.iter().map(|(n, t)| format!("({} : {})", rocq_ident(n), rocq_view_type(t, self.names))).collect();
                // Well-formedness items inside escape universally, guarded by the
                // body (djinnc §6.5): lower the body once to obtain the guard,
                // discarding the items, then once more under the guard.
                let saved = self.wf.len();
                let saved_choices = self.choices.len();
                let guard = self.with_vars(&binds, |l| l.stmts(body))?;
                self.wf.truncate(saved);
                // choices lifted at call sites inside: made again, under the
                // binders, by the second lowering
                self.choices.truncate(saved_choices);
                self.guards.clear();
                for (n, t) in &binds {
                    self.cx.push(Cx::Forall(rocq_ident(n), stype_rocq(t, self.names)));
                }
                self.cx.push(Cx::Guard(guard));
                let b = self.with_vars(&binds, |l| l.stmts(body))?;
                self.cx.pop();
                for _ in &binds {
                    self.cx.pop();
                }
                Ok(format!("(exists {}, {})", bs.join(" "), b))
            }
            StmtKind::Any { name, ty, wherec } => self.any_stmt(name, ty, wherec),
            StmtKind::Block(v) => self.stmts(v),
            StmtKind::Cases(alts) => {
                // an alternative's partial operations need only be defined
                // where the alternative's earlier statements hold
                self.flush_guards();
                let mut v = Vec::new();
                for a in alts {
                    let parts: Vec<&Stmt> = match &a.kind {
                        StmtKind::Block(b) => b.iter().collect(),
                        _ => vec![a],
                    };
                    let mut done = Vec::new();
                    for st in parts {
                        let t = self.stmt(st)?;
                        self.flush_guards();
                        self.cx.push(Cx::Guard(t.clone()));
                        done.push(t);
                    }
                    for _ in &done {
                        self.cx.pop();
                    }
                    v.push(if done.len() == 1 { done.pop().unwrap() } else { format!("({})", done.join(" /\\ ")) });
                }
                Ok(format!("({})", v.join(" \\/ ")))
            }
            StmtKind::If { cond, then, els } => {
                // conditions may call funcs/rels: lifted like a constraint (djinnc §6.8 closes each side)
                let c = self.constraint_inner(cond)?;
                self.flush_guards();
                self.cx.push(Cx::Guard(c.clone()));
                let t = self.stmts(then)?;
                self.cx.pop();
                match els {
                    None => Ok(format!("({c} -> {t})")),
                    Some(e) => {
                        self.cx.push(Cx::Guard(format!("~({c})")));
                        let e = self.stmts(e)?;
                        self.cx.pop();
                        Ok(format!("(({c} -> {t}) /\\ (~({c}) -> {e}))"))
                    }
                }
            }
            StmtKind::Implies(c, s) => {
                let c = self.constraint_inner(c)?;
                self.flush_guards();
                self.cx.push(Cx::Guard(c.clone()));
                let b = self.stmt(s)?;
                self.cx.pop();
                Ok(format!("({c} -> {b})"))
            }
            StmtKind::Match { scrutinee, arms } => self.match_stmt(scrutinee, arms, span),
        }
    }

    /// `match t { Enum::V(x) => … }` as a Rocq `match` on the Aeneas inductive.
    fn match_stmt(&mut self, scrutinee: &Expr, arms: &[Arm], span: proc_macro2::Span) -> Result<String> {
        let (st, ty) = self.term(scrutinee)?;
        // `Option` and `Result` match like two-variant enums; their contents are
        // already in their views (a user enum's fields are Aeneas values)
        // a ghost enum's fields are views too: the backend defines it so
        let builtin = matches!(&ty, SType::Of(RType::Option(_) | RType::Result(..))) || matches!(&ty, SType::Of(RType::Named(n)) if self.types.ghost.contains(n));
        let (ename, edef) = match &ty {
            SType::Of(RType::Named(n)) => {
                let d = self.types.enums.get(n).cloned().ok_or_else(|| Error::new(scrutinee.span, format!("`{n}` is not an enum declared in the specification file")))?;
                self.uses_types = true;
                (n.clone(), d)
            }
            SType::Of(RType::Option(inner)) => (
                "Option".to_string(),
                EnumDef { name: "Option".into(), variants: vec![VariantDef { name: "None".into(), fields: vec![] }, VariantDef { name: "Some".into(), fields: vec![(None, (**inner).clone())] }] },
            ),
            SType::Of(RType::Result(a, b)) => (
                "Result".to_string(),
                EnumDef { name: "Result".into(), variants: vec![VariantDef { name: "Ok".into(), fields: vec![(None, (**a).clone())] }, VariantDef { name: "Err".into(), fields: vec![(None, (**b).clone())] }] },
            ),
            _ => return Err(Error::new(scrutinee.span, "`match` needs a value of a user enum type, an `Option` or a `Result`")),
        };
        // the Rocq constructor of a variant
        let names = self.names;
        let ctor = |v: &str| match (&ty, v) {
            (SType::Of(RType::Option(_)), _) => v.to_string(),
            (SType::Of(RType::Result(..)), _) => result_ctor(v, names),
            _ => rocq_ctor(&ename, v, names),
        };
        self.flush_guards();
        let mut lines = Vec::new();
        let mut prev_pats: Vec<String> = Vec::new();
        let mut covered: Vec<String> = Vec::new();
        let mut has_wild = false;
        // per arm: the equation form of its pattern (`exists ws, st = pat`,
        // `_` fields named), or None for `_`; and its body
        let mut eq_arms: Vec<(Option<(Vec<String>, String)>, String)> = Vec::new();
        for a in arms {
            match &a.pat {
                Pattern::Wild => {
                    has_wild = true;
                    self.cx.push(Cx::MatchArm(st.clone(), "_".into(), prev_pats.clone(), edef.variants.len()));
                    let b = self.stmts(&a.body)?;
                    self.cx.pop();
                    prev_pats.push("_".into());
                    lines.push(format!("| _ => {b}"));
                    eq_arms.push((None, b));
                }
                Pattern::Variant { enum_name, variant, fields } => {
                    if enum_name != &ename {
                        return Err(Error::new(a.span, format!("pattern of `{enum_name}` in a match on `{ename}`")));
                    }
                    let vdef = edef.variants.iter().find(|v| &v.name == variant).ok_or_else(|| Error::new(a.span, format!("`{ename}` has no variant `{variant}`")))?;
                    if covered.contains(variant) {
                        return Err(Error::new(a.span, format!("variant `{variant}` matched twice")));
                    }
                    covered.push(variant.clone());
                    // one Rocq binder per field, in declaration order; the
                    // pattern's names bound to their views
                    let mut rocq_binders = Vec::new();
                    let mut binds: Vec<(String, String, SType)> = Vec::new();
                    let field_names: Vec<Option<String>> = match fields {
                        PatFields::Unit => {
                            if !vdef.fields.is_empty() {
                                return Err(Error::new(a.span, format!("`{ename}::{variant}` has {} field(s); bind or ignore them", vdef.fields.len())));
                            }
                            vec![]
                        }
                        PatFields::Tuple(v) => {
                            if v.len() != vdef.fields.len() {
                                return Err(Error::new(a.span, format!("`{ename}::{variant}` has {} field(s), the pattern names {}", vdef.fields.len(), v.len())));
                            }
                            v.clone()
                        }
                        PatFields::Struct(v, dots) => {
                            let mut out = vec![None; vdef.fields.len()];
                            for (f, b) in v {
                                let i = vdef.fields.iter().position(|(n, _)| n.as_deref() == Some(f.as_str())).ok_or_else(|| Error::new(a.span, format!("`{ename}::{variant}` has no field `{f}`")))?;
                                out[i] = b.clone();
                            }
                            if !dots {
                                let missing: Vec<String> = vdef.fields.iter().filter(|(n, _)| !v.iter().any(|(f, _)| Some(f) == n.as_ref())).filter_map(|(n, _)| n.clone()).collect();
                                if !missing.is_empty() {
                                    return Err(Error::new(a.span, format!("pattern does not mention field(s) {}; add `..` to ignore them", missing.join(", "))));
                                }
                            }
                            out
                        }
                    };
                    for (k, ((_, fty), binder)) in vdef.fields.iter().zip(field_names.iter()).enumerate() {
                        match binder {
                            None => rocq_binders.push("_".to_string()),
                            Some(b) => {
                                // `x_0`, unless the source or a choice has that name
                                let mut rocq = rocq_ident(&format!("{b}_{k}"));
                                while self.user_names.contains(&rocq) || self.choices.iter().any(|(n, _)| n == &rocq) {
                                    rocq = prime(&rocq);
                                }
                                self.pattern_names.push(rocq.clone());
                                rocq_binders.push(rocq.clone());
                                self.seen_types.push(fty.clone());
                                let term = if builtin { rocq.clone() } else { rocq_view_term(&rocq, fty, self.names) };
                                binds.push((b.clone(), term, SType::Of(fty.clone())));
                            }
                        }
                    }
                    let pat = if rocq_binders.is_empty() { ctor(variant) } else { format!("{} {}", ctor(variant), rocq_binders.join(" ")) };
                    self.cx.push(Cx::MatchArm(st.clone(), pat.clone(), prev_pats.clone(), edef.variants.len()));
                    let b = self.with_env(&binds, |l| l.stmts(&a.body))?;
                    self.cx.pop();
                    prev_pats.push(pat.clone());
                    lines.push(format!("| {pat} => {b}"));
                    let mut ws = Vec::new();
                    let fields: Vec<String> = rocq_binders
                        .iter()
                        .map(|x| {
                            let w = if x == "_" {
                                self.fresh += 1;
                                format!("djinn_w{}", self.fresh)
                            } else {
                                x.clone()
                            };
                            ws.push(w.clone());
                            w
                        })
                        .collect();
                    let epat = if fields.is_empty() { ctor(variant) } else { format!("({} {})", ctor(variant), fields.join(" ")) };
                    eq_arms.push((Some((ws, epat)), b));
                }
            }
        }
        if !has_wild {
            let missing: Vec<&str> = edef.variants.iter().map(|v| v.name.as_str()).filter(|v| !covered.iter().any(|c| c == v)).collect();
            if !missing.is_empty() {
                return Err(Error::new(span, format!("non-exhaustive `match` on `{ename}`: missing {}", missing.iter().map(|m| format!("`{ename}::{m}`")).collect::<Vec<_>>().join(", "))));
            }
        }
        // In a recursive group, a call of the group under a Rocq `match` is
        // not strictly positive, and the group's `Inductive` is rejected. The
        // arms are then a disjunction, one per arm: the scrutinee equals the
        // arm's pattern (and none of the earlier ones, for `_`) and the body
        // holds. The arms exclude each other, so this is the `match`.
        let recursive = eq_arms.iter().any(|(_, b)| self.rec_specs.iter().any(|g| mentions_word(b, g)));
        if recursive {
            let is = |ws: &[String], pat: &str| if ws.is_empty() { format!("{st} = {pat}") } else { format!("(exists {}, {st} = {pat})", ws.join(" ")) };
            let mut alts = Vec::new();
            let mut earlier: Vec<String> = Vec::new();
            for (eq, b) in &eq_arms {
                match eq {
                    Some((ws, pat)) => {
                        alts.push(if ws.is_empty() { format!("({st} = {pat} /\\ {b})") } else { format!("(exists {}, {st} = {pat} /\\ {b})", ws.join(" ")) });
                        earlier.push(is(ws, pat));
                    }
                    None => {
                        let nots: Vec<String> = earlier.iter().map(|e| format!("~({e})")).collect();
                        alts.push(if nots.is_empty() { format!("({b})") } else { format!("({} /\\ {b})", nots.join(" /\\ ")) });
                    }
                }
            }
            return Ok(format!("({})", alts.join(" \\/ ")));
        }
        Ok(format!("(match {st} with {} end)", lines.join(" ")))
    }

    /// A top-level constraint: relational call lifting happens here.
    pub(crate) fn constraint(&mut self, e: &Expr) -> Result<String> {
        let p = self.constraint_inner(e)?;
        self.flush_guards();
        Ok(p)
    }

    pub(crate) fn constraint_inner(&mut self, e: &Expr) -> Result<String> {
        // a value-`if` whose branches call relations: the constraint holds of
        // the branch the condition picks, `(c -> P[a]) /\\ (~c -> P[b])`, so that
        // each branch's calls (and their preconditions) are stated only
        // where the branch is taken
        if let Some((c, a, b)) = self.split_if(e) {
            let then = vec![Stmt { span: e.span, kind: StmtKind::Constraint(a) }];
            let els = vec![Stmt { span: e.span, kind: StmtKind::Constraint(b) }];
            return self.split_stmt(&c, then, els, e.span);
        }
        // f(args) == e  /  e == f(args)
        if let ExprKind::Bin(BinOp::Eq, l, r) = &e.kind {
            if let ExprKind::Call(f, args) = &l.kind {
                if self.callee(f).is_some() && !self.is_pred(f) {
                    return self.call_eq(f, args, r, e.span);
                }
            }
            if let ExprKind::Call(f, args) = &r.kind {
                if self.callee(f).is_some() && !self.is_pred(f) {
                    return self.call_eq(f, args, l, e.span);
                }
            }
        }
        // a predicate (a rel without outputs) in prop position: `f_spec args`
        if let ExprKind::Call(f, args) = &e.kind {
            if self.is_pred(f) {
                return self.pred_app(f, args, e.span);
            }
        }
        // call in prop position with a bool output: f(args) == true
        if let ExprKind::Call(f, args) = &e.kind {
            if let Some(info) = self.callee(f) {
                if info.outputs().len() == 1 && info.outputs()[0] == RType::Bool {
                    let t = Expr::new(e.span, ExprKind::Bool(true));
                    return self.call_eq(f, args, &t, e.span);
                }
            }
        }
        // `b == (P)` / `b != (P)` for a boolean `b`: `(b = true <-> P)`, with `P`
        // read as a constraint (short-circuit scoping, local lifting)
        if let ExprKind::Bin(op @ (BinOp::Eq | BinOp::Ne), l, r) = &e.kind {
            let pl = |x: &Expr| is_proplike(x) || matches!(&x.kind, ExprKind::Call(f, _) if self.is_pred(f));
            if pl(l) || pl(r) {
                let (bside, pside) = if pl(r) { (l, r) } else { (r, l) };
                let bp = self.constraint_inner(bside)?;
                self.flush_guards();
                let pp = self.constraint_inner(pside)?;
                self.flush_guards();
                let iff = format!("({bp} <-> {pp})");
                return Ok(if *op == BinOp::Eq { iff } else { format!("~{iff}") });
            }
        }
        // `!P`: `P` is read as a constraint, so that the scoping of `&&`, `||`
        // and `=>` inside it, and the local lifting of its relational calls,
        // are those of `P` itself; negation does not change what is defined
        if let ExprKind::Not(x) = &e.kind {
            let xp = self.constraint_inner(x)?;
            self.flush_guards();
            return Ok(format!("~({xp})"));
        }
        // `A && B`, `A || B` and `A => B` (parsed as `!A || B`): the right operand
        // is read under the left's truth (resp. falsity), as Rust's short-circuit
        // operators are — its partial operations need only be defined there, and
        // relational calls inside it are lifted inside it, not outside the whole
        // disjunction.
        if let ExprKind::Bin(op @ (BinOp::And | BinOp::Or), l, r) = &e.kind {
            let (lp, guard, imp) = match (*op, &l.kind) {
                (BinOp::Or, ExprKind::Not(a)) => {
                    let ap = self.constraint_inner(a)?;
                    (ap.clone(), ap, true)
                }
                (BinOp::And, _) => {
                    let lp = self.constraint_inner(l)?;
                    (lp.clone(), lp, false)
                }
                _ => {
                    let lp = self.constraint_inner(l)?;
                    (lp.clone(), format!("~({lp})"), false)
                }
            };
            self.flush_guards();
            self.cx.push(Cx::Guard(guard.clone()));
            let rp = self.constraint_inner(r)?;
            self.flush_guards();
            self.cx.pop();
            return Ok(if imp {
                format!("({lp} -> {rp})")
            } else if *op == BinOp::And {
                format!("({lp} /\\ {rp})")
            } else {
                format!("({lp} \\/ {rp})")
            });
        }
        // nested calls: implicit existentials
        let mut lifted = Vec::new();
        let e2 = self.lift_calls(e, &mut lifted)?;
        if lifted.is_empty() {
            return self.prop(e);
        }
        let binds = lifted_binds(&lifted);
        self.wrap_lifted(lifted, &binds, e.span, |l| l.prop(&e2))
    }

    /// The Rust type of a variable or a field path, without lowering it.
    fn peek_type(&self, e: &Expr) -> Option<RType> {
        match &e.kind {
            ExprKind::Var(v) => match self.env.get(v) {
                Some((_, SType::Of(t))) => Some(t.clone()),
                _ => None,
            },
            ExprKind::Field(x, f) => match self.peek_type(x)? {
                RType::Named(n) => self.types.structs.get(&n)?.fields.iter().find(|(m, _)| m == f).map(|(_, t)| t.clone()),
                _ => None,
            },
            ExprKind::Index(x, _) => match self.peek_type(x)? {
                RType::Fun(_, v) => Some(*v),
                RType::Stream(v) | RType::Seq(v, _) => Some(*v),
                _ => None,
            },
            ExprKind::Method(m) => match &**m {
                Method::MapSet(x, _, _) => self.peek_type(x),
                _ => None,
            },
            ExprKind::Call(f, _) => match self.callee(f) {
                Some(Callee::Decl(i)) if i.outputs.len() == 1 => Some(i.outputs[0].clone()),
                _ => None,
            },
            _ => None,
        }
    }

    /// A key of a `TotalMap` with key type `k`.
    fn key_term(&mut self, e: &Expr, k: &RType) -> Result<String> {
        if matches!(k, RType::Named(n) if n == "_") {
            return Ok(self.term(e)?.0);
        }
        let (s, ty) = self.term(e)?;
        match (&ty, k) {
            (SType::Int, RType::Int { signed, bits }) if is_lit(&s) && fits(&s, k) => Ok(scalar_lit(&s, *signed, *bits)),
            (SType::Of(RType::Int { .. }), RType::MathInt) => Ok(self.as_num(s, &ty)),
            _ => Ok(s),
        }
    }

    /// Is `f` a predicate: a declared rel without outputs?
    fn is_pred(&self, f: &str) -> bool {
        matches!(self.callee(f), Some(Callee::Decl(i)) if i.outputs.is_empty())
    }

    /// A predicate's application `f_spec args`, with calls nested in the
    /// arguments lifted to existentials around it.
    fn pred_app(&mut self, f: &str, args: &[Expr], span: proc_macro2::Span) -> Result<String> {
        let mut lifted = Vec::new();
        let mut nargs = Vec::new();
        for a in args {
            nargs.push(self.lift_calls(a, &mut lifted)?);
        }
        let binds = lifted_binds(&lifted);
        let f = f.to_string();
        self.wrap_lifted(lifted, &binds, span, |l| Ok(format!("({})", l.spec_app(&f, &nargs, "", span)?.trim_end())))
    }

    /// `exists v₁ …, f₁_spec … v₁ /\\ …` around a body that uses the lifted values.
    /// Well-formedness items found in the body (and in the calls' own
    /// arguments) are stated for the witnesses: under `forall v, f_spec … v ->`.
    fn wrap_lifted(&mut self, lifted: Vec<(String, String, Vec<Expr>, RType)>, binds: &[(String, SType)], span: proc_macro2::Span, body: impl FnOnce(&mut Self) -> Result<String>) -> Result<String> {
        let mut calls = Vec::new();
        let mut pushed = 0;
        for (v, f, args, t) in &lifted {
            let call = self.with_vars(binds, |l| l.spec_app(f, args, v, span))?;
            self.flush_guards();
            self.cx.push(Cx::Forall(v.clone(), rocq_view_type(t, self.names)));
            self.cx.push(Cx::Guard(call.clone()));
            pushed += 2;
            calls.push(call);
        }
        let mut s = self.with_vars(binds, body)?;
        self.flush_guards();
        for _ in 0..pushed {
            self.cx.pop();
        }
        for ((v, _, _, t), call) in lifted.iter().zip(calls).rev() {
            s = format!("(exists {v} : {}, {call} /\\ {s})", rocq_view_type(t, self.names));
        }
        Ok(s)
    }

    /// `f(args) == out` as `f_spec args out`, with calls nested in the
    /// arguments or in `out` lifted to existentials around it.
    fn call_eq(&mut self, f: &str, args: &[Expr], out: &Expr, span: proc_macro2::Span) -> Result<String> {
        let info = self.callee(f).unwrap();
        if info.outputs().len() != 1 {
            return Err(Error::new(span, format!("`{f}` has {} outputs; equating it with a tuple is not supported yet", info.outputs().len())));
        }
        let mut lifted = Vec::new();
        let mut nargs = Vec::new();
        for a in args {
            nargs.push(self.lift_calls(a, &mut lifted)?);
        }
        let nout = self.lift_calls(out, &mut lifted)?;
        let binds = lifted_binds(&lifted);
        let f = f.to_string();
        let out_ty = info.outputs()[0].clone();
        self.wrap_lifted(lifted, &binds, span, |l| {
            let (o, oty) = l.term(&nout)?;
            if oty == SType::Of(out_ty.clone()) || matches!((&oty, &out_ty), (SType::Int, RType::MathInt)) {
                return l.spec_app(&f, &nargs, &o, span);
            }
            // the output is of another type (a machine integer against a
            // mathematical one, say): name it and compare through the views
            let v = l.avoid(format!("v_out{}", l.fresh));
            l.fresh += 1;
            let eq = Expr::new(span, ExprKind::Bin(BinOp::Eq, Box::new(Expr::new(span, ExprKind::Var(v.clone()))), Box::new(nout.clone())));
            let (call, cmp) = l.with_vars(&[(v.clone(), SType::Of(out_ty.clone()))], |l| Ok((l.spec_app(&f, &nargs, &v, span)?, l.prop(&eq)?)))?;
            Ok(format!("(exists {v} : {}, {call} /\\ {cmp})", rocq_view_type(&out_ty, l.names)))
        })
    }

    /// `f_spec a1 … an out`, plus the call-site obligation `f_pre a1 … an`;
    /// for an ambient function, `f a1 … an = ok out` over its Aeneas model.
    pub(crate) fn spec_app(&mut self, f: &str, args: &[Expr], out: &str, span: proc_macro2::Span) -> Result<String> {
        let info = self.callee(f).unwrap();
        let inputs = info.inputs();
        if args.len() != inputs.len() {
            return Err(Error::new(span, format!("`{f}` takes {} arguments, {} given", inputs.len(), args.len())));
        }
        let mut as_ = Vec::new();
        for (a, t) in args.iter().zip(&inputs) {
            as_.push(self.term_as(a, t)?);
        }
        let fl = rocq_decl(f);
        match info {
            Callee::Decl(info) => {
                if has_pre(&info, self.types) {
                    self.guards.push(format!("{fl}_pre {}", as_.join(" ")));
                }
                // a call of a weakly specified callee: its choices are lifted
                // into this declaration, one fresh choice per choice of the
                // callee, a function of this declaration's inputs and of the
                // `for` variables at the call site
                if info.weakly_specified {
                    if info.choices.is_empty() {
                        return Err(Error::new(span, format!("`{f}` is weakly specified and mutually recursive with this declaration; that is not supported")));
                    }
                    let mut lifted = Vec::new();
                    for (cn, ct) in info.choices.clone() {
                        let (_, term) = self.new_choice(&format!("{fl}_{}", cn.trim_end_matches('\'')), &ct);
                        lifted.push(term);
                    }
                    return Ok(format!("{fl}_body {} {} {}", as_.join(" "), lifted.join(" "), out));
                }
                Ok(format!("{fl}_spec {} {}", as_.join(" "), out))
            }
            Callee::Ambient(_) => {
                if !self.ambient_calls.iter().any(|x| x == f) {
                    self.ambient_calls.push(f.to_string());
                }
                let args_s = if as_.is_empty() { String::new() } else { format!(" {}", as_.join(" ")) };
                let (name, fuel) = self.ambient_rocq(f);
                // a model that loops takes fuel: the call returns `out` with
                // enough of it (more fuel never changes an `Ok`)
                Ok(if fuel { format!("(exists fuel : nat, {name} fuel{args_s} = Ok {out})") } else { format!("{name}{args_s} = Ok {out}") })
            }
        }
    }

    fn lift_calls(&mut self, e: &Expr, out: &mut Vec<(String, String, Vec<Expr>, RType)>) -> Result<Expr> {
        let span = e.span;
        let mk = |k: ExprKind| Expr::new(span, k);
        macro_rules! rec {
            ($x:expr) => {
                Box::new(self.lift_calls($x, out)?)
            };
        }
        Ok(match &e.kind {
            ExprKind::Call(f, args) if self.callee(f).is_some() => {
                let info = self.callee(f).unwrap();
                if info.outputs().is_empty() {
                    return Err(Error::new(span, format!("`{f}` is a predicate (a rel without outputs): use it as a statement or a condition, `{f}(..)` or `!{f}(..)`, not inside a value")));
                }
                if info.outputs().len() != 1 {
                    return Err(Error::new(span, format!("`{f}` must have exactly one output to be used as a value")));
                }
                let mut nargs = Vec::new();
                for a in args {
                    nargs.push(self.lift_calls(a, out)?);
                }
                let v = self.avoid(format!("v_call{}", self.fresh));
                self.fresh += 1;
                self.seen_types.push(info.outputs()[0].clone());
                out.push((v.clone(), f.clone(), nargs, info.outputs()[0].clone()));
                mk(ExprKind::Var(v))
            }
            ExprKind::Call(f, _) => return Err(Error::new(span, self.undeclared(f))),
            ExprKind::Bin(op, l, r) => mk(ExprKind::Bin(*op, rec!(l), rec!(r))),
            ExprKind::Not(x) => mk(ExprKind::Not(rec!(x))),
            ExprKind::Neg(x) => mk(ExprKind::Neg(rec!(x))),
            ExprKind::Cast(x, t) => mk(ExprKind::Cast(rec!(x), t.clone())),
            ExprKind::Field(x, f) => mk(ExprKind::Field(rec!(x), f.clone())),
            ExprKind::Ctor(c, args) => {
                let mut v = Vec::new();
                for a in args {
                    v.push(self.lift_calls(a, out)?);
                }
                mk(ExprKind::Ctor(c.clone(), v))
            }
            ExprKind::Variant { enum_name, variant, fields } => {
                let mut v = Vec::new();
                for (n, a) in fields {
                    v.push((n.clone(), self.lift_calls(a, out)?));
                }
                mk(ExprKind::Variant { enum_name: enum_name.clone(), variant: variant.clone(), fields: v })
            }
            ExprKind::In(a, b) => mk(ExprKind::In(rec!(a), rec!(b))),
            ExprKind::InRange(a, f) => mk(ExprKind::InRange(rec!(a), f.clone())),
            ExprKind::InDomain(a, f) => mk(ExprKind::InDomain(rec!(a), f.clone())),
            ExprKind::Index(a, b) => mk(ExprKind::Index(rec!(a), rec!(b))),
            ExprKind::Slice(a, b, c) => mk(ExprKind::Slice(rec!(a), rec!(b), rec!(c))),
            ExprKind::IfVal(a, b, c) => mk(ExprKind::IfVal(rec!(a), rec!(b), rec!(c))),
            ExprKind::Method(m) => {
                // calls inside vocabulary methods are lifted too, except under binders
                let m2 = match &**m {
                    Method::Len(x) => Method::Len(*rec!(x)),
                    Method::IsEmpty(x) => Method::IsEmpty(*rec!(x)),
                    Method::Contains(a, b) => Method::Contains(*rec!(a), *rec!(b)),
                    Method::Sum(x) => Method::Sum(*rec!(x)),
                    Method::First(x) => Method::First(*rec!(x)),
                    Method::Last(x) => Method::Last(*rec!(x)),
                    Method::Abs(x) => Method::Abs(*rec!(x)),
                    Method::Min(a, b) => Method::Min(*rec!(a), *rec!(b)),
                    Method::Max(a, b) => Method::Max(*rec!(a), *rec!(b)),
                    Method::Pow(a, b) => Method::Pow(*rec!(a), *rec!(b)),
                    Method::IsSome(x) => Method::IsSome(*rec!(x)),
                    Method::IsNone(x) => Method::IsNone(*rec!(x)),
                    Method::Unwrap(x) => Method::Unwrap(*rec!(x)),
                    Method::AsBytes(x) => Method::AsBytes(*rec!(x)),
                    Method::MapGet(a, b) => Method::MapGet(*rec!(a), *rec!(b)),
                    Method::ContainsKey(a, b) => Method::ContainsKey(*rec!(a), *rec!(b)),
                    Method::BitCount(k, x) => Method::BitCount(*k, *rec!(x)),
                    Method::Rotate(l, a, b) => Method::Rotate(*l, *rec!(a), *rec!(b)),
                    Method::Wrapping(op, a, b) => Method::Wrapping(*op, *rec!(a), *rec!(b)),
                    Method::ListLit(xs) => Method::ListLit(xs.iter().map(|x| self.lift_calls(x, out)).collect::<Result<_>>()?),
                    Method::Concat(xs) => Method::Concat(xs.iter().map(|x| self.lift_calls(x, out)).collect::<Result<_>>()?),
                    Method::MapSet(a, b, c) => Method::MapSet(*rec!(a), *rec!(b), *rec!(c)),
                    Method::MapConst(x) => Method::MapConst(*rec!(x)),
                    other => other.clone(),
                };
                mk(ExprKind::Method(Box::new(m2)))
            }
            _ => e.clone(),
        })
    }

    // ------------------------------------------------------------ propositions

    pub(crate) fn prop(&mut self, e: &Expr) -> Result<String> {
        let span = e.span;
        let err = |m: String| Err(Error::new(span, m));
        Ok(match &e.kind {
            ExprKind::Bool(true) => "True".into(),
            ExprKind::Bool(false) => "False".into(),
            ExprKind::Not(x) => format!("~({})", self.prop(x)?),
            // the right operand is read under the left's truth (resp. falsity), as Rust's
            // short-circuit operators are: its partial operations need only be defined there
            ExprKind::Bin(op @ (BinOp::And | BinOp::Or), l, r) => {
                let lp = self.prop(l)?;
                let pending = std::mem::take(&mut self.guards);
                self.cx.push(Cx::Guard(if *op == BinOp::And { lp.clone() } else { format!("~({lp})") }));
                let rr = self.prop(r);
                self.flush_guards();
                self.cx.pop();
                self.guards = pending;
                let rp = rr?;
                if *op == BinOp::And { format!("({lp} /\\ {rp})") } else { format!("({lp} \\/ {rp})") }
            }
            ExprKind::Bin(op, l, r) if matches!(op, BinOp::Eq | BinOp::Ne) && (is_proplike(l) || is_proplike(r)) => {
                // `b == (proposition)` for a boolean b: `(b = true <-> P)`
                let (bside, pside) = if is_proplike(r) { (l, r) } else { (r, l) };
                let bp = self.prop(bside)?;
                let pp = self.prop(pside)?;
                let iff = format!("({bp} <-> {pp})");
                if *op == BinOp::Eq { iff } else { format!("~{iff}") }
            }
            ExprKind::Bin(op, l, r) if op.is_cmp() => {
                let (lt, lty) = self.term(l)?;
                let (rt, rty) = self.term(r)?;
                let numeric = |t: &SType| matches!(t, SType::Int) || matches!(t, SType::Of(RType::Int { .. })) || matches!(t, SType::Of(RType::MathInt));
                let is_char = |t: &SType| matches!(t, SType::Of(RType::Char));
                // `r == Some(e)` with `r: Option<usize>` (any machine integer) and `e` a
                // number of the specification (Z): compare in Z, `option_map` of the
                // integer view against `Some e` (the plain `r = Some e` mixes
                // `option usize` with `option Z` and does not elaborate)
                let some_num = |me: &mut Self, x: &Expr| -> Result<Option<String>> {
                    match &x.kind {
                        ExprKind::Ctor(c, args) if c == "Some" && args.len() == 1 => {
                            // `term` above lowered the argument once, guards and all: the views
                            // taken here (`term` for its type, `num` for Z) add none again
                            let n = me.guards.len();
                            let (at, aty) = me.term(&args[0])?;
                            // a numeral too: Rocq reads `Some 0` as an `option Z`
                            let _ = at;
                            let r = if matches!(aty, SType::Int | SType::Of(RType::MathInt)) {
                                Ok(Some(format!("(Some {})", me.num(&args[0])?)))
                            } else {
                                Ok(None)
                            };
                            for g in me.guards.split_off(n) {
                                if !me.guards.contains(&g) {
                                    me.guards.push(g);
                                }
                            }
                            r
                        }
                        _ => Ok(None),
                    }
                };
                let opt_int = |t: &SType| match t {
                    SType::Of(RType::Option(inner)) if matches!(**inner, RType::Int { .. }) => Some((**inner).clone()),
                    _ => None,
                };
                let mut mixed = None;
                if matches!(op, BinOp::Eq | BinOp::Ne) {
                    if let Some(inner) = opt_int(&lty) {
                        if let Some(s) = some_num(self, r)? {
                            mixed = Some((format!("(option_map (fun x => {}) {})", self.as_num("x".into(), &SType::Of(inner)), paren(&lt)), s));
                        }
                    } else if let Some(inner) = opt_int(&rty) {
                        if let Some(s) = some_num(self, l)? {
                            mixed = Some((s, format!("(option_map (fun x => {}) {})", self.as_num("x".into(), &SType::Of(inner)), paren(&rt))));
                        }
                    }
                }
                // numbers compare by value (machine integers through `to_Z`, which
                // `lia` reads), whatever their types
                let (ls, rs) = if let Some(p) = mixed {
                    p
                } else if numeric(&lty) && numeric(&rty) {
                    (self.as_num(lt, &lty), self.as_num(rt, &rty))
                } else if is_char(&lty) || is_char(&rty) {
                    return err("`char` is not supported by the Rocq backend yet".into());
                } else if matches!(op, BinOp::Eq | BinOp::Ne) {
                    (lt, rt)
                } else {
                    return err("ordering comparison on non-numeric values".into());
                };
                let sym = match op {
                    BinOp::Eq => "=",
                    BinOp::Ne => "<>",
                    BinOp::Lt => "<",
                    BinOp::Le => "<=",
                    BinOp::Gt => ">",
                    BinOp::Ge => ">=",
                    _ => unreachable!(),
                };
                format!("{ls} {sym} {rs}")
            }
            ExprKind::In(x, s) => {
                let (st, sty) = self.term(s)?;
                // the element is written at the sequence's element type: a
                // literal (or a constant) `47` in a `&[u8]` is `47%u8`
                let elem = match &sty {
                    SType::Of(RType::Seq(elem, _)) => elem.as_ref().clone(),
                    _ => return err("`in` needs a sequence on the right".into()),
                };
                format!("List.In {} {}", paren(&self.member(x, &elem)?), paren(&self.member_seq(x, &elem, &st)?))
            }
            ExprKind::InRange(x, f) => {
                let info = match self.decls.get(f) {
                    Some(i) => i.clone(),
                    None => return err(format!("`range({f})`: unknown function")),
                };
                if info.outputs.len() != 1 {
                    return err(format!("`range({f})`: `{f}` must have exactly one output"));
                }
                let (xt, _) = self.term(x)?;
                let as_: Vec<String> = (0..info.inputs.len()).map(|i| self.avoid(format!("a{i}"))).collect();
                let bs: Vec<String> = info.inputs.iter().zip(&as_).map(|(t, a)| format!("({a} : {})", rocq_view_type(t, self.names))).collect();
                format!("(exists {}, {}_spec {} {})", bs.join(" "), rocq_decl(f), as_.join(" "), paren(&xt))
            }
            ExprKind::InDomain(x, f) => {
                let info = match self.decls.get(f) {
                    Some(i) => i.clone(),
                    None => return err(format!("`domain({f})`: unknown function")),
                };
                if info.inputs.len() != 1 {
                    return err(format!("`domain({f})`: only unary functions are supported"));
                }
                let xt = self.term_as(x, &info.inputs[0])?;
                let fl = rocq_decl(f);
                let pre = if has_pre(&info, self.types) { format!("{fl}_pre {xt}") } else { "True".into() };
                if info.total {
                    pre
                } else {
                    let on: Vec<String> = (0..info.outputs.len()).map(|i| self.avoid(format!("o{i}"))).collect();
                    let os: Vec<String> = info.outputs.iter().zip(&on).map(|(t, o)| format!("({o} : {})", rocq_view_type(t, self.names))).collect();
                    format!("({pre} /\\ exists {}, {fl}_spec {xt} {})", os.join(" "), on.join(" "))
                }
            }
            ExprKind::Method(m) => match &**m {
                Method::IsEmpty(s) => format!("Z.of_nat (List.length {}) = 0", paren(&self.listlike(s)?)),
                Method::ContainsKey(..) => return err("`HashMap` is not supported by the Rocq backend yet".into()),
                Method::Contains(s, x) => {
                    let (st, et) = self.seq(s)?;
                    // the element at the sequence's element type: a literal
                    // or constant `47` in a `&[u8]` is `47%u8`
                    let (xt, sq) = match &et {
                        SType::Of(rt) => (self.member(x, &rt.clone())?, self.member_seq(x, &rt.clone(), &st)?),
                        _ => (self.term(x)?.0, st),
                    };
                    format!("List.In {} {}", paren(&xt), paren(&sq))
                }
                Method::All { seq, var, pred } => {
                    let (st, et) = self.seq(seq)?;
                    let tl = stype_rocq(&et, self.names);
                    let (v, p) = self.under_elem(var, et, &st, pred)?;
                    format!("(forall {v} : {tl}, List.In {v} {} -> {p})", paren(&st))
                }
                Method::Any { seq, var, pred } => {
                    let (st, et) = self.seq(seq)?;
                    let tl = stype_rocq(&et, self.names);
                    let (v, p) = self.under_elem(var, et, &st, pred)?;
                    format!("(exists {v} : {tl}, List.In {v} {} /\\ {p})", paren(&st))
                }
                Method::RangeAll { lo, hi, var, pred } => {
                    let lo_t = self.num(lo)?;
                    let hi_t = self.num(hi)?;
                    let v = rocq_ident(var);
                    let cond = format!("{lo_t} <= {v} /\\ {v} < {hi_t}");
                    let p = self.under_binders(&[(var.clone(), v.clone(), SType::Int)], "Z", &cond, pred)?;
                    format!("(forall {v} : Z, {lo_t} <= {v} -> {v} < {hi_t} -> {p})")
                }
                Method::RangeAny { lo, hi, var, pred } => {
                    let lo_t = self.num(lo)?;
                    let hi_t = self.num(hi)?;
                    let v = rocq_ident(var);
                    let cond = format!("{lo_t} <= {v} /\\ {v} < {hi_t}");
                    let p = self.under_binders(&[(var.clone(), v.clone(), SType::Int)], "Z", &cond, pred)?;
                    format!("(exists {v} : Z, {lo_t} <= {v} /\\ {v} < {hi_t} /\\ {p})")
                }
                Method::Windows2All { seq, var, pred } => {
                    let (st, et) = self.seq(seq)?;
                    // `w[0]` and `w[1]` are two fresh variables, read like the
                    // element of `all` (relations lifted inside, partial
                    // operations owed for every adjacent pair)
                    let a = self.avoid(format!("{var}0"));
                    let b = self.avoid(format!("{var}1"));
                    let pred2 = subst_window(pred, var, &a, &b);
                    let tl = stype_rocq(&et, self.names);
                    let binds = [(a.clone(), rocq_ident(&a), et.clone()), (b.clone(), rocq_ident(&b), et)];
                    let p = self.under_binders(&binds, &tl, &format!("List.In ({}, {}) (List.combine {st} (List.tl {st}))", rocq_ident(&a), rocq_ident(&b), st = paren(&st)), &pred2)?;
                    format!("djinn_chain (fun ({} {} : {tl}) => {p}) {}", rocq_ident(&a), rocq_ident(&b), paren(&st))
                }
                Method::IsSome(o) => format!("djinn_is_some {} = true", paren(&self.term(o)?.0)),
                Method::IsNone(o) => format!("djinn_is_some {} = false", paren(&self.term(o)?.0)),
                _ => {
                    let (t, ty) = self.term(e)?;
                    return self.bool_prop(t, &ty, span);
                }
            },
            ExprKind::Call(f, _) if self.decls.contains_key(f) => {
                return err(format!("a call to `{f}` in a nested position needs the statement-level form; this is a bug in lifting"));
            }
            _ => {
                let (t, ty) = self.term(e)?;
                return self.bool_prop(t, &ty, span);
            }
        })
    }

    /// The two branches of a split value-`if` with the condition `c`. The
    /// condition's own calls are lifted around the split, as around an `if`
    /// that is not split — `exists v, p_spec x v /\\ ((v -> …) /\\ (~v -> …))`, never the
    /// statement reading `p_spec x true -> …`.
    fn split_stmt(&mut self, c: &Expr, then: Vec<Stmt>, els: Vec<Stmt>, span: proc_macro2::Span) -> Result<String> {
        let mut lifted = Vec::new();
        let c2 = self.lift_calls(c, &mut lifted)?;
        let s = Stmt { span, kind: StmtKind::If { cond: c2, then, els: Some(els) } };
        if lifted.is_empty() {
            return self.stmt(&s);
        }
        let binds = lifted_binds(&lifted);
        self.wrap_lifted(lifted, &binds, span, |l| l.stmt(&s))
    }

    /// The predicate of `s.iter().all(|x| pred)` and kin, for an element
    /// `x` of `s` (`st`): read as a constraint, so that relations it calls are
    /// lifted inside it, and its well-formedness items are stated for every
    /// element.
    /// Returns the element's Rocq name and the predicate.
    fn under_elem(&mut self, var: &str, et: SType, st: &str, pred: &Expr) -> Result<(String, String)> {
        let v = rocq_ident(var);
        let tl = stype_rocq(&et, self.names);
        let p = self.under_binders(&[(var.to_string(), v.clone(), et)], &tl, &format!("List.In {v} {}", paren(st)), pred)?;
        Ok((v, p))
    }

    /// `pred` read as a constraint for the variables `binds` (source name,
    /// Rocq name, type; Rocq type `tl`) of which `member` holds: its
    /// well-formedness items are stated `forall binds, member -> …`.
    fn under_binders(&mut self, binds: &[(String, String, SType)], tl: &str, member: &str, pred: &Expr) -> Result<String> {
        self.flush_guards();
        for (_, v, _) in binds {
            self.cx.push(Cx::Forall(v.clone(), tl.to_string()));
            self.binders.push((v.clone(), tl.to_string()));
        }
        self.cx.push(Cx::Guard(member.to_string()));
        let r = self.with_env(binds, |l| {
            let p = l.constraint_inner(pred)?;
            l.flush_guards();
            Ok(p)
        });
        self.cx.pop();
        for _ in binds {
            self.binders.pop();
            self.cx.pop();
        }
        r
    }

    /// The first value-`if` of `e` (outside closures) whose branches call
    /// relations: its condition and `e` with the `if` replaced by each branch.
    fn split_if(&self, e: &Expr) -> Option<(Expr, Expr, Expr)> {
        // not through `&&`, `||`, `!` or `b == (P)`: `constraint_inner` reads
        // those itself and splits each operand under its guard (a split here
        // would state the condition's guards outside that context)
        match &e.kind {
            ExprKind::Bin(BinOp::And | BinOp::Or, _, _) | ExprKind::Not(_) => return None,
            ExprKind::Bin(BinOp::Eq | BinOp::Ne, l, r) if is_proplike(l) || is_proplike(r) => return None,
            _ => {}
        }
        let calls = |x: &Expr| x.any(&|y| matches!(&y.kind, ExprKind::Call(f, _) if self.callee(f).is_some()));
        if let ExprKind::IfVal(c, a, b) = &e.kind {
            if calls(a) || calls(b) {
                return Some(((**c).clone(), (**a).clone(), (**b).clone()));
            }
        }
        let mut found: Option<(usize, (Expr, Expr, Expr))> = None;
        let mut i = 0;
        e.map_children(&mut |ch| {
            if found.is_none() {
                if let Some(s) = self.split_if(ch) {
                    found = Some((i, s));
                }
            }
            i += 1;
            ch.clone()
        });
        let (k, (c, a, b)) = found?;
        let with = |r: &Expr| {
            let mut j = 0;
            e.map_children(&mut |ch| {
                let x = if j == k { r.clone() } else { ch.clone() };
                j += 1;
                x
            })
        };
        Some((c, with(&a), with(&b)))
    }

    /// Is `x` a mathematical integer (not a literal) tested against a sequence of machine
    /// integers? Then membership is stated through the elements' values.
    fn by_value(&mut self, x: &Expr, elem: &RType) -> Result<bool> {
        if !matches!(elem, RType::Int { .. }) {
            return Ok(false);
        }
        // a probe: its guards are pushed again when `x` is lowered for real
        let saved = self.guards.len();
        let saved_wf = self.wf.len();
        let r = self.term(x);
        self.guards.truncate(saved);
        self.wf.truncate(saved_wf);
        let (xt, xty) = r?;
        let literal = xt.chars().all(|c| c.is_ascii_digit());
        Ok(matches!(xty, SType::Int | SType::Of(RType::MathInt)) && (!literal || !fits(&xt, elem)))
    }

    /// The element side of `x in s` / `s.contains(&x)`.
    fn member(&mut self, x: &Expr, elem: &RType) -> Result<String> {
        if self.by_value(x, elem)? {
            Ok(self.term(x)?.0)
        } else {
            self.term_as(x, elem)
        }
    }

    /// The sequence side: the elements' values when `x` is a mathematical integer.
    fn member_seq(&mut self, x: &Expr, elem: &RType, st: &str) -> Result<String> {
        if self.by_value(x, elem)? {
            let y = self.as_num("y".into(), &SType::Of(elem.clone()));
            Ok(format!("(List.map (fun y => {y}) {})", paren(st)))
        } else {
            Ok(st.to_string())
        }
    }

    fn bool_prop(&self, t: String, ty: &SType, span: proc_macro2::Span) -> Result<String> {
        if *ty == SType::Of(RType::Bool) {
            Ok(format!("{t} = true"))
        } else {
            Err(Error::new(span, format!("`{t}` is not a boolean constraint")))
        }
    }

    // ------------------------------------------------------------------ terms

    pub(crate) fn as_num(&self, t: String, ty: &SType) -> String {
        match ty {
            SType::Int | SType::Of(RType::MathInt) => t,
            SType::Of(RType::Int { .. }) => to_z(&t),
            _ => t,
        }
    }

    pub(crate) fn num(&mut self, e: &Expr) -> Result<String> {
        let (t, ty) = self.term(e)?;
        match ty {
            SType::Int | SType::Of(RType::Int { .. }) | SType::Of(RType::MathInt) => Ok(self.as_num(t, &ty)),
            _ => Err(Error::new(e.span, format!("`{t}` is not a number"))),
        }
    }

    /// A numeric term, and whether it is non-negative by construction (`true`):
    /// an unsigned machine value, a literal, or a bit operation on such.
    /// Bit operations lower to `Z.land`, `Z.lor`, `Z.lxor`, `Z.shiftl` and
    /// `Z.shiftr` on non-negative values (what the Lean backend's `Nat`
    /// operations mean). A shift of any other integer is `a * 2^n` or the floor
    /// division `a / 2^n` (an arithmetic shift).
    fn natish(&mut self, e: &Expr) -> Result<(String, bool)> {
        match &e.kind {
            ExprKind::Bin(op @ (BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor), l, r) => {
                let a = self.nat_operand(l)?;
                let b = self.nat_operand(r)?;
                let f = match op {
                    BinOp::BitAnd => "Z.land",
                    BinOp::BitOr => "Z.lor",
                    _ => "Z.lxor",
                };
                Ok((format!("({f} {} {})", paren(&a), paren(&b)), true))
            }
            ExprKind::Bin(op @ (BinOp::Shl | BinOp::Shr), l, r) => {
                let (a, nat) = self.natish(l)?;
                let k = self.nat_operand(r)?;
                let shl = *op == BinOp::Shl;
                Ok(if nat {
                    (format!("({} {} {})", if shl { "Z.shiftl" } else { "Z.shiftr" }, paren(&a), paren(&k)), true)
                } else {
                    (format!("({} {} 2 ^ {})", paren(&a), if shl { "*" } else { "/" }, paren(&k)), false)
                })
            }
            ExprKind::Method(m) if matches!(&**m, Method::BitCount(..) | Method::Rotate(..)) => Err(Error::new(e.span, "bit counts and rotations are not supported by the Rocq backend yet")),
            _ => {
                let (t, ty) = self.term(e)?;
                match &ty {
                    SType::Of(RType::Int { signed: false, .. }) => Ok((to_z(&t), true)),
                    SType::Int if is_lit(&t) => Ok((t, true)),
                    SType::Int | SType::Of(RType::Int { .. }) | SType::Of(RType::MathInt) => Ok((self.as_num(t, &ty), false)),
                    _ => Err(Error::new(e.span, format!("`{t}` is not a number"))),
                }
            }
        }
    }

    /// The receiver of a method whose meaning depends on the width: a machine
    /// integer, or any integer cast to one (`e as u32`). Its value as a `Z`,
    /// and its signedness and width.
    fn machine_int(&mut self, e: &Expr, what: &str) -> Result<(String, (bool, u32))> {
        if let ExprKind::Cast(inner, RType::Int { signed, bits }) = &e.kind {
            let v = self.num(inner)?;
            return Ok((v, (*signed, *bits)));
        }
        let (t, ty) = self.term(e)?;
        match ty {
            SType::Of(RType::Int { signed, bits }) => Ok((self.as_num(t, &ty), (signed, bits))),
            _ => Err(Error::new(e.span, format!("{what} need a machine integer: a parameter, field or element of an integer type, or a cast (`e as u32`); `{t}` is a mathematical integer, which has no width"))),
        }
    }

    /// An operand of `&`, `|`, `^` or a shift amount: anything not
    /// non-negative by construction must be (a well-formedness guard).
    fn nat_operand(&mut self, e: &Expr) -> Result<String> {
        let (t, nat) = self.natish(e)?;
        if !nat {
            self.guards.push(format!("0 <= {t}"));
        }
        Ok(t)
    }

    pub(crate) fn seq(&mut self, e: &Expr) -> Result<(String, SType)> {
        let (t, ty) = self.term(e)?;
        match ty {
            SType::Of(RType::Seq(el, _)) => Ok((t, SType::Of(*el))),
            SType::Of(RType::Map(..)) => Err(Error::new(e.span, format!("`{t}` is a map: use `.get(&k)`, `.contains_key(&k)`, `.len()`, `.is_empty()`"))),
            _ => Err(Error::new(e.span, format!("`{t}` is not a sequence"))),
        }
    }

    /// A sequence, as the list it is viewed as.
    fn listlike(&mut self, e: &Expr) -> Result<String> {
        let (t, ty) = self.term(e)?;
        match ty {
            SType::Of(RType::Seq(..)) => Ok(t),
            _ => Err(Error::new(e.span, format!("`{t}` is not a sequence"))),
        }
    }

    /// A term expected to have Rust type `t` (used for call arguments).
    pub(crate) fn term_as(&mut self, e: &Expr, t: &RType) -> Result<String> {
        let (s, ty) = self.term(e)?;
        match (&ty, t) {
            (SType::Of(RType::Seq(..)), RType::Seq(..)) => Ok(s),
            (SType::Int, RType::MathInt) | (SType::Of(RType::MathInt), RType::MathInt) => Ok(s),
            (SType::Of(RType::Int { .. }), RType::MathInt) => Ok(self.as_num(s, &ty)),
            // a literal is written as a scalar of the expected type; any other
            // mathematical integer has no canonical machine value
            (SType::Int, RType::Int { .. }) if s.chars().all(|c| c.is_ascii_digit()) && !fits(&s, t) => {
                Err(Error::new(e.span, format!("`{s}` does not fit in `{}`", rust_type(t))))
            }
            (SType::Int, RType::Int { signed, bits }) if is_lit(&s) => Ok(scalar_lit(&s, *signed, *bits)),
            (SType::Int, RType::Int { .. }) => Err(Error::new(e.span, format!("`{s}`: a machine integer is expected, got a mathematical integer (declare the parameter as `int` in a `rel`)"))),
            _ => Ok(s),
        }
    }

    /// A constant of the specification file, as a literal term.
    fn constant(&mut self, v: &str, span: proc_macro2::Span) -> Result<(String, SType)> {
        let c = self.types.consts.get(v).cloned().ok_or_else(|| {
            Error::new(span, format!("unknown constant `{v}`: constants used in specifications must be literal `const` items of the specification file: integers, booleans, chars, strings, or arrays of integer literals (`&[u32]`, `[i16; N]`)"))
        })?;
        if c.table.is_some() {
            return Err(Error::new(span, format!("`{v}` is an array constant: tables are not supported by the Rocq backend yet")));
        }
        self.term(&c.value)
    }

    pub(crate) fn term(&mut self, e: &Expr) -> Result<(String, SType)> {
        let span = e.span;
        let err = |m: String| Err(Error::new(span, m));
        Ok(match &e.kind {
            ExprKind::Int(s) => (s.clone(), SType::Int),
            ExprKind::Bool(b) => (b.to_string(), SType::Of(RType::Bool)),
            ExprKind::Char(_) => return err("`char` is not supported by the Rocq backend yet".into()),
            ExprKind::Str(_) => return err("string literals are not supported by the Rocq backend yet".into()),
            ExprKind::Var(v) => {
                let name = if self.pre_scope && self.muts.contains(v) { format!("{v}_old") } else { v.clone() };
                match self.env.get(&name) {
                    Some((t, ty)) => (t.clone(), ty.clone()),
                    None => {
                        if v.chars().next().map(|c| c.is_uppercase()).unwrap_or(false) {
                            return self.constant(v, span);
                        }
                        return err(format!("unknown variable `{v}`"));
                    }
                }
            }
            ExprKind::Old(v) => {
                let name = format!("{v}_old");
                match self.env.get(&name) {
                    Some((t, ty)) => (t.clone(), ty.clone()),
                    None => return err(format!("`old({v})`: not a `&mut` parameter")),
                }
            }
            ExprKind::Neg(x) => (format!("(-{})", self.num(x)?), SType::Int),
            ExprKind::Cast(x, to) => {
                let (t, ty) = self.term(x)?;
                match (&ty, to) {
                    (SType::Int | SType::Of(RType::Int { .. }) | SType::Of(RType::MathInt), RType::Int { .. }) => (self.as_num(t, &ty), SType::Int),
                    _ => return err("unsupported cast: the Rocq backend casts integers to integers (no overflow in the specification)".into()),
                }
            }
            ExprKind::Bin(op, _, _) if op.is_bits() => {
                (self.natish(e)?.0, SType::Int)
            }
            ExprKind::Bin(op, l, r) if op.is_arith() => {
                let a = self.num(l)?;
                let b = self.num(r)?;
                let t = match op {
                    BinOp::Add => format!("({a} + {b})"),
                    BinOp::Sub => format!("({a} - {b})"),
                    BinOp::Mul => format!("({a} * {b})"),
                    // Euclidean, as in the other backends (`Vocab.v`)
                    BinOp::Div | BinOp::Rem => {
                        self.guards.push(format!("{b} <> 0"));
                        format!("({} {} {})", if *op == BinOp::Div { "djinn_div" } else { "djinn_mod" }, paren(&a), paren(&b))
                    }
                    _ => unreachable!(),
                };
                (t, SType::Int)
            }
            ExprKind::Ctor(c, args) => {
                let mut ts = Vec::new();
                let mut tys = Vec::new();
                for a in args {
                    let (t, ty) = self.term(a)?;
                    ts.push(if is_atom(&t) { t } else { format!("({t})") });
                    tys.push(ty);
                }
                let inner = |tys: &[SType]| -> RType {
                    match tys.first() {
                        Some(SType::Of(t)) => t.clone(),
                        _ => RType::Named("_".into()),
                    }
                };
                match c.as_str() {
                    "None" => ("None".into(), SType::Of(RType::Option(Box::new(RType::Named("_".into()))))),
                    "Some" => (format!("(Some {})", ts.join(" ")), SType::Of(RType::Option(Box::new(inner(&tys))))),
                    "Ok" => (format!("({} {})", result_ctor("Ok", self.names), ts.join(" ")), SType::Of(RType::Result(Box::new(inner(&tys)), Box::new(RType::Named("_".into()))))),
                    "Err" => (format!("({} {})", result_ctor("Err", self.names), ts.join(" ")), SType::Of(RType::Result(Box::new(RType::Named("_".into())), Box::new(inner(&tys))))),
                    _ => unreachable!(),
                }
            }
            ExprKind::Variant { enum_name, variant, fields } if variant.is_empty() => {
                // `S { f: e, .. }`: a struct value, missing fields from `..base`
                let sdef = self.types.structs.get(enum_name).cloned().ok_or_else(|| Error::new(span, format!("`{enum_name}` is not a struct declared in the specification file")))?;
                self.uses_types = true;
                let ghost = self.types.ghost.contains(enum_name);
                let base = match fields.iter().find(|(n, _)| n.as_deref() == Some("..")) {
                    Some((_, b)) => {
                        let (bt, bty) = self.term(b)?;
                        if !matches!(&bty, SType::Of(RType::Named(n)) if n == enum_name) {
                            return Err(Error::new(b.span, format!("`..base` must be a `{enum_name}`")));
                        }
                        Some(bt)
                    }
                    None => None,
                };
                for (n, fe) in fields {
                    let n = n.as_deref().unwrap_or_default();
                    if n != ".." && !sdef.fields.iter().any(|(m, _)| m == n) {
                        return Err(Error::new(fe.span, format!("`{enum_name}` has no field `{n}`")));
                    }
                }
                let mut ts = Vec::new();
                for (fname, fty) in &sdef.fields {
                    match fields.iter().find(|(n, _)| n.as_deref() == Some(fname.as_str())) {
                        Some((_, fe)) => ts.push(if ghost { self.ghost_value(fe, fty)? } else { self.aeneas_value(fe, fty)? }),
                        None => match &base {
                            Some(b) => ts.push(format!("({} {})", rocq_field(enum_name, fname, self.names), paren(b))),
                            None => return err(format!("field `{fname}` of `{enum_name}` is missing (or give `..base`)")),
                        },
                    }
                }
                let c = rocq_mk(enum_name, self.names);
                (format!("({c} {})", ts.iter().map(|t| paren(t)).collect::<Vec<_>>().join(" ")), SType::Of(RType::Named(enum_name.clone())))
            }
            ExprKind::Variant { enum_name, variant, fields } => {
                let edef = self.types.enums.get(enum_name).cloned().ok_or_else(|| Error::new(span, format!("`{enum_name}` is not an enum declared in the specification file")))?;
                let vdef = edef.variants.iter().find(|v| &v.name == variant).ok_or_else(|| Error::new(span, format!("`{enum_name}` has no variant `{variant}`")))?;
                self.uses_types = true;
                if fields.len() != vdef.fields.len() {
                    return err(format!("`{enum_name}::{variant}` has {} field(s), {} given", vdef.fields.len(), fields.len()));
                }
                // arguments in declaration order
                let mut ordered: Vec<Option<&Expr>> = vec![None; vdef.fields.len()];
                for (k, (fname, fe)) in fields.iter().enumerate() {
                    let i = match fname {
                        None => k,
                        Some(f) => vdef.fields.iter().position(|(n, _)| n.as_deref() == Some(f.as_str())).ok_or_else(|| Error::new(fe.span, format!("`{enum_name}::{variant}` has no field `{f}`")))?,
                    };
                    ordered[i] = Some(fe);
                }
                let mut ts = Vec::new();
                for (fe, (_, fty)) in ordered.iter().zip(&vdef.fields) {
                    let fe = fe.ok_or_else(|| Error::new(span, "a field is missing from the constructor expression"))?;
                    ts.push(if self.types.ghost.contains(enum_name) { self.ghost_value(fe, fty)? } else { self.aeneas_value(fe, fty)? });
                }
                let c = rocq_ctor(enum_name, variant, self.names);
                let t = if ts.is_empty() { c } else { format!("({c} {})", ts.iter().map(|t| paren(t)).collect::<Vec<_>>().join(" ")) };
                (t, SType::Of(RType::Named(enum_name.clone())))
            }
            ExprKind::Field(x, f) => {
                let (t, ty) = self.term(x)?;
                let sname = match &ty {
                    SType::Of(RType::Named(n)) => n.clone(),
                    _ => return err(format!("`.{f}`: field access needs a struct value")),
                };
                let sdef = self.types.structs.get(&sname).cloned().ok_or_else(|| Error::new(span, format!("`{sname}` is not a struct declared in the specification file (enum fields are bound by `match` patterns)")))?;
                let (_, fty) = sdef.fields.iter().find(|(n, _)| n == f).ok_or_else(|| Error::new(span, format!("`{sname}` has no field `{f}`")))?;
                self.uses_types = true;
                let proj = format!("({} {})", rocq_field(&sname, f, self.names), paren(&t));
                if self.types.ghost.contains(&sname) {
                    (proj, SType::Of(fty.clone()))
                } else {
                    (rocq_view_term(&format!("{}.({})", paren(&t), rocq_field(&sname, f, self.names)), fty, self.names), SType::Of(fty.clone()))
                }
            }
            ExprKind::Index(s, i) if matches!(self.peek_type(s), Some(RType::Stream(_))) => {
                // `s[i]` of a stream: `s (Z.to_nat i)`, for `0 <= i`
                let (st, sty) = self.term(s)?;
                let SType::Of(RType::Stream(et)) = sty else { unreachable!() };
                let n = self.num(i)?;
                if !is_lit(&n) {
                    self.guards.push(format!("0 <= {n}"));
                }
                (format!("({} (Z.to_nat {}))", paren(&st), paren(&n)), SType::Of(*et))
            }
            ExprKind::Index(s, i) if matches!(self.peek_type(s), Some(RType::Fun(..))) => {
                // `m[k]` of a total map: `m k`
                let (mt, mty) = self.term(s)?;
                let SType::Of(RType::Fun(kt, vt)) = mty else { unreachable!() };
                let k = self.key_term(i, &kt)?;
                (format!("({} {})", paren(&mt), paren(&k)), SType::Of(*vt))
            }
            ExprKind::Index(s, i) => {
                let (st, et) = self.seq(s)?;
                let (it, ity) = self.term(i)?;
                if !matches!(ity, SType::Int | SType::Of(RType::Int { .. } | RType::MathInt)) {
                    return err("index must be an integer".into());
                }
                let n = self.as_num(it, &ity);
                let len = format!("Z.of_nat (List.length {})", paren(&st));
                let unsigned = matches!(ity, SType::Of(RType::Int { signed: false, .. }));
                self.guards.push(if unsigned || is_lit(&n) { format!("{n} < {len}") } else { format!("0 <= {n} /\\ {n} < {len}") });
                (format!("(djinn_at {} {})", paren(&st), paren(&n)), et)
            }
            ExprKind::Slice(s, a, b) => {
                let (st, et) = self.seq(s)?;
                let a = self.num(a)?;
                let b = self.num(b)?;
                self.guards.push(format!("0 <= {a} /\\ {a} <= {b} /\\ {b} <= Z.of_nat (List.length {})", paren(&st)));
                let elem = match et {
                    SType::Of(t) => t,
                    SType::Int => unreachable!(),
                };
                (format!("(djinn_range {} {} {})", paren(&st), paren(&a), paren(&b)), SType::Of(RType::Seq(Box::new(elem), SeqKind::Slice)))
            }
            ExprKind::IfVal(c, a, b) => {
                let cp = self.prop(c)?;
                // each branch's partial operations need only be defined
                // where it is taken
                self.flush_guards();
                self.cx.push(Cx::Guard(cp.clone()));
                let ra = self.term(a);
                self.flush_guards();
                self.cx.pop();
                let (at, aty) = ra?;
                self.cx.push(Cx::Guard(format!("~({cp})")));
                let rb = self.term(b);
                self.flush_guards();
                self.cx.pop();
                let (bt, bty) = rb?;
                if aty == bty && aty != SType::Int {
                    (format!("(if djinn_decide ({cp}) then {at} else {bt})"), aty)
                } else {
                    let an = self.as_num(at, &aty);
                    let bn = self.as_num(bt, &bty);
                    (format!("(if djinn_decide ({cp}) then {an} else {bn})"), SType::Int)
                }
            }
            ExprKind::Method(m) => match &**m {
                Method::Len(s) => (format!("Z.of_nat (List.length {})", paren(&self.listlike(s)?)), SType::Int),
                Method::MapGet(..) => return err("`HashMap` is not supported by the Rocq backend yet".into()),
                Method::ListLit(xs) => {
                    let mut ts = Vec::new();
                    let mut ety: Option<SType> = None;
                    for x in xs {
                        let (t, ty) = self.term(x)?;
                        ts.push(t);
                        if ety.is_none() || matches!(ety, Some(SType::Of(RType::Named(ref n))) if n == "_") {
                            ety = Some(ty);
                        }
                    }
                    let el = match ety {
                        Some(SType::Of(t)) => t,
                        Some(SType::Int) => RType::MathInt,
                        None => RType::Named("_".into()),
                    };
                    (format!("[{}]", ts.join("; ")), SType::Of(RType::Seq(Box::new(el), SeqKind::Vec)))
                }
                Method::Concat(xs) => {
                    let mut ts = Vec::new();
                    let mut el = RType::Named("_".into());
                    for x in xs {
                        let (t, ety) = self.seq(x)?;
                        ts.push(paren(&t));
                        if let (SType::Of(e), true) = (ety, matches!(el, RType::Named(ref n) if n == "_")) {
                            el = e;
                        }
                    }
                    let t = if ts.is_empty() { "[]".to_string() } else { format!("({})", ts.join(" ++ ")) };
                    (t, SType::Of(RType::Seq(Box::new(el), SeqKind::Vec)))
                }
                Method::MapSet(m, k, v) => {
                    let (mt, mty) = self.term(m)?;
                    let SType::Of(RType::Fun(kt, vt)) = mty.clone() else { return err("`.set(k, v)` needs a `TotalMap`".into()) };
                    let k = self.key_term(k, &kt)?;
                    let v = self.ghost_value(v, &vt)?;
                    (format!("(djinn_upd {} {} {})", paren(&mt), paren(&k), paren(&v)), mty)
                }
                Method::MapConst(v) => {
                    let (vt, vty) = self.term(v)?;
                    let vr = match vty {
                        SType::Of(t) => t,
                        SType::Int => RType::MathInt,
                    };
                    (format!("(fun _ => {vt})"), SType::Of(RType::Fun(Box::new(RType::Named("_".into())), Box::new(vr))))
                }
                Method::Count { seq, var, pred } => {
                    let (st, et) = self.seq(seq)?;
                    let tl = stype_rocq(&et, self.names);
                    let (v, p) = self.under_elem(var, et, &st, pred)?;
                    (format!("(djinn_count (fun {v} : {tl} => {p}) {})", paren(&st)), SType::Int)
                }
                Method::Sum(s) => {
                    let (st, et) = self.seq(s)?;
                    let y = self.as_num("y".into(), &et);
                    (format!("(djinn_sum (List.map (fun y => {y}) {}))", paren(&st)), SType::Int)
                }
                Method::FilterSum { seq, var, pred } => {
                    let (st, et) = self.seq(seq)?;
                    let tl = stype_rocq(&et, self.names);
                    let (v, p) = self.under_elem(var, et.clone(), &st, pred)?;
                    let y = self.as_num("y".into(), &et);
                    (format!("(djinn_sum (List.map (fun y => {y}) (List.filter (fun {v} : {tl} => djinn_decide ({p})) {})))", paren(&st)), SType::Int)
                }
                Method::MapSum { seq, var, body } => {
                    let (st, et) = self.seq(seq)?;
                    let v = rocq_ident(var);
                    let tl = stype_rocq(&et, self.names);
                    self.flush_guards();
                    self.cx.push(Cx::Forall(v.clone(), tl.clone()));
                    self.binders.push((v.clone(), tl));
                    self.cx.push(Cx::Guard(format!("List.In {v} {}", paren(&st))));
                    let b = self.with_env(&[(var.clone(), v.clone(), et)], |l| {
                        let b = l.num(body)?;
                        l.flush_guards();
                        Ok(b)
                    });
                    self.cx.pop();
                    self.binders.pop();
                    self.cx.pop();
                    (format!("(djinn_sum (List.map (fun {v} => {}) {}))", b?, paren(&st)), SType::Int)
                }
                Method::RangeSum { lo, hi, filter, var, body } => {
                    let lo_t = self.num(lo)?;
                    let hi_t = self.num(hi)?;
                    let range_list = format!("(djinn_zrange {} {})", paren(&lo_t), paren(&hi_t));
                    let filt_rocq = if let Some((fvar, pred)) = filter {
                        let fv = rocq_ident(fvar);
                        self.flush_guards();
                        self.cx.push(Cx::Forall(fv.clone(), "Z".into()));
                        self.binders.push((fv.clone(), "Z".into()));
                        self.cx.push(Cx::Guard(format!("{lo_t} <= {fv} /\\ {fv} < {hi_t}")));
                        let p = self.with_env(&[(fvar.clone(), fv.clone(), SType::Int)], |l| {
                            let p = l.constraint_inner(pred)?;
                            l.flush_guards();
                            Ok(p)
                        });
                        self.cx.pop();
                        self.binders.pop();
                        self.cx.pop();
                        Some((fv, p?))
                    } else {
                        None
                    };
                    let v = rocq_ident(var);
                    self.flush_guards();
                    self.cx.push(Cx::Forall(v.clone(), "Z".into()));
                    self.binders.push((v.clone(), "Z".into()));
                    self.cx.push(Cx::Guard(format!("{lo_t} <= {v} /\\ {v} < {hi_t}")));
                    let b = self.with_env(&[(var.clone(), v.clone(), SType::Int)], |l| {
                        let b = l.num(body)?;
                        l.flush_guards();
                        Ok(b)
                    });
                    self.cx.pop();
                    self.binders.pop();
                    self.cx.pop();
                    let b = b?;
                    match filt_rocq {
                        Some((fv, p)) => (format!("(djinn_sum (List.map (fun {v} : Z => {b}) (List.filter (fun {fv} : Z => djinn_decide ({p})) {range_list})))"), SType::Int),
                        None => (format!("(djinn_sum (List.map (fun {v} : Z => {b}) {range_list}))"), SType::Int),
                    }
                }
                Method::First(s) => {
                    let (st, et) = self.seq(s)?;
                    (format!("(List.hd_error {})", paren(&st)), opt(et))
                }
                Method::Last(s) => {
                    let (st, et) = self.seq(s)?;
                    (format!("(djinn_last {})", paren(&st)), opt(et))
                }
                Method::Abs(x) => (format!("(Z.abs {})", paren(&self.num(x)?)), SType::Int),
                Method::Min(a, b) => (format!("(Z.min {} {})", paren(&self.num(a)?), paren(&self.num(b)?)), SType::Int),
                Method::Max(a, b) => (format!("(Z.max {} {})", paren(&self.num(a)?), paren(&self.num(b)?)), SType::Int),
                Method::Pow(a, n) => {
                    let n = self.num(n)?;
                    // `Z.pow` is 0 below 0: the exponent is owed non-negative,
                    // as in the other backends
                    if !is_lit(&n) {
                        self.guards.push(format!("0 <= {n}"));
                    }
                    (format!("({} ^ {})", paren(&self.num(a)?), paren(&n)), SType::Int)
                }
                Method::BitCount(..) | Method::Rotate(..) => return err("bit counts and rotations are not supported by the Rocq backend yet".into()),
                Method::Wrapping(op, x, y) => {
                    let (a, (signed, bits)) = self.machine_int(x, "`.wrapping_add(y)` and kin")?;
                    let b = self.num(y)?;
                    let sym = match op {
                        BinOp::Add => "+",
                        BinOp::Sub => "-",
                        _ => "*",
                    };
                    let w = if bits == 0 { 64 } else { bits };
                    // the residue, balanced (two's complement) for a signed `x`
                    (if signed { format!("(djinn_bmod ({a} {sym} {b}) (2 ^ {w}))") } else { format!("(Z.modulo ({a} {sym} {b}) (2 ^ {w}))") }, SType::Int)
                }
                Method::Unwrap(o) => {
                    let (ot, oty) = self.term(o)?;
                    let inner = match oty {
                        SType::Of(RType::Option(t)) => SType::Of(*t),
                        _ => return err("`.unwrap()` needs an Option".into()),
                    };
                    self.guards.push(format!("djinn_is_some {} = true", paren(&ot)));
                    (format!("(djinn_unwrap {})", paren(&ot)), inner)
                }
                Method::AsBytes(_) => return err("strings are not supported by the Rocq backend yet".into()),
                // `Primitives.v` fixes `usize` at 64 bits
                Method::SizeBits => ("64".into(), SType::Int),
                Method::SizeBound { signed: false, .. } => ("usize_max".into(), SType::Int),
                Method::SizeBound { signed: true, max } => (if *max { "isize_max" } else { "isize_min" }.into(), SType::Int),
                // a proposition as a value: its truth as a `Bool`
                Method::IsEmpty(_) | Method::Contains(..) | Method::All { .. } | Method::Any { .. } | Method::RangeAll { .. } | Method::RangeAny { .. } | Method::Windows2All { .. } | Method::IsSome(_) | Method::IsNone(_) | Method::ContainsKey(..) => {
                    let p = self.prop(e)?;
                    (format!("(djinn_decide ({p}))"), SType::Of(RType::Bool))
                }
            },
            ExprKind::Call(f, _) => return err(format!("`{f}` cannot appear here (relational calls are lifted at statement level)")),
            // a proposition as a value (a `bool` argument, say): its truth
            ExprKind::Not(_) | ExprKind::Bin(..) | ExprKind::In(..) | ExprKind::InRange(..) | ExprKind::InDomain(..) => {
                let p = self.prop(e)?;
                (format!("(djinn_decide ({p}))"), SType::Of(RType::Bool))
            }
        })
    }

    /// A specification term as a value of the Aeneas type `t` (for the
    /// arguments of a user constructor, whose fields are Aeneas-typed):
    /// scalars from `Z` literals, sequences from lists are not expressible
    /// without a witness, so only exact types and literals are accepted.
    /// A field value of a ghost type: its view (a machine integer from a
    /// literal, an `int` from any integer).
    fn ghost_value(&mut self, e: &Expr, t: &RType) -> Result<String> {
        let (s, ty) = self.term(e)?;
        match (&ty, t) {
            (SType::Int, RType::Int { .. }) if !is_lit(&s) => Err(Error::new(e.span, format!("`{s}`: a field of a machine integer type takes a literal or a value of that type"))),
            (SType::Int, RType::Int { .. }) if !fits(&s, t) => Err(Error::new(e.span, format!("`{s}` does not fit in `{}`", rust_type(t)))),
            (SType::Int, RType::Int { signed, bits }) => Ok(scalar_lit(&s, *signed, *bits)),
            (_, RType::MathInt) => Ok(self.as_num(s, &ty)),
            _ => Ok(s),
        }
    }

    fn aeneas_value(&mut self, e: &Expr, t: &RType) -> Result<String> {
        let (s, ty) = self.term(e)?;
        match (&ty, t) {
            (SType::Int, RType::Int { .. }) if !is_lit(&s) => Err(Error::new(e.span, format!("`{s}`: a field of a machine integer type takes a literal or a value of that type"))),
            (SType::Int, RType::Int { .. }) if !fits(&s, t) => Err(Error::new(e.span, format!("`{s}` does not fit in `{}`", rust_type(t)))),
            (SType::Int, RType::Int { signed, bits }) => Ok(scalar_lit(&s, *signed, *bits)),
            (SType::Of(a), b) if a == b => Ok(s),
            (SType::Of(RType::Seq(..)), RType::Seq(..)) => Err(Error::new(e.span, "a sequence cannot be placed in a constructor directly; bind the value with a pattern or compare fields instead")),
            _ => Err(Error::new(e.span, "constructor argument of the wrong type")),
        }
    }
}

/// Does the non-negative literal `s` fit in the machine-integer type `t`?
/// (`usize`/`isize` are 64 bits wide in `Primitives.v`.)
fn fits(s: &str, t: &RType) -> bool {
    let Ok(v) = s.parse::<u128>() else { return false };
    match t {
        RType::Int { signed, bits } => {
            let w = if *bits == 0 { 64 } else { *bits };
            let w = if *signed { w - 1 } else { w };
            w >= 128 || v < (1u128 << w)
        }
        _ => true,
    }
}

fn lifted_binds(lifted: &[(String, String, Vec<Expr>, RType)]) -> Vec<(String, SType)> {
    lifted.iter().map(|(v, _, _, t)| (v.clone(), SType::Of(t.clone()))).collect()
}

impl<'a> L<'a> {
    fn undeclared(&self, f: &str) -> String {
        undeclared_call(f, self.types.ambient_errors.get(f).map(|s| s.as_str()))
    }
}

/// An expression that denotes a proposition rather than a value.
fn is_proplike(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Bin(op, _, _) => op.is_cmp() || matches!(op, BinOp::And | BinOp::Or),
        ExprKind::Not(_) | ExprKind::In(..) | ExprKind::InRange(..) | ExprKind::InDomain(..) => true,
        ExprKind::Method(m) => m.is_prop(),
        _ => false,
    }
}

fn opt(t: SType) -> SType {
    match t {
        SType::Of(t) => SType::Of(RType::Option(Box::new(t))),
        SType::Int => SType::Int,
    }
}

pub(crate) fn stype_rocq(t: &SType, names: &TypeNames) -> String {
    match t {
        SType::Int => "Z".into(),
        SType::Of(t) => rocq_view_type(t, names),
    }
}

/// `pred` of `windows(2).all(|w| pred)` with `w[0]` and `w[1]` replaced by
/// the variables `a` and `b`, everywhere (in indices, calls, casts, nested
/// closures that do not bind `w` themselves, …).
fn subst_window(e: &Expr, w: &str, a: &str, b: &str) -> Expr {
    if let ExprKind::Index(seq, i) = &e.kind {
        if matches!(&seq.kind, ExprKind::Var(v) if v == w) {
            match &i.kind {
                ExprKind::Int(n) if n == "0" => return Expr::new(e.span, ExprKind::Var(a.into())),
                ExprKind::Int(n) if n == "1" => return Expr::new(e.span, ExprKind::Var(b.into())),
                _ => {}
            }
        }
    }
    let e2 = e.map_children(&mut |x| subst_window(x, w, a, b));
    // `map_children` leaves closure bodies alone
    let ExprKind::Method(m) = &e2.kind else { return e2 };
    let m2 = match &**m {
        Method::Count { seq, var, pred } if var != w => Method::Count { seq: seq.clone(), var: var.clone(), pred: subst_window(pred, w, a, b) },
        Method::FilterSum { seq, var, pred } if var != w => Method::FilterSum { seq: seq.clone(), var: var.clone(), pred: subst_window(pred, w, a, b) },
        Method::MapSum { seq, var, body } if var != w => Method::MapSum { seq: seq.clone(), var: var.clone(), body: subst_window(body, w, a, b) },
        Method::RangeSum { lo, hi, filter, var, body } => Method::RangeSum {
            lo: subst_window(lo, w, a, b),
            hi: subst_window(hi, w, a, b),
            filter: filter.as_ref().map(|(fv, p)| (fv.clone(), if fv != w { subst_window(p, w, a, b) } else { p.clone() })),
            var: var.clone(),
            body: if var != w { subst_window(body, w, a, b) } else { body.clone() },
        },
        Method::All { seq, var, pred } if var != w => Method::All { seq: seq.clone(), var: var.clone(), pred: subst_window(pred, w, a, b) },
        Method::Any { seq, var, pred } if var != w => Method::Any { seq: seq.clone(), var: var.clone(), pred: subst_window(pred, w, a, b) },
        Method::RangeAll { lo, hi, var, pred } if var != w => Method::RangeAll { lo: subst_window(lo, w, a, b), hi: subst_window(hi, w, a, b), var: var.clone(), pred: subst_window(pred, w, a, b) },
        Method::RangeAny { lo, hi, var, pred } if var != w => Method::RangeAny { lo: subst_window(lo, w, a, b), hi: subst_window(hi, w, a, b), var: var.clone(), pred: subst_window(pred, w, a, b) },
        Method::Windows2All { seq, var, pred } if var != w => Method::Windows2All { seq: seq.clone(), var: var.clone(), pred: subst_window(pred, w, a, b) },
        _ => return e2,
    };
    Expr::new(e2.span, ExprKind::Method(Box::new(m2)))
}


#[cfg(test)]
mod tests {
    use super::*;

    fn lowered(src: &str) -> Vec<Lowered> {
        let prog = crate::parse_program(src).unwrap();
        lower_program(&prog, &TypeNames::new()).unwrap()
    }

    fn refused(src: &str) -> String {
        let prog = crate::parse_program(src).unwrap();
        lower_program(&prog, &TypeNames::new()).unwrap_err().msg
    }

    fn spec_of(src: &str) -> String {
        lowered(src).pop().unwrap().spec.join(" /\\ ")
    }

    #[test]
    fn matches_end_and_use_aeneas_names() {
        assert_eq!(spec_of("djinn! { pub rel f(x: Option<u32>) -> r: int { match x { Some(v) => { r == v + 1; } None => { r == 0; } } } }"), "(match x with | Some v_0 => r = ((to_Z v_0) + 1) | None => r = 0 end)");
        assert_eq!(
            spec_of("pub enum Shape { Dot, Sq(u8) }\npub struct P { pub x: i32, pub s: Shape }\ndjinn! { pub rel f(p: P) -> r: int { match p.s { Shape::Dot => { r == p.x; } Shape::Sq(n) => { r == n * n; } } } }"),
            "(match p.(p_s) with | Shape_Dot => r = (to_Z (p.(p_x))) | Shape_Sq n_0 => r = ((to_Z n_0) * (to_Z n_0)) end)"
        );
    }

    #[test]
    fn quantifiers_over_sequences_ranges_and_types() {
        assert_eq!(spec_of("djinn! { pub rel f(s: &[u8]) -> b: bool { exists x in s { x == 0; } b == true; } }"), "(exists x : u8, List.In x s /\\ (to_Z x) = 0) /\\ b = true");
        assert_eq!(spec_of("djinn! { pub rel f(n: u32) -> b: bool { exists i in 0..n { i == 3; } b == true; } }"), "(exists i : Z, 0 <= i /\\ i < (to_Z n) /\\ i = 3) /\\ b = true");
        assert_eq!(spec_of("djinn! { pub rel f(n: u32) -> b: bool { for x: u8 { x <= 255; } b == true; } }"), "(forall (x : u8), (to_Z x) <= 255) /\\ b = true");
        assert_eq!(spec_of("djinn! { pub rel f(n: u32) -> b: bool { b == (for i in 0..n: i >= 0); } }"), "(b = true <-> (forall i : Z, 0 <= i -> i < (to_Z n) -> i >= 0))");
        assert_eq!(spec_of("djinn! { pub rel f(n: u32) -> b: bool { b == (exists i in 0..n: i == 2); } }"), "(b = true <-> (exists i : Z, 0 <= i /\\ i < (to_Z n) /\\ i = 2))");
    }

    #[test]
    fn a_lemma_holds_and_is_not_callable() {
        let l = lowered("djinn! { pub rel g(x: u32) -> r: int { r == x; } lemma g_nonneg { for x: u32 { g(x) >= 0; } } }");
        assert_eq!(l[1].kind, Kind::Lemma);
        assert!(refused("djinn! { lemma t: 1 == 1; pub rel g(x: u32) -> r: int { t(); r == x; } }").contains("lemma"));
    }

    #[test]
    fn sequences_are_lists() {
        assert_eq!(spec_of("djinn! { pub rel f(s: &[u8]) -> b: bool { b == s.windows(2).all(|w| w[0] <= w[1]); } }"), "(b = true <-> djinn_chain (fun (w0 w1 : u8) => (to_Z w0) <= (to_Z w1)) s)");
        assert_eq!(
            spec_of("djinn! { pub rel f(s: &[i32]) -> r: int { r == s.iter().filter(|x| x > 0).sum() + s.iter().map(|x| x * 2).sum(); } }"),
            "r = ((djinn_sum (List.map (fun y => (to_Z y)) (List.filter (fun x : i32 => djinn_decide ((to_Z x) > 0)) s))) + (djinn_sum (List.map (fun x => ((to_Z x) * 2)) s)))"
        );
        let l = lowered("djinn! { pub rel f(s: &[u8], i: int) -> r: int { r == s[i] + s[1..3].len(); } }").pop().unwrap();
        assert_eq!(l.spec, ["r = ((to_Z (djinn_at s i)) + Z.of_nat (List.length (djinn_range s 1 3)))"]);
        assert_eq!(l.wf, ["(0 <= i /\\ i < Z.of_nat (List.length s)) /\\ (0 <= 1 /\\ 1 <= 3 /\\ 3 <= Z.of_nat (List.length s))"]);
    }

    #[test]
    fn integer_semantics() {
        // wrapping: unsigned modulo, signed balanced modulo; bits through `Z`
        assert_eq!(
            spec_of("djinn! { pub rel f(a: u8, b: i8) -> r: int { r == a.wrapping_add(200) + b.wrapping_mul(3) + (a ^ 7) + (a << 2); } }"),
            "r = ((((Z.modulo ((to_Z a) + 200) (2 ^ 8)) + (djinn_bmod ((to_Z b) * 3) (2 ^ 8))) + (Z.lxor (to_Z a) 7)) + (Z.shiftl (to_Z a) 2))"
        );
        // Euclidean `/` and `%`, a value-level `if` through `djinn_decide`, and
        // a nonzero divisor in `wf` under the branch's condition
        let l = lowered("djinn! { pub rel f(x: int) -> r: int { r == if x > 0 { x / 3 } else { -x % 3 }; } }").pop().unwrap();
        assert_eq!(l.spec, ["r = (if djinn_decide (x > 0) then (djinn_div x 3) else (djinn_mod (-x) 3))"]);
        assert_eq!(l.wf, ["(x > 0 -> (3 <> 0))", "(~(x > 0) -> (3 <> 0))"]);
    }

    #[test]
    fn calls_go_through_specs() {
        assert_eq!(
            spec_of("djinn! { pub rel g(x: u8) -> k: int { k == x; }\npub fn h(x: u8) -> k: u8 { k == x; }\npub rel f(x: u8) -> r: int { r == g(x) + h(x); } }"),
            "(exists v_call0 : Z, g_spec x v_call0 /\\ (exists v_call1 : u8, h_spec x v_call1 /\\ r = (v_call0 + (to_Z v_call1))))"
        );
    }

    #[test]
    fn refusals_name_the_gap() {
        for (src, what) in [
            ("djinn! { pub rel f(c: char) -> r: int { r == 0; } }", "`char` is not supported by the Rocq backend"),
            ("djinn! { pub rel f(s: &str) -> r: int { r == s.len(); } }", "`String` / `&str` is not supported by the Rocq backend"),
            ("djinn! { pub rel f(m: HashMap<u8, u8>) -> r: int { r == 0; } }", "`HashMap` is not supported by the Rocq backend"),
        ] {
            let e = refused(src);
            assert!(e.contains(what), "{e}");
        }
    }

    #[test]
    fn rocq_rels_bridge_mirrored_values() {
        let src = "pub struct T { pub x: u8 }\ndjinn! { #[rocq(\"M.ok\")] pub rel r(s: &[T], o: Option<T>, t: T, n: u32) -> b: bool; }";
        let prog = crate::parse_program(src).unwrap();
        assert_eq!(prog.decls[0].rocq.as_deref(), Some("M.ok"));
        let mut names = TypeNames::new();
        names.insert("mirror:T".to_string(), "conv_T".to_string());
        let l = lower_program(&prog, &names).unwrap().pop().unwrap();
        assert_eq!(l.spec.last().unwrap(), "(b = true <-> (M.ok ((List.map conv_T) s) ((option_map conv_T) o) (conv_T t) n))");
        // without a mirror, values are passed as they are
        let l = lower_program(&prog, &TypeNames::new()).unwrap().pop().unwrap();
        assert_eq!(l.spec.last().unwrap(), "(b = true <-> (M.ok s o t n))");
        // the term means nothing to the other backends
        assert!(crate::lower_program_named(&prog, &names).unwrap_err().msg.contains("only the Rocq backend"));
        assert!(crate::lower_verus::lower_program(&prog, &names).unwrap_err().msg.contains("only the Rocq backend"));
    }

    #[test]
    fn rocq_rels_are_checked() {
        let err = |d: &str| crate::parse_program(&format!("djinn! {{ {d} }}")).unwrap_err().msg;
        assert!(err("#[rocq(\"M.ok\")] pub fn f(x: u32) -> b: bool;").contains("rels only"));
        assert!(err("#[rocq(\"M.ok\")] pub rel f(x: u32) -> b: bool { b == true; }").contains("has no body"));
        assert!(err("#[rocq(\"M.ok\")] pub rel f(x: u32) -> r: u32;").contains("returns `bool`"));
        assert!(err("#[rocq(\"M.ok\")] #[requires(x > 0)] pub rel f(x: u32) -> b: bool;").contains("no other attributes"));
        assert!(err("#[rocq(M.ok)] pub rel f(x: u32) -> b: bool;").contains("takes a string"));
        for bad in ["M.ok. Axiom cheat : False", "M.ok.", "M.ok (* x *)", "M.ok \"s\"", " "] {
            let d = format!("#[rocq({bad:?})] pub rel f(x: u32) -> b: bool;");
            assert!(err(&d).contains("names a Rocq term"), "{bad}");
        }
        assert!(err("pub rel f(x: u32) -> b: bool;").contains("at least one constraint"));
        assert!(crate::parse_program("djinn! { #[rocq(\"fun s c => M.ok (S s) c\")] pub rel f(x: u32) -> b: bool; }").is_ok());
    }

    #[test]
    fn boxes_are_transparent() {
        let prog = crate::parse_program("pub enum E { Leaf(u8), Node(Box<E>, Option<Box<E>>) }\npub struct S { pub e: Box<E> }\ndjinn! { pub rel f(e: E, s: S) -> b: bool { b == true; } }").unwrap();
        let fields = &prog.types.enums["E"].variants[1].fields;
        assert!(matches!(&fields[0].1, RType::Named(n) if n == "E"));
        assert!(matches!(&fields[1].1, RType::Option(t) if matches!(&**t, RType::Named(n) if n == "E")));
        assert!(matches!(&prog.types.structs["S"].fields[0].1, RType::Named(n) if n == "E"));
    }
}
#[cfg(test)]
mod rocq_extensions {
    fn lower(src: &str) -> Vec<crate::lower::Lowered> {
        super::lower_program(&crate::parse_program(src).unwrap(), &crate::types::TypeNames::new()).unwrap()
    }

    #[test]
    fn predicates_lower_to_props() {
        let l = lower("djinn! { #[inductive] pub rel ev(n: int) { n == 0 || (n >= 2 && ev(n - 2)); } pub rel q(n: int) -> b: bool { !ev(n) || ev(n + 2); b == ev(n); } }");
        assert_eq!(l[0].spec, vec!["(n = 0 \\/ (n >= 2 /\\ (ev_spec (n - 2))))".to_string()]);
        assert_eq!(l[1].spec[1], "(b = true <-> (ev_spec n))");
    }

    #[test]
    fn recursive_match_has_no_rocq_match() {
        // a call of the recursion group under a Rocq `match` would make the
        // group's `Inductive` not strictly positive
        let l = lower("djinn! { #[inductive] pub rel sz(o: Option<int>, k: int) -> r: int { match o { Some(n) => { r == 1 + sz(None, n); } _ => { r == k; } } } pub rel plain(o: Option<int>) -> r: int { match o { Some(n) => { r == n; } None => { r == 0; } } } }");
        let d = l.iter().find(|d| d.name == "sz").unwrap();
        assert!(!d.spec[0].contains("match"), "{:?}", d.spec);
        assert!(d.spec[0].starts_with("((exists n_0, o = (Some n_0) /\\ "), "{:?}", d.spec);
        assert!(d.spec[0].contains("\\/ (~((exists n_0, o = (Some n_0))) /\\ r = k))"), "{:?}", d.spec);
        let p = l.iter().find(|d| d.name == "plain").unwrap();
        assert!(p.spec[0].starts_with("(match o with"), "{:?}", p.spec);
    }

    #[test]
    fn streams_universals_and_blocks() {
        let l = lower("pub struct St { pub x: i32 }\ndjinn! { pub rel step(a: &St, b: &St) { b.x == a.x + 1; } pub rel diverges(s: &St) { some run: Stream<St> { run[0] == *s; for i: int { i >= 0 => step(&run[i], &run[i + 1]); } } } pub rel all(s: &St) { for t: St { step(s, &t) => diverges(&t); } } pub rel c(n: int) { cases { { n == 0; n < 1; } n == 2; } } }");
        let d = l.iter().find(|d| d.name == "diverges").unwrap();
        assert!(d.spec[0].contains("exists (run : (nat -> St_t))") && d.spec[0].contains("forall (i : Z)"), "{:?}", d.spec);
        assert!(d.spec[0].contains("run (Z.to_nat (i + 1))"), "{:?}", d.spec);
        let a = l.iter().find(|d| d.name == "all").unwrap();
        assert_eq!(a.spec[0], "(forall (t : St_t), ((step_spec s t) -> (diverges_spec t)))");
        let c = l.iter().find(|d| d.name == "c").unwrap();
        assert!(c.spec[0].contains("\\/"), "{:?}", c.spec);
    }

    #[test]
    fn guards_in_cases_are_conditioned_on_the_alternative() {
        let l = lower("djinn! { pub rel f(l: &[i32]) -> r: int { cases { { l.len() == 0; r == 0; } { l.len() > 0; r == l[0]; } } } }");
        let w = l[0].wf.join(" ");
        assert_eq!(w, "(Z.of_nat (List.length l) > 0 -> (0 < Z.of_nat (List.length l)))");
    }

    #[test]
    fn stream_in_fn_is_refused() {
        let e = crate::parse_program("djinn! { pub fn f(s: Stream<u8>) -> r: u8 { r == 0; } }").unwrap_err();
        assert!(e.msg.contains("`Stream` and `TotalMap` are only allowed in `rel` signatures"), "{}", e.msg);
    }
}

/// Does `text` mention the identifier `id` (as a whole word)?
fn mentions_word(text: &str, id: &str) -> bool {
    let word = |c: Option<char>| c.is_some_and(|c| c.is_alphanumeric() || c == '_' || c == '\'');
    text.match_indices(id).any(|(i, _)| !word(text[..i].chars().next_back()) && !word(text[i + id.len()..].chars().next()))
}
