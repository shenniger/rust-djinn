//! The Anneal backend's part of the generated Lean (docs/implementation-notes/ANNEAL.md):
//! `impl_correct` stated of the MIR `rustc` produces for the solution, captured by
//! `anneal-rustc-capture` (`Captured.lean`) and given meaning by Anneal's MIR semantics. The
//! specification, and every obligation that is about the relations alone, are the Lean
//! backend's.

use crate::ast::*;
use crate::emit::{binders, forall, names, sp, EmitCx, Obligation};
use crate::lower::Lowered;
use crate::types::*;
use std::collections::BTreeMap;
use std::result::Result;

/// The functions of the last capture: Rust name of the `fn` → index of its body in
/// `Captured.program`.
#[derive(Clone, Debug, Default)]
pub struct MirCx {
    pub fns: BTreeMap<String, usize>,
}

/// `Mir.lean`: the trusted vocabulary (`Rep`, `Meets`).
pub fn mir_lean() -> String {
    include_str!("anneal/Mir.lean").to_string()
}

/// `MirProof.lean`: lemmas and tactics for the proofs. Not trusted.
pub fn mir_proof_lean(ns: &str) -> String {
    include_str!("anneal/MirProof.lean").replace("{NS}", ns)
}

/// The import of the proof library, for files that hold the generator's own proofs.
pub fn proof_import(cx: &EmitCx) -> String {
    match &cx.mir {
        Some(m) if !m.fns.is_empty() => format!("import {}.MirProof\n", cx.ns),
        _ => String::new(),
    }
}

/// The `Rep` (Mir.lean) of a value of this type, or why there is none.
pub fn rep(t: &RType, ns: &str) -> Result<String, String> {
    const R: &str = "Djinn.Mir.Rep";
    let no = |why: &str| Err(format!("`{}`: {why}", rust_type(t)));
    Ok(match t {
        RType::Int { signed, bits } => {
            let w = if *bits == 0 { "isize".to_string() } else { format!("i{bits}") };
            let s = if *bits == 0 { "size".to_string() } else { bits.to_string() };
            if *signed {
                format!("({R}.sint (s := .I{s}) .{w})")
            } else {
                format!("({R}.uint (s := .U{s}) .{w})")
            }
        }
        RType::Bool => format!("{R}.bool"),
        RType::Char => format!("{R}.char"),
        RType::Unit => format!("{R}.unit"),
        RType::Option(e) => format!("({R}.option {})", rep(e, ns)?),
        RType::Result(a, b) => format!("({R}.result {} {})", rep(a, ns)?, rep(b, ns)?),
        RType::Seq(e, SeqKind::Vec) => format!("({R}.vec {})", rep(e, ns)?),
        RType::Seq(e, SeqKind::Array(_)) => format!("({R}.array {})", rep(e, ns)?),
        RType::Seq(e, SeqKind::Slice) => format!("({R}.slice .shared {})", rep(e, ns)?),
        RType::Seq(_, SeqKind::Str | SeqKind::String) => return no("strings are not supported by the Anneal backend (its MIR capture has no `String`); use bytes, `&[u8]` or `Vec<u8>`"),
        RType::Map(..) => return no("`HashMap` is not supported by the Anneal backend (its MIR capture has none)"),
        RType::Named(n) => format!("{ns}.Views.{}", rep_name(n)),
        RType::MathInt | RType::Stream(_) | RType::Fun(..) => return no("a specification-only type has no representation in MIR"),
    })
}

fn rep_name(n: &str) -> String {
    format!("rep_{}", n.replace("::", "_"))
}

/// The `Rep` of the parameter `n`: of the value itself, or of a `&`/`&mut` to it.
fn param_rep(d: &Lowered, n: &str, t: &RType, ns: &str) -> Result<String, String> {
    let is_mut = d.outputs.iter().any(|(o, _)| o == n);
    match t {
        RType::Seq(e, SeqKind::Slice) => Ok(format!("(Djinn.Mir.Rep.slice {} {})", if is_mut { ".mut" } else { ".shared" }, rep(e, ns)?)),
        _ if is_mut => Ok(format!("(Djinn.Mir.Rep.ref .mut {})", rep(t, ns)?)),
        _ if d.impl_shared.iter().any(|s| s == n) => Ok(format!("(Djinn.Mir.Rep.ref .shared {})", rep(t, ns)?)),
        _ => rep(t, ns),
    }
}

/// The return value, unless the function returns `()`.
fn ret(d: &Lowered) -> Option<&(String, RType)> {
    d.outputs.iter().find(|(n, _)| !d.impl_params.iter().any(|(p, _)| p == n))
}

/// Every type of `d`'s signature has a representation: the reasons of those that have none.
pub fn unsupported(d: &Lowered, types: &TypeDefs, ns: &str) -> Vec<String> {
    let mut out: Vec<String> = d.impl_params.iter().filter_map(|(n, t)| param_rep(d, n, t, ns).err().map(|e| format!("parameter `{n}`: {e}"))).collect();
    out.extend(ret(d).and_then(|(_, t)| rep(t, ns).err()).map(|e| format!("return type: {e}")));
    for n in &d.named_types {
        if types.ghost.contains(n) {
            continue;
        }
        if let Err(e) = type_rep(n, types, &TypeNames::new(), ns) {
            out.push(e);
        }
    }
    out
}

/// `f.impl_correct` of the captured MIR, and `f.exists`: derived where every argument is a
/// scalar (then `Meets` provably speaks of every input), owed by the implementer otherwise (a
/// slice longer than `isize::MAX` bytes is a Djinn value but no Rust one, so correctness of the
/// implementation does not answer for it).
pub fn impl_obligations(cx: &EmitCx, m: &MirCx, d: &Lowered) -> Vec<Obligation> {
    let Some(ix) = m.fns.get(&d.name) else { return Vec::new() };
    let (pre, spec) = (format!("{}_pre", d.name), format!("{}_spec", d.name));
    let params = binders(cx, &d.impl_params, false);
    let pnames = names(&d.impl_params);
    let in_views: Vec<String> = d.impl_params.iter().map(|(n, t)| view_of(&lean_ident(n), t, cx.type_names)).collect();
    // a type without a representation is refused before the capture (`unsupported`); this name
    // does not exist, so a statement holding it cannot elaborate
    let or_none = |r: Result<String, String>| r.unwrap_or_else(|_| "Djinn.Mir.noRepresentation".into());
    let args: Vec<String> = d.impl_params.iter().map(|(n, t)| format!("{}.arg {}", or_none(param_rep(d, n, t, cx.ns)), lean_ident(n))).collect();
    // the outputs: the return value, then each `&mut` parameter's final value (`n'`)
    let mut outs: Vec<(String, RType)> = Vec::new();
    let mut facts: Vec<String> = Vec::new();
    if let Some((n, t)) = ret(d) {
        facts.push(format!("e_.returns {} {}", or_none(rep(t, cx.ns)), lean_ident(n)));
        outs.push((n.clone(), t.clone()));
    }
    for (i, (n, t)) in d.impl_params.iter().enumerate() {
        if d.outputs.iter().any(|(o, _)| o == n) {
            let n2 = format!("{n}'");
            facts.push(format!("e_.leaves {i} {} {}", or_none(param_rep(d, n, t, cx.ns)), lean_ident(&n2)));
            outs.push((n2, t.clone()));
        }
    }
    let out_views: Vec<String> = outs.iter().map(|(n, t)| view_of(&lean_ident(n), t, cx.type_names)).collect();
    let ex = if outs.is_empty() { String::new() } else { format!("∃ {}, ", binders(cx, &outs, false)) };
    let call = format!("{spec} {} {}", in_views.join(" "), out_views.join(" "));
    facts.push(call.trim_end().to_string());
    let mut v = vec![Obligation {
        name: format!("{}.impl_correct", d.name),
        doc: "GUARANTEE: the MIR rustc produces for the implementation meets the relation,\n    TERMINATES, NEVER PANICS, has no undefined behavior, and changes nothing of the\n    caller's memory but what its `&mut` and owned arguments hold, for every input in\n    the precondition domain and every caller memory that holds it (`Djinn.Mir.Meets`).".into(),
        statement: format!(
            "{}{pre}{} →\n      Djinn.Mir.Meets Captured.program {ix} [{}]\n        (fun e_ => {ex}{})",
            forall(&params),
            sp(&in_views.join(" ")),
            args.join(", "),
            facts.join(" ∧ ")
        ),
        generated_proof: None,
    }];
    let scalar = |t: &RType| matches!(t, RType::Int { .. } | RType::Bool | RType::Char);
    let by_value = |n: &String| !d.outputs.iter().any(|(o, _)| o == n) && !d.impl_shared.contains(n);
    let flat = d.impl_params.iter().all(|(n, t)| scalar(t) && by_value(n));
    let ex_names: Vec<String> = outs.iter().map(|(n, _)| lean_ident(n)).collect();
    // no output at all: nothing exists, the relation holds of the inputs
    let some = if ex_names.is_empty() { String::new() } else { format!("∃ {}, ", ex_names.join(" ")) };
    v.push(Obligation {
        name: format!("{}.exists", d.name),
        doc: if flat {
            "Existence, derived from `impl_correct`: the arguments are scalars, so every input\n    is a call `impl_correct` speaks of (the generator writes this proof; the\n    implementer owes nothing).".into()
        } else {
            "GUARANTEE: realizability: for every input satisfying the preconditions, some output\n    satisfies the relation. (Owed: `impl_correct` speaks of the inputs a Rust memory can\n    hold, this of all of Djinn's.)".into()
        },
        statement: format!("{}{pre}{} → {some}{spec} {} {}", forall(&params), sp(&in_views.join(" ")), in_views.join(" "), ex_names.join(" ")).trim_end().to_string(),
        generated_proof: flat.then(|| {
            let mut pat: Vec<String> = ex_names.iter().enumerate().map(|(i, _)| format!("x_{i}_")).collect();
            let xs = outs.iter().zip(&pat).map(|((_, t), x)| view_of(x, t, cx.type_names)).collect::<Vec<_>>();
            pat.extend(outs.iter().map(|_| "_".to_string()));
            pat.push("h_post_".into());
            let mut witness = xs;
            witness.push("h_post_".into());
            format!(
                "by\n  intro {pnames} h_pre_\n  obtain ⟨_, {}⟩ := ({}.impl_correct {pnames} h_pre_).exit (.of_flat Captured.body_{ix} rfl (by mir_flat_args))\n  exact ⟨{}⟩",
                pat.join(", "),
                d.name,
                witness.join(", ")
            )
        }),
    });
    v
}

/// The representation of a `struct` or `enum` of the specification: field by field, in
/// declaration order, as Anneal's `MirTy.struct_`, `MirTy.enum` (no variant has fields) and
/// `MirTy.adtEnum` hold them.
fn type_rep(n: &str, types: &TypeDefs, tn: &TypeNames, ns: &str) -> Result<String, String> {
    let name = rep_name(n);
    let lean = tn.get(n).cloned().unwrap_or_else(|| n.to_string());
    let field = |t: &RType| -> Result<String, String> {
        if t.mentions_named() && mentions(t, n) {
            return Err(format!("the recursive type `{n}` is not supported by the Anneal backend"));
        }
        rep(t, ns).map_err(|e| format!("in `{n}`: {e}"))
    };
    let vars = |p: &str, k: usize| (0..k).map(|i| format!("{p}{i}")).collect::<Vec<_>>().join(", ");
    let or_true = |v: Vec<String>, sep: &str, none: &str| if v.is_empty() { none.to_string() } else { v.join(sep) };
    // (MIR type pattern, value pattern, Lean pattern, field representations) of each shape
    let mut shapes: Vec<(String, String, String, Vec<String>)> = Vec::new();
    let ty_pat: String;
    let ty_ok: String;
    let mut fieldless = None;
    if let Some(s) = types.structs.get(n) {
        let rs = s.fields.iter().map(|(_, t)| field(t)).collect::<Result<Vec<_>, _>>()?;
        let k = rs.len();
        ty_pat = format!(".struct_ _ [{}]", vars("t", k));
        ty_ok = or_true(rs.iter().enumerate().map(|(i, r)| format!("{r}.ty t{i}")).collect(), " && ", "true");
        shapes.push((ty_pat.clone(), format!(".tuple [{}]", vars("v", k)), format!("⟨{}⟩", vars("x", k)), rs));
    } else if let Some(e) = types.enums.get(n) {
        let vs = &e.variants;
        if vs.iter().all(|v| v.fields.is_empty()) {
            ty_pat = ".enum e_".into();
            ty_ok = format!("Nat.beq e_.discriminants.length {}", vs.len());
            let index: Vec<String> = vs.iter().enumerate().map(|(i, v)| format!("| .{} => {i}", lean_ident(&v.name))).collect();
            fieldless = Some(index.join(" "));
        } else {
            let all: Vec<Vec<String>> = vs.iter().map(|v| v.fields.iter().map(|(_, t)| field(t)).collect::<Result<Vec<_>, _>>()).collect::<Result<_, _>>()?;
            ty_pat = format!(".adtEnum _ [{}]", all.iter().enumerate().map(|(i, rs)| format!(".struct_ _ [{}]", vars(&format!("t{i}_"), rs.len()))).collect::<Vec<_>>().join(", "));
            ty_ok = or_true(all.iter().enumerate().flat_map(|(i, rs)| rs.iter().enumerate().map(move |(j, r)| format!("{r}.ty t{i}_{j}"))).collect(), " && ", "true");
            for (i, (v, rs)) in vs.iter().zip(all).enumerate() {
                let pats: Vec<String> = (0..vs.len()).map(|j| if j == i { format!(".struct_ _ [{}]", vars("t", rs.len())) } else { "_".into() }).collect();
                let lean_pat = if rs.is_empty() { format!(".{}", lean_ident(&v.name)) } else { format!(".{} {}", lean_ident(&v.name), (0..rs.len()).map(|k| format!("x{k}")).collect::<Vec<_>>().join(" ")) };
                shapes.push((format!(".adtEnum _ [{}]", pats.join(", ")), format!(".adtVal {i} (.tuple [{}])", vars("v", rs.len())), lean_pat, rs));
            }
        }
    } else {
        return Err(format!("the type `{n}` is not declared by the specification"));
    }
    let mut s = format!("/-- `{n}`. -/\ndef {name} : Djinn.Mir.Rep {lean} where\n  ty | {ty_pat} => {ty_ok}\n     | _ => false\n");
    let rels = |rs: &[String]| -> Vec<String> { rs.iter().enumerate().map(|(i, r)| format!("{r}.rel t{i} m v{i} x{i}")).collect() };
    if let Some(index) = fieldless {
        s.push_str(&format!("  rel t _ v x := match t, v with\n    | .enum e_, .enumVal f_ k_ => f_ = e_ ∧ k_ = (match x with {index})\n    | _, _ => False\n"));
    } else if let [(t, v, x, rs)] = &shapes[..] {
        s.push_str(&format!("  rel t m v x := match t, v, x with\n    | {t}, {v}, {x} => {}\n    | _, _, _ => False\n", or_true(rels(rs), " ∧ ", "True")));
    } else {
        // by the variant first, its index an equation: a value of another shape is then `False`
        // by evaluation, and a proof needs no case for it
        s.push_str("  rel t m v x := match x with\n");
        for (t, v, x, rs) in &shapes {
            let (k, fields) = v.strip_prefix(".adtVal ").and_then(|w| w.split_once(' ')).unwrap_or_default();
            let mut body = rels(rs);
            body.insert(0, format!("k_ = {k}"));
            s.push_str(&format!("    | {x} => match t, v with\n      | {t}, .adtVal k_ {fields} => {}\n      | _, _ => False\n", body.join(" ∧ ")));
        }
    }
    for (f, tail, sig) in [("owns", "a", "t m v a"), ("writes", "a i", "t m v a i")] {
        s.push_str(&format!("  {f} {sig} := match t, v with\n"));
        for (t, v, _, rs) in shapes.iter().filter(|(_, _, _, rs)| !rs.is_empty()) {
            let body: Vec<String> = rs.iter().enumerate().map(|(i, r)| format!("{r}.{f} t{i} m v{i} {tail}")).collect();
            s.push_str(&format!("    | {t}, {v} => {}\n", body.join(" ∨ ")));
        }
        s.push_str("    | _, _ => False\n");
    }
    s.push('\n');
    Ok(s)
}

fn mentions(t: &RType, n: &str) -> bool {
    match t {
        RType::Named(m) => m == n,
        RType::Seq(e, _) | RType::Option(e) | RType::Stream(e) => mentions(e, n),
        RType::Result(a, b) | RType::Map(a, b) | RType::Fun(a, b) => mentions(a, n) || mentions(b, n),
        _ => false,
    }
}

/// `Views.lean`: the representations of the crate's own types, and the check that every captured
/// signature is the one the specification declares. A failed check fails the build of the
/// statements: no obligation is ever stated about a value of the wrong type.
pub fn views_lean(cx: &EmitCx, m: &MirCx, decls: &[Lowered], types: &TypeDefs) -> Result<String, String> {
    let ns = cx.ns;
    let mut s = format!("/-  Views.lean — generated by `cargo djinn` (Anneal backend). TRUSTED: do not edit.\n    How the specification's own types look in MIR, and the captured signatures. -/\n{}import {ns}.Mir\nimport {ns}.Captured\n\nopen Trusted.MirAst Trusted.MirSemantics\n\nnamespace {ns}.Views\n\nnoncomputable section\n\n", if cx.has_types { format!("import {ns}.Code.Types\n") } else { String::new() });
    let captured: Vec<&Lowered> = decls.iter().filter(|d| m.fns.contains_key(&d.name)).collect();
    let mut done: Vec<&String> = Vec::new();
    for d in &captured {
        for n in d.named_types.iter().filter(|n| !types.ghost.contains(*n)) {
            if !done.contains(&n) {
                done.push(n);
                s.push_str(&type_rep(n, types, cx.type_names, ns)?);
            }
        }
    }
    for d in &captured {
        let ps = d.impl_params.iter().map(|(n, t)| param_rep(d, n, t, ns).map(|r| format!("{r}.ty"))).collect::<Result<Vec<_>, _>>()?;
        let r = match ret(d) {
            Some((_, t)) => rep(t, ns)?,
            None => "Djinn.Mir.Rep.unit".into(),
        };
        s.push_str(&format!("/-- The captured `{0}` has the signature the specification declares. -/\ntheorem signature_{1} : Djinn.Mir.sigOk Captured.program {2} [{3}] {r}.ty = true := by rfl\n\n", d.name, d.name.replace('.', "_"), m.fns[&d.name], ps.join(", ")));
    }
    s.push_str(&format!("end\n\nend {ns}.Views\n"));
    Ok(s)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::emit::obligations;
    use std::collections::HashMap;

    fn with<R>(src: &str, fns: &[&str], f: impl Fn(&EmitCx, &MirCx, &[Lowered], &TypeDefs) -> R) -> R {
        let p = crate::parse_program(src).unwrap();
        let l = crate::lower_program(&p).unwrap();
        let (names, tn) = (HashMap::new(), crate::types::TypeNames::new());
        let mut cx = crate::emit::tests::cx_with(&names, &tn);
        let m = MirCx { fns: fns.iter().enumerate().map(|(i, n)| (n.to_string(), i)).collect() };
        cx.mir = Some(m.clone());
        f(&cx, &m, &l, &p.types)
    }

    #[test]
    fn impl_correct_is_about_the_captured_program() {
        let src = "djinn! { pub fn f(a: u8, s: &[i32]) -> r: usize { r == s.len(); } pub fn g(a: u8) -> r: u8 { r == a; } pub fn h(x: &mut u32) { x == 7; } }";
        with(src, &["f", "g", "h"], |cx, _, l, _| {
            let obs: Vec<Obligation> = l.iter().flat_map(|d| obligations(cx, d)).collect();
            let of = |n: &str| obs.iter().find(|o| o.name == n).unwrap_or_else(|| panic!("no {n}"));
            let f = &of("f.impl_correct").statement;
            assert!(f.contains("Djinn.Mir.Meets Captured.program 0 [") && f.contains("Rep.slice .shared"), "{f}");
            assert!(f.contains("f_pre") && f.contains("e_.returns"), "{f}");
            // a `&mut` is judged by what it is left with
            assert!(of("h.impl_correct").statement.contains("e_.leaves 0 (Djinn.Mir.Rep.ref .mut"));
            // by-value scalars: `exists` follows from the run; a borrow does not give one
            assert!(of("g.exists").generated_proof.is_some());
            assert!(of("f.exists").generated_proof.is_none());
        });
        // not captured yet: nothing to state
        with(src, &[], |cx, _, l, _| assert!(l.iter().flat_map(|d| obligations(cx, d)).all(|o| !o.name.ends_with("impl_correct"))));
    }

    #[test]
    fn views_of_the_specifications_types() {
        let src = "pub struct P { pub x: i32, pub b: bool }\npub enum C { A, B }\npub enum T { L(u8), E }\ndjinn! { pub fn f(p: P, c: C) -> r: T { r == T::E; } }";
        with(src, &["f"], |cx, m, l, t| {
            assert!(unsupported(&l[0], t, cx.ns).is_empty());
            let v = views_lean(cx, m, l, t).unwrap();
            assert!(v.contains("f_ = e_ ∧ k_ = (match x with | .A => 0 | .B => 1)"), "{v}");
            assert!(v.contains("| .L x0 => match t, v with\n      | .adtEnum _ [.struct_ _ [t0], _], .adtVal k_ (.tuple [v0]) => k_ = 0 ∧ "), "{v}");
            assert!(v.contains(".adtVal k_ (.tuple []) => k_ = 1\n"), "{v}");
            // a mismatch of the capture with the specification is an error, never a vacuous statement
            assert!(v.contains("theorem signature_f : Djinn.Mir.sigOk Captured.program 0"), "{v}");
        });
    }

    #[test]
    fn unsupported_types_are_named() {
        with("djinn! { pub fn f(s: &str, n: u8) -> r: String { r.len() == 0; } }", &[], |cx, _, l, t| {
            let u = unsupported(&l[0], t, cx.ns);
            assert!(u.len() == 2 && u[0].contains("`s`") && u[1].starts_with("return type"), "{u:?}");
        });
    }

    #[test]
    fn the_library_names_the_project() {
        let l = mir_proof_lean("NS");
        assert!(l.contains("import NS.Mir\n") && !l.contains("{NS}"));
        assert!(!l.contains("sorry") && !mir_lean().contains("sorry"));
        for t in ["mir_run", "mir_true", "mir_false", "mir_branch", "mir_add", "mir_reborrow", "mir_len", "mir_metadata", "mir_index", "mir_write", "mir_write_index", "mir_return", "mir_return_mut"] {
            assert!(l.contains(&format!("macro \"{t}\"")), "no tactic {t}");
        }
    }
}
