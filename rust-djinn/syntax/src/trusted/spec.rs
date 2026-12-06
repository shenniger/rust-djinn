//! The structural lowering: a declaration's statements as a Lean proposition
//! over its leaves.
//!
//! TRUSTED. Nine rules, one per statement form, plus the quantifier atoms
//! (`x in domain(f)`, `.iter().all(..)`, ..) and the reading of a call of a
//! declaration through a *selection function* of its relation. Every
//! expression is a leaf (`leaf`): this module never interprets an operator.
//!
//! The reading, for a declaration `f` with inputs `ins` and outputs `outs`:
//!
//! - `f_pre ins` is the conjunction of the `requires` leaves, each `= ok true`.
//! - `f_spec ins outs` is `f_pre ∧` the body. A plain constraint is
//!   `leaf … = ok true`; `for x in s` is `∀ x ∈ s.val, …`; `for i in a..b`
//!   binds the bounds and is `∀ i : ℤ, a ≤ i → i < b → …`; `some` is `∃`;
//!   `cases` is `∨`; `if c` and `c => s` bind the condition's value `b` and are
//!   `(b = true → …) ∧ (b = false → …)`; `match` is Lean's `match` on the
//!   scrutinee; `any x` makes `x` a choice function of the inputs and the
//!   `for` variables (as before), constrained by its `where` leaf.
//! - A value a statement needs (a loop bound, a scrutinee, a quantifier atom)
//!   is bound existentially: `∃ v, leaf … = ok v ∧ …`. A leaf that fails
//!   (an index out of range, a callee outside its precondition) therefore
//!   admits nothing: the fail-closed reading replaces the separate guards.
//! - A call `g(args)` inside a leaf is read through a selection function
//!   `sel` of `g`'s relation, quantified existentially per statement:
//!   `∃ sel, Djinn.Vocab.Selects (fun a v => g_spec a v) sel ∧ …`; the leaf
//!   gets `sel` as its dictionary. A single call `g(a) == x` then means
//!   exactly `g_spec a x` (every output of an ambiguous `g` is reachable); two
//!   calls with equal arguments in one statement see the same value. A
//!   recursive call selects from `f_spec` below the `#[decreases]` measure,
//!   which makes the definition well-founded by construction. A weakly
//!   specified callee selects from `g_body` with the caller's lifted choices.
//! - `wf`: every leaf evaluates to `ok` under its context (the binders, the
//!   guards, and the statements before it in its block). A diagnostic: the
//!   relation already admits nothing where a leaf fails.

use crate::ast::*;
use crate::leaf::{leaf_name, CalleeSig, Leaf, LeafParam, LeafRet};
use crate::lowered::{decl_info, lean_decl, prime, Cx, DeclInfo, Lowered, WfItem, SELF_CHOICES};
use crate::types::*;
use std::collections::{HashMap, HashSet};

/// The Lean names the lowering refers to: user types and ambient functions
/// (`TypeNames`, as before), and the namespace prefix of each declaration's
/// module (`Lz77.spec`), for its leaves.
#[derive(Clone, Debug, Default)]
pub struct LeanNames {
    pub types: TypeNames,
    pub prefix: HashMap<String, String>,
}

/// A variable in scope: its Rust name, its specification type, and the Lean
/// term a leaf is applied to.
#[derive(Clone, Debug)]
struct Var {
    rust: String,
    ty: RType,
    lean: String,
}

/// A selection function of the current statement.
#[derive(Clone, Debug)]
struct Sel {
    callee: String,
    name: String,
    ty: String,
    rel: String,
}

struct S<'a> {
    prog: &'a Program,
    names: &'a LeanNames,
    infos: &'a HashMap<String, DeclInfo>,
    callees: HashMap<String, CalleeSig>,
    decl: &'a Decl,
    prefix: String,
    env: Vec<Var>,
    leaves: Vec<Leaf>,
    rel_traits: Vec<String>,
    cx: Vec<Cx>,
    wf: Vec<WfItem>,
    choices: Vec<(String, String)>,
    /// Lean binders the choices are functions of: name and type.
    binders: Vec<(String, String)>,
    input_names: Vec<String>,
    input_tys: Vec<String>,
    pre_scope: bool,
    _recursive: bool,
    has_choices: bool,
    /// The selection functions and value bindings of the statement being lowered.
    sels: Vec<Sel>,
    /// (name, Result-valued term, Lean type of the value)
    binds: Vec<(String, String, String)>,
    user_names: HashSet<String>,
    fresh: usize,
    uses_types: bool,
    /// The leaves of `#[decreases]`, over the inputs.
    dec_leaves: Vec<String>,
}

type R<T> = Result<T>;

/// Lean type of a leaf parameter of specification type `t`.
pub fn leaf_type(t: &RType, names: &TypeNames) -> String {
    match t {
        RType::Seq(_, SeqKind::Str) => "Aeneas.Std.Str".into(),
        RType::Seq(_, SeqKind::String) => "String".into(),
        RType::Seq(e, _) => format!("(Aeneas.Std.Slice {})", paren(&leaf_type(e, names))),
        RType::MathInt => "ℤ".into(),
        _ => aeneas_type(t, names),
    }
}

/// The Lean type of an owned value of type `t` (a callee's output, a leaf's value).
pub fn owned_type(t: &RType, names: &TypeNames) -> String {
    match t {
        RType::Seq(_, SeqKind::Str) => "String".into(),
        RType::Seq(e, SeqKind::Slice | SeqKind::Array(_)) => format!("(alloc.vec.Vec {})", paren(&aeneas_type(e, names))),
        RType::MathInt => "ℤ".into(),
        _ => aeneas_type(t, names),
    }
}

fn paren(s: &str) -> String {
    let s = s.trim();
    if s.contains(' ') && !(s.starts_with('(') && s.ends_with(')') && balanced(&s[1..s.len() - 1])) {
        format!("({s})")
    } else {
        s.to_string()
    }
}

/// Are the parentheses of `s` balanced without ever closing below depth 0
/// (so that `(a) (b)` is not taken for one group)?
fn balanced(s: &str) -> bool {
    let mut d = 0i32;
    for c in s.chars() {
        match c {
            '(' => d += 1,
            ')' => {
                d -= 1;
                if d < 0 {
                    return false;
                }
            }
            _ => {}
        }
    }
    d == 0
}

/// A leaf-typed term from a value of the Rust signature type `t` named `v`.
fn to_leaf(v: &str, t: &RType) -> String {
    match t {
        RType::Seq(_, SeqKind::Vec) => format!("(alloc.vec.Vec.deref {v})"),
        RType::Seq(_, SeqKind::Array(_)) => format!("(Aeneas.Std.Array.to_slice {v})"),
        _ => v.to_string(),
    }
}

/// A value of the Rust signature type `t` from a leaf-typed term.
fn from_leaf(v: &str, t: &RType) -> String {
    match t {
        RType::Seq(_, SeqKind::Vec) => format!("⟨{v}⟩"),
        _ => v.to_string(),
    }
}

pub fn callee_sigs(prog: &Program) -> HashMap<String, CalleeSig> {
    prog.decls
        .iter()
        .map(|d| {
            let outs = d.outputs();
            let output = if outs.len() == 1 { outs[0].1.clone() } else { RType::Unit };
            (d.name.clone(), CalleeSig { inputs: d.inputs(), output })
        })
        .collect()
}

/// Lower a whole program: callees first, so that a weakly specified callee's
/// choices (known once it is lowered) are lifted into its callers.
pub fn lower_program(prog: &Program, names: &LeanNames) -> R<Vec<Lowered>> {
    let mut infos = HashMap::new();
    for d in &prog.decls {
        if infos.insert(d.name.clone(), decl_info(d)).is_some() {
            return Err(Error::new(d.name_span, format!("duplicate declaration `{}`", d.name)).in_file(d.file));
        }
    }
    let callees = callee_sigs(prog);
    let mut out = Vec::with_capacity(prog.decls.len());
    for d in crate::dependency_order(&prog.decls) {
        let l = lower_decl(d, prog, &infos, &callees, names).map_err(|e| e.in_file(d.file))?;
        if let Some(i) = infos.get_mut(&d.name) {
            i.choices = l.choices.clone();
        }
        out.push(l);
    }
    Ok(out)
}

fn lower_decl(d: &Decl, prog: &Program, infos: &HashMap<String, DeclInfo>, callees: &HashMap<String, CalleeSig>, names: &LeanNames) -> R<Lowered> {
    let own = !d.choices().is_empty();
    let is_weak = |f: &str| infos.get(f).map(|i| i.weakly_specified).unwrap_or(false);
    let inherits = d.inherits_ambiguity(is_weak);
    if d.kind == Kind::Func && inherits && !d.weakly_specified {
        let weak = d.callees().into_iter().find(|f| is_weak(f)).unwrap_or_default();
        return Err(Error::new(d.name_span, format!("`{}` calls `{weak}`, which is weakly specified, so it inherits the implementer's choices: mark it `#[weakly_specified]`, so that a human reviews it", d.name)));
    }
    if d.weakly_specified && !own && !inherits {
        return Err(Error::new(d.name_span, format!("`{}` is marked `#[weakly_specified]` but has no `any` and calls no weakly specified fn: drop the attribute", d.name)));
    }
    let prefix = names.prefix.get(&d.name).cloned().unwrap_or_default();
    let mut s = S {
        prog,
        names,
        infos,
        callees: callees.clone(),
        decl: d,
        prefix,
        env: Vec::new(),
        leaves: Vec::new(),
        rel_traits: Vec::new(),
        cx: Vec::new(),
        wf: Vec::new(),
        choices: Vec::new(),
        binders: Vec::new(),
        input_names: d.inputs().into_iter().map(|(n, _)| lean_ident(&n)).collect(),
        input_tys: d.inputs().iter().map(|(_, t)| aeneas_type(t, &names.types)).collect(),
        pre_scope: true,
        _recursive: d.is_recursive(),
        has_choices: own || (d.kind == Kind::Func && inherits),
        sels: Vec::new(),
        binds: Vec::new(),
        user_names: d.names().into_iter().flat_map(|n| [lean_ident(&n), n]).collect(),
        fresh: 0,
        uses_types: d.params.iter().any(|p| p.ty.needs_code_types()) || d.ret.as_ref().map(|(_, t)| t.needs_code_types()).unwrap_or(false) || d.choices().iter().any(|c| c.ty.needs_code_types()),
        dec_leaves: Vec::new(),
    };
    for (n, t) in d.inputs() {
        s.env.push(Var { rust: n.clone(), lean: to_leaf(&lean_ident(&n), &t), ty: t });
    }
    // the measures first: the selection function of a recursive call refers to them
    let mut decreases = Vec::new();
    for e in &d.decreases {
        let app = s.statement(|s| {
            let (e2, _) = s.atoms(e)?;
            let app = s.leaf(e2, LeafRet::Value(RType::MathInt), &[])?;
            Ok(app)
        })?;
        // (a measure with atoms or dictionaries is beyond this lowering)
        if app.contains('∃') {
            return Err(Error::new(e.span, "a `#[decreases]` measure must be a plain expression of the inputs (no quantifier, no call)"));
        }
        // the leaf's bare name: a recursive call's selection function applies
        // it to the callee's arguments
        let bare = s.lean_leaf(&s.leaves.last().map(|l| l.name.clone()).unwrap_or_default());
        s.dec_leaves.push(bare);
        decreases.push(format!("Djinn.Vocab.measure {app}"));
    }
    let mut pre = Vec::new();
    // what Rust guarantees of an input and its Lean type does not: a `String`
    // or a `HashMap` holds at most `usize::MAX` bytes / entries (a `Slice`, a
    // `Vec` and an `Array` carry their bound in the type)
    for (n, t) in d.inputs() {
        pre.extend(implicit_facts(&lean_ident(&n), &t, &prog.types, &mut Vec::new(), 0));
    }
    for e in &d.requires {
        pre.push(s.constraint(e)?);
    }
    s.pre_scope = false;
    for (n, t) in d.outputs() {
        s.env.push(Var { rust: n.clone(), lean: to_leaf(&lean_ident(&n), &t), ty: t });
    }
    let spec = s.block(&d.body, true)?;
    // `ensures` are stated over the inputs and outputs: the implementer's
    // choices (`any`, in scope to the end of the body) are not among them
    s.env.truncate(d.inputs().len() + d.outputs().len());
    let mut ensures = Vec::new();
    for e in &d.ensures {
        ensures.push(s.constraint(e)?);
    }
    let leaf_lean: Vec<String> = s.leaves.iter().map(|l| s.lean_leaf(&l.name)).collect();
    let mut wf_items = s.wf;
    if s.has_choices {
        let all = s.choices.iter().map(|(n, _)| n.clone()).collect::<Vec<_>>().join(" ");
        let fill = |x: &mut String| *x = x.replace(SELF_CHOICES, &all);
        pre.iter_mut().chain(ensures.iter_mut()).for_each(fill);
        for w in wf_items.iter_mut() {
            fill(&mut w.item);
            w.cx.iter_mut().for_each(|c| c.map_text(&fill));
        }
    }
    let mut spec = spec;
    if s.has_choices {
        let all = s.choices.iter().map(|(n, _)| n.clone()).collect::<Vec<_>>().join(" ");
        spec.iter_mut().for_each(|x| *x = x.replace(SELF_CHOICES, &all));
    }
    let wf: Vec<String> = wf_items.iter().map(|w| w.render()).collect();
    let mut named_types = Vec::new();
    let mut seen = Vec::new();
    for (_, t) in d.inputs().iter().chain(d.outputs().iter()) {
        named_closure(t, &prog.types, &mut seen, &mut named_types);
    }
    Ok(Lowered {
        name: lean_decl(&d.name),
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
        decreases,
        choices: s.choices,
        weakly_specified: d.weakly_specified,
        uses_types: s.uses_types,
        ambient_calls: Vec::new(),
        tables: Vec::new(),
        named_types,
        helpers: Vec::new(),
        leaf_lean,
        leaves: s.leaves,
        rel_traits: s.rel_traits,
        block: d.block.clone(),
    })
}

/// The facts Rust guarantees of a value of type `t` (an Aeneas value named
/// `term`) that its Lean type does not state: `String`s and `HashMap`s are
/// bounded by `usize::MAX`; and so inside sequences, options and structs.
fn implicit_facts(term: &str, t: &RType, types: &TypeDefs, stack: &mut Vec<String>, depth: usize) -> Vec<String> {
    let mut out = Vec::new();
    let y = format!("e{}", "'".repeat(depth + 1));
    match t {
        RType::Seq(_, SeqKind::String) => out.push(format!("((Djinn.Vocab.bytes {term}).length : ℤ) ≤ ((Usize.max : ℕ) : ℤ)")),
        RType::Map(..) => out.push(format!("({term}.entries.length : ℤ) ≤ ((Usize.max : ℕ) : ℤ)")),
        RType::Seq(e, kind) if !matches!(kind, SeqKind::Str) => {
            let inner = implicit_facts(&y, e, types, stack, depth + 1);
            if !inner.is_empty() {
                out.push(format!("(∀ {y}, {y} ∈ {term}.val → {})", conj(inner)));
            }
        }
        RType::Option(e) => {
            let inner = implicit_facts(&y, e, types, stack, depth + 1);
            if !inner.is_empty() {
                out.push(format!("(∀ {y}, {term} = some {y} → {})", conj(inner)));
            }
        }
        RType::Named(n) if !stack.contains(n) => {
            if let Some(sd) = types.structs.get(n) {
                stack.push(n.clone());
                for (f, ft) in &sd.fields {
                    out.extend(implicit_facts(&format!("{term}.{}", lean_ident(f)), ft, types, stack, depth));
                }
                stack.pop();
            }
        }
        _ => {}
    }
    out
}

fn named_closure(t: &RType, types: &TypeDefs, seen: &mut Vec<String>, out: &mut Vec<String>) {
    match t {
        RType::Named(n) => {
            if seen.contains(n) {
                return;
            }
            seen.push(n.clone());
            if let Some(sd) = types.structs.get(n) {
                for (_, ft) in &sd.fields {
                    named_closure(ft, types, seen, out);
                }
            }
            if let Some(ed) = types.enums.get(n) {
                for v in &ed.variants {
                    for (_, ft) in &v.fields {
                        named_closure(ft, types, seen, out);
                    }
                }
            }
            if !out.contains(n) {
                out.push(n.clone());
            }
        }
        RType::Seq(e, _) | RType::Option(e) => named_closure(e, types, seen, out),
        RType::Result(a, b) | RType::Map(a, b) => {
            named_closure(a, types, seen, out);
            named_closure(b, types, seen, out);
        }
        _ => {}
    }
}

/// The leaves of every declaration of a program (for the macro): per
/// declaration, its leaves and the callees its leaves call.
pub fn leaves_of(prog: &Program) -> R<Vec<(String, Vec<Leaf>, Vec<String>)>> {
    // a declaration with macro calls inside its constraints is parsed with
    // placeholders at macro-expansion time (`__djinn_macro_call()`), and a
    // dependency's declaration is another crate's: neither gets leaves from
    // this block (`cargo djinn translate` refuses both for now, see
    // docs/LEAVES.md); their signatures still serve as callees
    let mut own = prog.clone();
    own.decls.retain(|d| d.calls.is_empty() && d.krate.is_none());
    let callees = callee_sigs(prog);
    let mut infos = HashMap::new();
    for d in &prog.decls {
        infos.insert(d.name.clone(), decl_info(d));
    }
    let mut out = Vec::with_capacity(own.decls.len());
    for d in crate::dependency_order(&own.decls) {
        let l = lower_decl(d, prog, &infos, &callees, &LeanNames::default()).map_err(|e| e.in_file(d.file))?;
        if let Some(i) = infos.get_mut(&d.name) {
            i.choices = l.choices.clone();
        }
        out.push((l.name, l.leaves, l.rel_traits));
    }
    Ok(out)
}

impl<'a> S<'a> {
    fn avoid(&self, base: String) -> String {
        let mut n = base;
        while self.user_names.contains(&n) || self.env.iter().any(|v| v.rust == n || v.lean == n) || self.binds.iter().any(|(b, _, _)| b == &n) || self.sels.iter().any(|s| s.name == n) {
            n = prime(&n);
        }
        n
    }

    fn fresh(&mut self, base: &str) -> String {
        let n = self.avoid(format!("{base}{}", self.fresh));
        self.fresh += 1;
        n
    }

    fn tn(&self) -> &TypeNames {
        &self.names.types
    }

    /// The Lean name of a leaf of this declaration.
    fn lean_leaf(&self, name: &str) -> String {
        if self.prefix.is_empty() {
            name.to_string()
        } else {
            format!("{}.{name}", self.prefix)
        }
    }

    fn lookup(&self, v: &str) -> Option<&Var> {
        self.env.iter().rev().find(|x| x.rust == v)
    }

    fn ty_of(&self, e: &Expr) -> R<RType> {
        let leaf = Leaf { name: String::new(), block: self.decl.block.clone(), dicts: vec![], params: self.params(&[]), body: e.clone(), ret: LeafRet::Bool };
        let p = crate::leaf::Printer::new(self.prog, &self.callees, &leaf);
        p.ty_of(e)
    }

    fn params(&self, extra: &[(String, RType)]) -> Vec<LeafParam> {
        self.env.iter().map(|v| LeafParam { name: v.rust.clone(), ty: v.ty.clone() }).chain(extra.iter().map(|(n, t)| LeafParam { name: n.clone(), ty: t.clone() })).collect()
    }

    // ------------------------------------------------------------ statements

    /// A statement, with its selection functions and value bindings closed
    /// around it.
    fn statement(&mut self, f: impl FnOnce(&mut Self) -> R<String>) -> R<String> {
        let saved_sels = std::mem::take(&mut self.sels);
        let saved_binds = std::mem::take(&mut self.binds);
        // the selection functions and bound values enter the `wf` context of
        // the leaves inside (universally: `∀ v, leaf = ok v → …`) while the
        // statement is lowered
        let cx_mark = self.cx.len();
        // (a quantifier atom's variable is a parameter of this statement's leaves only)
        let env_mark = self.env.len();
        let r = f(self);
        self.cx.truncate(cx_mark);
        self.env.truncate(env_mark);
        let sels = std::mem::replace(&mut self.sels, saved_sels);
        let binds = std::mem::replace(&mut self.binds, saved_binds);
        let body = r?;
        Ok(close(&sels, &binds, body))
    }

    /// Bind a value for the statement (`∃ v, term = ok v ∧ …`), and for the
    /// context of the `wf` items inside.
    fn bind(&mut self, v: &str, term: String, ty: String) {
        self.cx.push(Cx::Forall(v.to_string(), ty.clone()));
        self.cx.push(Cx::Guard(format!("{term} = ok {v}")));
        self.binds.push((v.to_string(), term, ty));
    }

    /// The statements of a block: a conjunction; each statement's `wf` items
    /// hold under the statements before it.
    fn block(&mut self, ss: &[Stmt], top: bool) -> R<Vec<String>> {
        let mut v = Vec::new();
        let mark = self.cx.len();
        let env_mark = self.env.len();
        for s in ss {
            let t = self.stmt(s)?;
            self.cx.push(Cx::Guard(t.clone()));
            v.push(t);
        }
        self.cx.truncate(mark);
        // a choice (`any`) is in scope to the end of its block
        if !top {
            self.env.truncate(env_mark);
        }
        Ok(v)
    }

    fn stmts(&mut self, ss: &[Stmt]) -> R<String> {
        let v = self.block(ss, false)?;
        Ok(conj(v))
    }

    fn stmt(&mut self, s: &Stmt) -> R<String> {
        let span = s.span;
        match &s.kind {
            StmtKind::Constraint(e) => self.constraint(e),
            StmtKind::ForIn { var, seq, body } => self.statement(|s| {
                let st = s.ty_of(seq)?;
                let elem = match &st {
                    RType::Seq(_, SeqKind::Str | SeqKind::String) => RType::Int { signed: false, bits: 8 },
                    RType::Seq(e, _) => (**e).clone(),
                    _ => return Err(Error::new(seq.span, format!("`for {var} in ..` needs a sequence"))),
                };
                let list = s.seq_value(seq)?;
                let et = leaf_type(&elem, s.tn());
                let v = lean_ident(var);
                s.cx.push(Cx::Forall(v.clone(), et.clone()));
                s.cx.push(Cx::Guard(format!("{v} ∈ {list}")));
                s.binders.push((v.clone(), et));
                s.env.push(Var { rust: var.clone(), ty: elem, lean: v.clone() });
                let b = s.stmts(body);
                s.env.pop();
                s.binders.pop();
                s.cx.pop();
                s.cx.pop();
                Ok(format!("(∀ {v} ∈ {list}, {})", b?))
            }),
            StmtKind::ForRange { var, lo, hi, body } => self.statement(|s| {
                let lo = s.int_value(lo)?;
                let hi = s.int_value(hi)?;
                let v = lean_ident(var);
                s.cx.push(Cx::ForallRange(v.clone(), lo.clone(), hi.clone()));
                s.binders.push((v.clone(), "ℤ".into()));
                s.env.push(Var { rust: var.clone(), ty: RType::MathInt, lean: v.clone() });
                let b = s.stmts(body);
                s.env.pop();
                s.binders.pop();
                s.cx.pop();
                Ok(format!("(∀ {v} : ℤ, {lo} ≤ {v} → {v} < {hi} → {})", b?))
            }),
            StmtKind::Some { binders, body } => {
                let mut bs = Vec::new();
                for (n, t) in binders {
                    let v = lean_ident(n);
                    bs.push(format!("({v} : {})", leaf_type(t, self.tn())));
                    self.cx.push(Cx::Forall(v.clone(), leaf_type(t, self.tn())));
                    self.env.push(Var { rust: n.clone(), ty: t.clone(), lean: v });
                }
                // the items inside hold under the whole body (a `some` value is
                // one the body admits): lower once for the guard, then for real
                let (leaves, wf, choices, fresh) = (self.leaves.len(), self.wf.len(), self.choices.len(), self.fresh);
                let guard = self.stmts(body)?;
                self.leaves.truncate(leaves);
                self.wf.truncate(wf);
                self.choices.truncate(choices);
                self.fresh = fresh;
                self.cx.push(Cx::Guard(guard));
                let b = self.stmts(body);
                self.cx.pop();
                for _ in binders {
                    self.env.pop();
                    self.cx.pop();
                }
                Ok(format!("(∃ {}, {})", bs.join(" "), b?))
            }
            StmtKind::Any { name, ty, wherec } => {
                let (_, term) = self.new_choice(name, &leaf_type(ty, self.tn()));
                self.env.push(Var { rust: name.clone(), ty: ty.clone(), lean: term });
                self.constraint(wherec)
            }
            StmtKind::Cases(alts) => {
                let mut v = Vec::new();
                for a in alts {
                    v.push(self.stmt(a)?);
                }
                Ok(format!("({})", v.join(" ∨ ")))
            }
            StmtKind::If { cond, then, els } => self.statement(|s| {
                let (c, bname) = s.cond(cond)?;
                s.cx.push(Cx::Guard(format!("{bname} = true")));
                let t = s.stmts(then);
                s.cx.pop();
                let t = t?;
                match els {
                    None => Ok(format!("({c} = true → {t})")),
                    Some(e) => {
                        s.cx.push(Cx::Guard(format!("{bname} = false")));
                        let e = s.stmts(e);
                        s.cx.pop();
                        Ok(format!("(({c} = true → {t}) ∧ ({c} = false → {}))", e?))
                    }
                }
            }),
            StmtKind::Implies(c, body) => self.statement(|s| {
                let (c, bname) = s.cond(c)?;
                s.cx.push(Cx::Guard(format!("{bname} = true")));
                let b = s.stmt(body);
                s.cx.pop();
                Ok(format!("({c} = true → {})", b?))
            }),
            StmtKind::Match { scrutinee, arms } => self.statement(|s| s.match_stmt(scrutinee, arms, span)),
        }
    }

    /// A condition: bound to a name (`∃ b, leaf = ok b ∧ …`); returns the name.
    fn cond(&mut self, c: &Expr) -> R<(String, String)> {
        let (e2, _) = self.atoms(c)?;
        let app = self.leaf(e2, LeafRet::Bool, &[])?;
        let b = self.fresh("b_");
        self.bind(&b, app, "Bool".into());
        Ok((b.clone(), b))
    }

    /// A top-level constraint.
    fn constraint(&mut self, e: &Expr) -> R<String> {
        self.statement(|s| {
            let (e2, _) = s.atoms(e)?;
            let app = s.leaf(e2, LeafRet::Bool, &[])?;
            Ok(format!("{app} = ok true"))
        })
    }

    fn match_stmt(&mut self, scrutinee: &Expr, arms: &[Arm], span: proc_macro2::Span) -> R<String> {
        let ty = self.ty_of(scrutinee)?;
        let builtin = matches!(&ty, RType::Option(_) | RType::Result(..));
        let (ename, edef) = match &ty {
            RType::Named(n) => {
                let d = self.prog.types.enums.get(n).cloned().ok_or_else(|| Error::new(scrutinee.span, format!("`{n}` is not an enum declared in the specification file")))?;
                self.uses_types = true;
                (n.clone(), d)
            }
            RType::Option(inner) => ("Option".to_string(), EnumDef { name: "Option".into(), variants: vec![VariantDef { name: "None".into(), fields: vec![] }, VariantDef { name: "Some".into(), fields: vec![(None, (**inner).clone())] }] }),
            RType::Result(a, b) => ("Result".to_string(), EnumDef { name: "Result".into(), variants: vec![VariantDef { name: "Ok".into(), fields: vec![(None, (**a).clone())] }, VariantDef { name: "Err".into(), fields: vec![(None, (**b).clone())] }] }),
            _ => return Err(Error::new(scrutinee.span, "`match` needs a value of a user enum type, an `Option` or a `Result`")),
        };
        let st = self.value(scrutinee, &ty)?;
        let ctor = |v: &str| match (builtin, v) {
            (true, "Some") => "some".to_string(),
            (true, "None") => "none".to_string(),
            _ => v.to_string(),
        };
        let mut lines = Vec::new();
        let mut prev_pats: Vec<String> = Vec::new();
        let mut covered: Vec<String> = Vec::new();
        let mut has_wild = false;
        for a in arms {
            match &a.pat {
                Pattern::Wild => {
                    has_wild = true;
                    self.cx.push(Cx::MatchArm(st.clone(), "_".into(), prev_pats.clone(), edef.variants.len()));
                    let b = self.stmts(&a.body);
                    self.cx.pop();
                    prev_pats.push("_".into());
                    lines.push(format!("| _ => {}", b?));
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
                    let mut lean_binders = Vec::new();
                    let env_mark = self.env.len();
                    for (k, ((_, fty), binder)) in vdef.fields.iter().zip(field_names.iter()).enumerate() {
                        match binder {
                            None => lean_binders.push("_".to_string()),
                            Some(b) => {
                                let lean = self.avoid(lean_ident(&format!("{b}_{k}")));
                                lean_binders.push(lean.clone());
                                self.env.push(Var { rust: b.clone(), ty: fty.clone(), lean: to_leaf(&lean, fty) });
                            }
                        }
                    }
                    let pat = if lean_binders.is_empty() { format!(".{}", ctor(variant)) } else { format!(".{} {}", ctor(variant), lean_binders.join(" ")) };
                    self.cx.push(Cx::MatchArm(st.clone(), pat.clone(), prev_pats.clone(), edef.variants.len()));
                    let b = self.stmts(&a.body);
                    self.cx.pop();
                    self.env.truncate(env_mark);
                    prev_pats.push(pat.clone());
                    lines.push(format!("| {pat} => {}", b?));
                }
            }
        }
        if !has_wild {
            let missing: Vec<&str> = edef.variants.iter().map(|v| v.name.as_str()).filter(|v| !covered.iter().any(|c| c == v)).collect();
            if !missing.is_empty() {
                return Err(Error::new(span, format!("non-exhaustive `match` on `{ename}`: missing {}", missing.iter().map(|m| format!("`{ename}::{m}`")).collect::<Vec<_>>().join(", "))));
            }
        }
        Ok(format!("(match {st} with {})", lines.join(" ")))
    }

    // ------------------------------------------------------------ values

    /// The Lean term of an integer-valued expression: a literal or a variable
    /// as it is, anything else as a bound value leaf.
    fn int_value(&mut self, e: &Expr) -> R<String> {
        match &e.kind {
            ExprKind::Int(n) => return Ok(format!("({n} : ℤ)")),
            ExprKind::Var(v) => {
                if let Some(x) = self.lookup(v) {
                    match &x.ty {
                        RType::MathInt => return Ok(x.lean.clone()),
                        RType::Int { .. } => return Ok(format!("({}.val : ℤ)", x.lean)),
                        _ => {}
                    }
                }
            }
            _ => {}
        }
        self.value(e, &RType::MathInt)
    }

    /// The Lean `List` term of a sequence-valued expression.
    fn seq_value(&mut self, e: &Expr) -> R<String> {
        let t = self.ty_of(e)?;
        if let ExprKind::Var(v) = &e.kind {
            if let Some(x) = self.lookup(v) {
                if matches!(x.ty, RType::Seq(_, SeqKind::String)) {
                    return Ok(format!("(Djinn.Vocab.bytes {})", x.lean));
                }
                return Ok(format!("{}.val", x.lean));
            }
        }
        if matches!(t, RType::Seq(_, SeqKind::String | SeqKind::Str)) {
            let v = self.value(e, &t)?;
            return Ok(format!("(Djinn.Vocab.bytes {v})"));
        }
        let v = self.value(e, &t)?;
        Ok(format!("{v}.val"))
    }

    /// The Lean term of an expression's value: a variable as it is, anything
    /// else as a value leaf bound in the statement (`∃ v, leaf = ok v ∧ …`).
    /// Sequences come as `Slice`s, other values as the Aeneas type.
    fn value(&mut self, e: &Expr, t: &RType) -> R<String> {
        if let ExprKind::Var(v) = &e.kind {
            if let Some(x) = self.lookup(v) {
                return Ok(x.lean.clone());
            }
        }
        let (e2, _) = self.atoms(e)?;
        let app = self.leaf(e2, LeafRet::Value(t.clone()), &[])?;
        let v = self.fresh("v_");
        self.bind(&v, app, owned_type(t, self.tn()));
        // a sequence value is an owned `Vec`; as a leaf argument, a `Slice`
        Ok(match t {
            RType::Seq(_, SeqKind::String | SeqKind::Str) => v,
            RType::Seq(..) => format!("(alloc.vec.Vec.deref {v})"),
            _ => v,
        })
    }

    // ------------------------------------------------------------ leaves

    /// Register a leaf over the variables in scope (plus `extra`), with the
    /// dictionaries its body needs; returns its Lean application.
    fn leaf(&mut self, body: Expr, ret: LeafRet, extra: &[(String, RType)]) -> R<String> {
        let mut callees = Vec::new();
        body.callees(&mut callees);
        let mut dicts: Vec<String> = Vec::new();
        for c in callees {
            if self.infos.contains_key(&c) && !dicts.contains(&c) {
                dicts.push(c);
            }
        }
        let k = self.leaves.len();
        let name = leaf_name(&self.decl.name, k);
        let leaf = Leaf { name: name.clone(), block: self.decl.block.clone(), dicts: dicts.clone(), params: self.params(extra), body, ret };
        // the body must print (the macro reports the error at build time; here too)
        crate::leaf::leaf_fn(self.prog, &self.callees, &leaf)?;
        self.leaves.push(leaf);
        let mut insts = Vec::new();
        let mut units = Vec::new();
        for c in &dicts {
            if !self.rel_traits.contains(c) {
                self.rel_traits.push(c.clone());
            }
            let sel = self.sel_for(c)?;
            let n = self.callees[c].inputs.len();
            let args: Vec<String> = (0..n).map(|i| format!("a{i}")).collect();
            let tuple = if n == 0 { "()".to_string() } else { format!("({})", args.join(", ")) };
            insts.push(format!("⟨fun _ {}=> {sel} {tuple}⟩", args.iter().map(|a| format!("{a} ")).collect::<String>()));
            units.push("()".to_string());
        }
        let lean_name = self.lean_leaf(&name);
        let args: Vec<String> = self.env.iter().map(|v| v.lean.clone()).chain(extra.iter().map(|(n, _)| lean_ident(n))).collect();
        let app = format!("({lean_name}{}{}{})", sp(&insts.join(" ")), sp(&units.join(" ")), sp(&args.join(" ")));
        // well-formedness: the leaf evaluates (a diagnostic; stated only for
        // a leaf with a partial operation or a call, the others cannot fail)
        if may_fail(&self.leaves[k].body) {
            self.wf.push(WfItem { cx: self.cx.clone(), item: format!("∃ r_, {app} = ok r_") });
        }
        Ok(app)
    }

    /// The selection function of callee `g` in the current statement.
    fn sel_for(&mut self, g: &str) -> R<String> {
        if let Some(s) = self.sels.iter().find(|s| s.callee == g) {
            return Ok(s.name.clone());
        }
        let sig = self.callees[g].clone();
        let info = self.infos[g].clone();
        if matches!(sig.output, RType::Seq(_, SeqKind::Array(_))) {
            return Err(Error::new(self.decl.name_span, format!("`{g}` returns an array: a call of it inside a constraint is not supported (compare its output as a slice through a `some` binder, or make the output a `Vec`)")));
        }
        let n = sig.inputs.len();
        let arg_ty = if n == 0 { "Unit".to_string() } else { sig.inputs.iter().map(|(_, t)| paren(&leaf_type(t, self.tn()))).collect::<Vec<_>>().join(" × ") };
        let out_ty = owned_type(&sig.output, self.tn());
        // the relation's binders, named clear of the declaration's variables
        let av = self.avoid("a_".to_string());
        let vv = self.avoid("v_".to_string());
        let projs: Vec<String> = (0..n).map(|i| from_leaf(&projection(&av, i, n), &sig.inputs[i].1)).collect();
        let args = projs.join(" ");
        let name = self.avoid(format!("sel_{g}"));
        let rel = if g == self.decl.name {
            // a recursive call: below the measure, from the relation being defined
            if self.dec_leaves.is_empty() {
                return Err(Error::new(self.decl.name_span, format!("`{g}` is recursive: give it a `#[decreases(..)]` measure")));
            }
            let inputs: Vec<String> = self.env.iter().take(self.decl.inputs().len()).map(|v| v.lean.clone()).collect();
            let lt = if self.dec_leaves.len() == 1 {
                format!("Djinn.Vocab.measure ({} {}) < Djinn.Vocab.measure ({} {})", self.dec_leaves[0], args, self.dec_leaves[0], inputs.join(" "))
            } else {
                let l: Vec<String> = self.dec_leaves.iter().map(|d| format!("Djinn.Vocab.measure ({d} {args})")).collect();
                let r: Vec<String> = self.dec_leaves.iter().map(|d| format!("Djinn.Vocab.measure ({d} {})", inputs.join(" "))).collect();
                format!("Prod.Lex (· < ·) (· < ·) ({}) ({})", l.join(", "), r.join(", "))
            };
            let gl = lean_decl(g);
            let app = if self.has_choices { format!("{gl}_body {args} {SELF_CHOICES} {vv}") } else { format!("{gl}_spec {args} {vv}") };
            format!("fun {av} {vv} => ∃ _ : {lt}, {app}")
        } else if info.weakly_specified {
            if info.choices.is_empty() {
                return Err(Error::new(self.decl.name_span, format!("`{g}` is weakly specified and mutually recursive with this declaration; that is not supported")));
            }
            let mut lifted = Vec::new();
            for (cn, ct) in info.choices.clone() {
                let (_, term) = self.new_choice(&format!("{g}_{}", cn.trim_start_matches('«').trim_end_matches('»')), &ct);
                lifted.push(term);
            }
            format!("fun {av} {vv} => {}_body {args} {} {vv}", lean_decl(g), lifted.join(" "))
        } else {
            format!("fun {av} {vv} => {}_spec {args} {vv}", lean_decl(g))
        };
        let rel = if n == 0 { rel.replacen(&format!("fun {av} {vv} =>"), &format!("fun (_ : Unit) {vv} =>"), 1) } else { rel };
        let ty = format!("{arg_ty} → Result {}", paren(&out_ty));
        self.cx.push(Cx::Forall(name.clone(), ty.clone()));
        self.cx.push(Cx::Guard(format!("Djinn.Vocab.Selects ({rel}) {name}")));
        self.sels.push(Sel { callee: g.to_string(), name: name.clone(), ty, rel });
        Ok(name)
    }

    /// A fresh choice: a function of the inputs and of the binders in scope
    /// into `ty` (a Lean type), named after `name`.
    fn new_choice(&mut self, name: &str, ty: &str) -> (String, String) {
        let mut lean = lean_ident(name);
        let mut k = 1;
        while self.choices.iter().any(|(n, _)| n == &lean) || self.input_names.contains(&lean) || (k > 1 && self.user_names.contains(&lean)) || self.env.iter().any(|v| v.lean == lean) {
            lean = lean_ident(&format!("{name}_{k}"));
            k += 1;
        }
        let mut fun_ty: Vec<String> = self.input_tys.iter().map(|t| paren(t)).collect();
        fun_ty.extend(self.binders.iter().map(|(_, t)| paren(t)));
        fun_ty.push(ty.to_string());
        self.choices.push((lean.clone(), fun_ty.join(" → ")));
        let args: Vec<String> = self.input_names.iter().cloned().chain(self.binders.iter().map(|(n, _)| n.clone())).collect();
        let term = if args.is_empty() { lean.clone() } else { format!("({lean} {})", args.join(" ")) };
        (lean, term)
    }

    // ------------------------------------------------------------ atoms

    /// Replace every quantifier atom of `e` by a fresh variable, bound in the
    /// statement to the atom's Lean value. Returns the rewritten expression
    /// and the variables added (name, type), which `leaf` takes from the
    /// environment.
    fn atoms(&mut self, e: &Expr) -> R<(Expr, Vec<(String, RType)>)> {
        let mut added = Vec::new();
        let e2 = self.atoms_in(e, &mut added)?;
        Ok((e2, added))
    }

    fn atoms_in(&mut self, e: &Expr, added: &mut Vec<(String, RType)>) -> R<Expr> {
        use ExprKind as K;
        let span = e.span;
        let atom = |s: &mut Self, lean: String, ty: RType, added: &mut Vec<(String, RType)>| -> Expr {
            let n = s.fresh("q_");
            s.bind(&n, lean, leaf_type(&ty, s.tn()));
            s.env.push(Var { rust: n.clone(), ty: ty.clone(), lean: n.clone() });
            added.push((n.clone(), ty));
            Expr::new(span, K::Var(n))
        };
        match &e.kind {
            K::InDomain(x, f) => {
                let (xt, xty) = self.arg_value(x)?;
                let sig = self.callees.get(f).cloned().ok_or_else(|| Error::new(span, format!("`domain({f})`: `{f}` is not a declaration")))?;
                if sig.inputs.len() != 1 {
                    return Err(Error::new(span, format!("`domain({f})` needs a declaration with exactly one input")));
                }
                let _ = xty;
                let xt = from_leaf(&xt, &sig.inputs[0].1);
                let lean = format!("ok (decide (∃ v_, {}_spec {xt} v_))", lean_decl(f));
                Ok(atom(self, lean, RType::Bool, added))
            }
            K::InRange(x, f) => {
                let (xt, _) = self.arg_value(x)?;
                let sig = self.callees.get(f).cloned().ok_or_else(|| Error::new(span, format!("`range({f})`: `{f}` is not a declaration")))?;
                if sig.inputs.len() != 1 {
                    return Err(Error::new(span, format!("`range({f})` needs a declaration with exactly one input")));
                }
                let it = aeneas_type(&sig.inputs[0].1, self.tn());
                let xt = match &sig.output {
                    RType::Seq(_, SeqKind::Slice | SeqKind::Array(_) | SeqKind::Vec) => format!("⟨{xt}⟩"),
                    _ => xt,
                };
                let lean = format!("ok (decide (∃ a_ : {it}, {}_spec a_ {xt}))", lean_decl(f));
                Ok(atom(self, lean, RType::Bool, added))
            }
            K::Method(m) => {
                let helper = |s: &mut Self, kind: &str, seq: &Expr, var: &str, pred: &Expr, ty: RType, added: &mut Vec<(String, RType)>| -> R<Expr> {
                    let st = s.ty_of(seq)?;
                    let elem = match &st {
                        RType::Seq(_, SeqKind::Str | SeqKind::String) => RType::Int { signed: false, bits: 8 },
                        RType::Seq(e, _) => (**e).clone(),
                        _ => return Err(Error::new(seq.span, "a sequence was expected")),
                    };
                    let list = s.seq_value(seq)?;
                    let y = lean_ident(var);
                    let ret = if kind == "mapSumM" { LeafRet::Value(RType::MathInt) } else { LeafRet::Bool };
                    let (p2, _) = s.atoms(pred)?;
                    let app = s.leaf_under(p2, ret, &[(var.to_string(), elem)], &[y.clone()])?;
                    let extra = if kind == "filterSumM" { format!(" (fun {y} => ({y}.val : ℤ))") } else { String::new() };
                    let lean = format!("Djinn.Vocab.{kind} (fun {y} => {app}){extra} {list}");
                    Ok(atom(s, lean, ty, added))
                };
                match &**m {
                    Method::Count { seq, var, pred } => helper(self, "countM", seq, var, pred, RType::MathInt, added),
                    Method::All { seq, var, pred } => helper(self, "allM", seq, var, pred, RType::Bool, added),
                    Method::Any { seq, var, pred } => helper(self, "anyM", seq, var, pred, RType::Bool, added),
                    Method::FilterSum { seq, var, pred } => helper(self, "filterSumM", seq, var, pred, RType::MathInt, added),
                    Method::MapSum { seq, var, body } => helper(self, "mapSumM", seq, var, body, RType::MathInt, added),
                    Method::Sum(seq) => {
                        let list = self.seq_value(seq)?;
                        let lean = format!("ok (({list}.map (fun y_ => (y_.val : ℤ))).sum)");
                        Ok(atom(self, lean, RType::MathInt, added))
                    }
                    Method::Windows2All { seq, var, pred } => {
                        let st = self.ty_of(seq)?;
                        let elem = match &st {
                            RType::Seq(e, _) => (**e).clone(),
                            _ => return Err(Error::new(seq.span, "a sequence was expected")),
                        };
                        let list = self.seq_value(seq)?;
                        let (a, b) = (self.avoid(format!("{var}_a")), self.avoid(format!("{var}_b")));
                        let p = subst_window(pred, var, &a, &b);
                        let (p2, _) = self.atoms(&p)?;
                        let app = self.leaf_under(p2, LeafRet::Bool, &[(a.clone(), elem.clone()), (b.clone(), elem)], &[a.clone(), b.clone()])?;
                        let lean = format!("Djinn.Vocab.windows2AllM (fun {a} {b} => {app}) {list}");
                        Ok(atom(self, lean, RType::Bool, added))
                    }
                    Method::RangeSum { lo, hi, filter, var, body } => {
                        let lo = self.int_value(lo)?;
                        let hi = self.int_value(hi)?;
                        let y = lean_ident(var);
                        let f = match filter {
                            Some((fv, pred)) => {
                                let fy = lean_ident(fv);
                                let (p2, _) = self.atoms(pred)?;
                                let app = self.leaf_under(p2, LeafRet::Bool, &[(fv.clone(), RType::MathInt)], &[fy.clone()])?;
                                format!("(fun {fy} => {app})")
                            }
                            None => "(fun _ => ok true)".to_string(),
                        };
                        let (b2, _) = self.atoms(body)?;
                        let app = self.leaf_under(b2, LeafRet::Value(RType::MathInt), &[(var.clone(), RType::MathInt)], &[y.clone()])?;
                        let lean = format!("Djinn.Vocab.rangeSumM {lo} {hi} {f} (fun {y} => {app})");
                        Ok(atom(self, lean, RType::MathInt, added))
                    }
                    _ => {
                        let mut f = |x: &Expr| -> Expr { self.atoms_in(x, added).unwrap_or_else(|_| x.clone()) };
                        Ok(e.map_children(&mut f))
                    }
                }
            }
            _ => {
                let mut err: Option<Error> = None;
                let mut f = |x: &Expr| -> Expr {
                    match self.atoms_in(x, added) {
                        Ok(y) => y,
                        Err(e) => {
                            if err.is_none() {
                                err = Some(e);
                            }
                            x.clone()
                        }
                    }
                };
                let out = e.map_children(&mut f);
                match err {
                    Some(e) => Err(e),
                    None => Ok(out),
                }
            }
        }
    }

    /// A leaf whose parameters are the scope plus `extra` (bound by a Lean
    /// `fun` named `lean_names`).
    fn leaf_under(&mut self, body: Expr, ret: LeafRet, extra: &[(String, RType)], lean_names: &[String]) -> R<String> {
        for ((n, t), l) in extra.iter().zip(lean_names) {
            self.env.push(Var { rust: n.clone(), ty: t.clone(), lean: l.clone() });
        }
        let r = self.leaf(body, ret, &[]);
        for _ in extra {
            self.env.pop();
        }
        r
    }

    /// The value of an argument of `domain`/`range`: its Lean term and type.
    fn arg_value(&mut self, x: &Expr) -> R<(String, RType)> {
        let t = self.ty_of(x)?;
        let v = self.value(x, &t)?;
        Ok((v, t))
    }
}

/// Can the leaf fail: does its body index, slice, divide, convert, call, ..?
fn may_fail(e: &Expr) -> bool {
    e.any(&|x: &Expr| match &x.kind {
        ExprKind::Index(..) | ExprKind::Slice(..) | ExprKind::Call(..) | ExprKind::Cast(..) | ExprKind::Ctor(..) | ExprKind::Variant { .. } => true,
        ExprKind::Bin(op, _, _) => matches!(op, BinOp::Div | BinOp::Rem | BinOp::Shl | BinOp::Shr | BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor),
        ExprKind::Method(m) => matches!(&**m, Method::Pow(..) | Method::Unwrap(_) | Method::First(_) | Method::Last(_) | Method::AsBytes(_) | Method::BitCount(..) | Method::Rotate(..) | Method::Wrapping(..)),
        _ => false,
    })
}

fn projection(a: &str, i: usize, n: usize) -> String {
    if n == 1 {
        return a.to_string();
    }
    let mut s = a.to_string();
    for _ in 0..i {
        s.push_str(".2");
    }
    if i + 1 < n {
        s.push_str(".1");
    }
    s
}

fn conj(ps: Vec<String>) -> String {
    match ps.len() {
        0 => "True".into(),
        1 => ps.into_iter().next().unwrap(),
        _ => format!("({})", ps.join(" ∧ ")),
    }
}

fn sp(s: &str) -> String {
    if s.trim().is_empty() {
        String::new()
    } else {
        format!(" {}", s.trim())
    }
}

/// The selection functions and value bindings closed around a proposition.
fn close(sels: &[Sel], binds: &[(String, String, String)], body: String) -> String {
    let mut out = body;
    for (v, t, ty) in binds.iter().rev() {
        out = format!("(∃ ({v} : {ty}), {t} = ok {v} ∧ {out})");
    }
    for s in sels.iter().rev() {
        out = format!("(∃ ({} : {}), Djinn.Vocab.Selects ({}) {} ∧ {out})", s.name, s.ty, s.rel, s.name);
    }
    out
}

/// `w[0]` → `a`, `w[1]` → `b` in a `windows(2)` predicate.
fn subst_window(e: &Expr, w: &str, a: &str, b: &str) -> Expr {
    if let ExprKind::Index(s, i) = &e.kind {
        if let (ExprKind::Var(v), ExprKind::Int(k)) = (&s.kind, &i.kind) {
            if v == w {
                let n = if k == "0" { a } else { b };
                return Expr::new(e.span, ExprKind::Var(n.to_string()));
            }
        }
    }
    e.map_children(&mut |x| subst_window(x, w, a, b))
}
