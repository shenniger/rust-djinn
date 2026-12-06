//! The lowered form of a declaration: the record the Lean emitter (`emit`)
//! and the Verus emitter (`emit_verus`) render, produced by `spec` (Lean, from
//! the leaves) and `lower_verus`. Data only, plus the `wf` context helpers.

use crate::ast::*;
use crate::types::*;

/// What the lowering of other declarations needs to know about a callee.
#[derive(Clone, Debug)]
pub struct DeclInfo {
    pub kind: Kind,
    pub inputs: Vec<RType>,
    pub outputs: Vec<RType>,
    pub has_pre: bool,
    pub total: bool,
    /// `#[weakly_specified]`: a caller lifts its choices into its own.
    pub weakly_specified: bool,
    /// Its choices, own and lifted, as `Lowered::choices`: known once it is
    /// lowered, which is why callees are lowered before their callers.
    pub choices: Vec<(String, String)>,
}

#[derive(Clone, Debug)]
pub struct Lowered {
    /// The Lean form of the declaration's name: a dependency's
    /// `ukanren::appendo` is `ukanren.appendo` (see `lean_decl`).
    pub name: String,
    /// A declaration of a Djinn dependency: the crate (`Decl::krate`).
    pub dep: Option<String>,
    pub kind: Kind,
    pub total: bool,
    /// Spec-level inputs: `(v_old, List I32)`.
    pub inputs: Vec<(String, RType)>,
    pub outputs: Vec<(String, RType)>,
    /// Implementation parameters as Aeneas sees them: `(v, Vec I32)`.
    pub impl_params: Vec<(String, RType)>,
    /// The implementation parameters taken by shared reference (`&State`).
    pub impl_shared: Vec<String>,
    pub pre: Vec<String>,
    pub spec: Vec<String>,
    pub ensures: Vec<String>,
    pub wf: Vec<String>,
    /// The same items with their structure: `wf[i]` is `wf_items[i].render()`
    /// (the context the item holds in, outermost first, and the item itself).
    /// The emitter's shared-guard form of the `wf` obligation reads it
    /// (`EmitCx::wf_linear`); empty in the Verus backend.
    pub wf_items: Vec<WfItem>,
    /// A recursive declaration: the `#[decreases]` measures as `ℤ` terms.
    pub decreases: Vec<String>,
    /// The implementer's choices: Lean name and type. Each is a function of
    /// the inputs (in their views) and of the `for` variables around its
    /// statement (or around the call site, for a choice lifted from a weakly
    /// specified callee), into the view of its type. Extra arguments of
    /// `_body`, existentially closed in `_spec`.
    pub choices: Vec<(String, String)>,
    /// `#[weakly_specified]`.
    pub weakly_specified: bool,
    /// Does the declaration (signature or body) mention a user type, so that
    /// `Spec.lean` needs the Aeneas `Types` module?
    pub uses_types: bool,
    /// Ambient functions the declaration calls (`Spec.lean` then needs the
    /// Aeneas `Funs` module, and Charon must translate them).
    pub ambient_calls: Vec<String>,
    /// The array constants the declaration mentions: name, Aeneas element
    /// type, elements in decimal (`Spec.lean` defines each once).
    pub tables: Vec<(String, RType, Vec<String>)>,
    /// The user types of the signature and every user type their fields
    /// mention, each after the types it contains (`Spec.lean` derives
    /// `Inhabited` for them in this order).
    pub named_types: Vec<String>,
    /// Backend-specific definitions the relations refer to, (name, text),
    /// emitted once each before the relations: the Verus backend's
    /// structural-equality `spec fn`s for the user types that hold sequences
    /// (`lower_verus::eq_fn`). Always empty in the Lean backend.
    pub helpers: Vec<(String, String)>,
    /// The leaves of the declaration (Lean backend): the Rust functions the
    /// macro emits and `Spec.lean` applies, in order of creation.
    pub leaves: Vec<crate::leaf::Leaf>,
    /// The Lean names of `leaves` (`Lz77.spec.djinn_leaf_f_0`), for the
    /// `djinn_leaves` simp set `Spec.lean` declares.
    pub leaf_lean: Vec<String>,
    /// The declarations the leaves call through dictionaries (`leaf::rel_trait`).
    pub rel_traits: Vec<String>,
    /// The block of the declaration (`Decl::block`).
    pub block: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Cx {
    Forall(String, String),
    ForallRange(String, String, String),
    Guard(String),
    /// `match scrut with | pat => P | _ => True`
    /// scrutinee, this arm's pattern, the patterns of the arms before it,
    /// and the number of variants of the enum (a wildcard arm is emitted only
    /// while the arms so far leave some uncovered: Lean rejects a redundant one)
    MatchArm(String, String, Vec<String>, usize),
}

/// One well-formedness item as lowered: the context it holds in (outermost
/// first) and the item. `render` is the text `Lowered::wf` holds.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WfItem {
    pub cx: Vec<Cx>,
    pub item: String,
}

impl Cx {
    /// The text of this context around `p` (what `L::wrap` writes).
    pub fn around(&self, p: &str) -> String {
        match self {
            Cx::Forall(x, t) => format!("∀ {x} : {t}, {p}"),
            Cx::ForallRange(i, lo, hi) => format!("∀ {i} : ℤ, {lo} ≤ {i} → {i} < {hi} → {p}"),
            Cx::Guard(g) => format!("{g} → {p}"),
            Cx::MatchArm(s, pat, prev, nvariants) => {
                // the item holds in this arm only: the earlier arms are
                // vacuous, and so is the rest unless this arm is the `_`
                let before: String = prev.iter().map(|q| format!("| {q} => True ")).collect();
                if pat == "_" {
                    format!("(match {s} with {before}| _ => {p})")
                } else if prev.len() + 1 < *nvariants {
                    format!("(match {s} with {before}| {pat} => {p} | _ => True)")
                } else {
                    format!("(match {s} with {before}| {pat} => {p})")
                }
            }
        }
    }

    pub fn map_text(&mut self, f: &impl Fn(&mut String)) {
        match self {
            Cx::Forall(x, t) => {
                f(x);
                f(t)
            }
            Cx::ForallRange(i, lo, hi) => {
                f(i);
                f(lo);
                f(hi)
            }
            Cx::Guard(g) => f(g),
            Cx::MatchArm(s, pat, prev, _) => {
                f(s);
                f(pat);
                prev.iter_mut().for_each(f)
            }
        }
    }
}

impl WfItem {
    pub fn render(&self) -> String {
        self.cx.iter().rev().fold(self.item.clone(), |p, c| c.around(&p))
    }
}


/// `n'`, inside the guillemets of an escaped name (`«end'»`): Rust names never
/// contain `'`, so a primed name is none of the source's.
pub fn prime(n: &str) -> String {
    match n.strip_suffix('»') {
        Some(inner) => format!("{inner}'»"),
        None if lean_ident(n) != n => format!("«{n}'»"),
        None => format!("{n}'"),
    }
}

/// Placeholder in a self-call of a declaration with choices: the choice
/// functions, passed on unchanged, are all known only once the whole body
/// is lowered.
pub const SELF_CHOICES: &str = "⟪SELF_CHOICES⟫";

pub fn decl_info(d: &Decl) -> DeclInfo {
    DeclInfo {
        kind: d.kind,
        inputs: d.inputs().into_iter().map(|(_, t)| t).collect(),
        outputs: d.outputs().into_iter().map(|(_, t)| t).collect(),
        // the implicit preconditions too (a `String`'s UTF-8 and length, a map's
        // size, an array's length): callers owe them like `requires`
        has_pre: !d.requires.is_empty() || d.inputs().iter().any(|(_, t)| matches!(t, RType::Seq(_, SeqKind::String | SeqKind::Array(_)) | RType::Map(..))),
        total: d.total || d.kind == Kind::Func,
        weakly_specified: d.weakly_specified,
        choices: Vec::new(),
    }
}


/// The Lean name of a declaration: `dep::name` (a Djinn dependency's) is
/// `dep.name`, a dotted name inside the crate's namespace.
pub fn lean_decl(name: &str) -> String {
    name.replace("::", ".")
}

pub fn undeclared_call(f: &str, reason: Option<&str>) -> String {
    match reason {
        Some(r) => format!("`{f}` is a function of this file but a constraint cannot call it: {r}. Constraints call the specification's `fn`s and `rel`s, the vocabulary's methods, and the file's ordinary functions over scalars, `bool`, `char`, `Option`s of those and the file's own types (their meaning is their Rust code, translated by Aeneas: trusted, like the rest of this file)"),
        None => format!("`{f}` is neither a `fn` or `rel` of the specification nor a function of this file. A constraint may call the specification's own declarations, the vocabulary's methods, and the ordinary functions written in this file (trusted Rust, translated by Aeneas). If `{f}` does I/O, it belongs in a driver beside the block (DESIGN.md §7)"),
    }
}
