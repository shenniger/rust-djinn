//! The trusted part of the specification language: everything that gives a
//! `djinn!` block its meaning.
//!
//! A `PASS` of `cargo djinn verify` rests on these modules (and on Charon,
//! Aeneas and Lean). Everything outside this directory only *rejects*
//! specifications (`check`), helps the human and the agent (`project`'s
//! fingerprints, the guide, the smoke test, and `conjecture`: the former
//! lowering, which only states `sorry`-conjectures for the implementer to
//! prove) or belongs to the Verus backend (`lower_verus`, `emit_verus`,
//! `ambient_verus`, `pre` for the checked-call boundary), and cannot change
//! what a verified function means.
//!
//! What each module is trusted for:
//! - `ast`, `parse`, `cfg`: the grammar, and which items are active under the
//!   crate's features. A mis-parse that still parses would silently change a
//!   specification's meaning; the leaves make most of those loud, because
//!   rustc parses the printed leaf again.
//! - `leaf`: the printer of one constraint as a Rust function over the ghost
//!   crate, and the ghost crate itself. Charon and Aeneas then give the
//!   function its meaning; the printer's rules are the only place where the
//!   DSL's reading of an operator (mathematical `+`, Euclidean `/`, a cast as
//!   the identity on the value) is decided.
//! - `spec`: the structural lowering: how `for`, `some`, `cases`, `if`, `=>`,
//!   `match`, `any` and relation calls (through selection functions) combine
//!   leaves into `Spec.lean`, and the `wf` items.
//! - `types`: Rust types as Aeneas types.
//! - `emit`: `Spec.lean`, `Vocab.lean` (the selection-function predicate and
//!   the monadic quantifier helpers), the obligations, `Statements.lean` and
//!   the audit template.
//! - `lowered`: the record the emitters render (data only).
//! - `ghost_models`: the Lean meaning of each ghost item, one line each.

pub mod ast;
pub mod cfg;
pub mod emit;
pub mod ghost_models;
pub mod leaf;
pub mod lowered;
pub mod parse;
pub mod spec;
pub mod types;
