//! Djinn: write specifications only, as Rust macros. An LLM implements them
//! in a `solution` module and proves them in Lean against the Aeneas model.
//!
//! ```ignore
//! djinn::djinn! {
//!     #[total]
//!     pub rel perm(list: &[i32]) -> t: Vec<i32> { … }
//!
//!     #[requires(!list.is_empty())]
//!     pub fn max(list: &[i32]) -> r: i32 {
//!         r in list;
//!         for x in list { x <= r }
//!     }
//! }
//! ```
//!
//! A `fn` expands to a delegation stub `pub fn max(list: &[i32]) -> i32 {
//! crate::solution::max(list) }`; a `rel` expands to nothing executable.
//! The constraint language is documented in DESIGN.md. Lean obligations
//! are produced by `cargo djinn`, not by these macros. `func!` and `rel!`
//! remain as single-item forms.
//!
//! The crate is `no_std` (it only re-exports the proc macros), so that a crate
//! using it can be `no_std` (core + alloc) too: see `djinn::no_std_mod!`.
//!
//! Beside each `fn` the macro also emits its boundary companions (not
//! translated, not verified): `f_pre(..) -> bool`, the `#[requires]` as
//! executable Rust, and `f_checked(..) -> Result<R, PreconditionFailed>`,
//! which checks them and only then calls `f`. Unverified glue calls
//! `f_checked` where it cannot prove the precondition itself; see
//! `PreconditionFailed` and docs/implementation-notes/CHECKED_CALLS.md.
#![no_std]

/// A `djinn!` fn's `#[requires]` did not hold at a checked call
/// (`<f>_checked(..)`): the function was not called.
///
/// `clause` is the 1-based index of the first failing `requires` of
/// `function`, `requires` its text. An arithmetic overflow, a division by
/// zero or an index out of bounds while evaluating a clause counts as the
/// clause failing (the check is fail-closed).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct PreconditionFailed {
    pub function: &'static str,
    pub clause: u32,
    pub requires: &'static str,
}

impl core::fmt::Display for PreconditionFailed {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "precondition of `{}` does not hold: requires #{} `{}`", self.function, self.clause, self.requires)
    }
}

impl core::error::Error for PreconditionFailed {}

#[doc(hidden)]
pub use djinn_macros::__solution_no_std;
pub use djinn_macros::{djinn, expr, func, ghost, no_std_mod, rel, solution, stmts};
