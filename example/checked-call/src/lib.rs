//! Checked calls at the glue boundary (docs/implementation-notes/CHECKED_CALLS.md): `spec.rs` is
//! verified; `glue.rs` (a Rust API over it) is not, and calls the verified
//! functions through their checked companions.

pub mod spec;
pub mod glue;

#[forbid(unsafe_code)]
#[path = "../djinn/solution/mod.rs"]
pub mod solution;

pub use spec::{clamp, scale_down};
