//! Specification produced by macros (see `src/spec.rs`).
pub mod spec;
pub mod extra;

djinn::solution!();

pub use extra::*;
pub use spec::*;
