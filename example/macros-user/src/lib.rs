//! A Djinn crate over `macrodemo` (see `src/spec.rs`).
pub mod spec;

djinn::solution!();

pub use spec::*;
