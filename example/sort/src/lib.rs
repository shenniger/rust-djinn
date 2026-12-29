//! Human-owned glue. Trusted, but there is nothing to trust: it only wires
//! the two modules together and forbids `unsafe` in the LLM's module.

pub mod spec;
pub mod bench;

djinn::solution!();

pub use spec::{max, run, sort};
