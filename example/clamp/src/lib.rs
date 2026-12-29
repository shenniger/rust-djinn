pub mod spec;
pub mod bench;

djinn::solution!();

pub use spec::{clamp, count_negative, min, run};
