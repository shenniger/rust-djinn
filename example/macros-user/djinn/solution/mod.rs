//! LLM-owned: the implementation of the `func`s of the specification.

pub fn band(x: u8) -> u8 {
    if x < 10 { 10 } else if x > 20 { 20 } else { x }
}

pub fn clamp_u64(x: u64, lo: u64, hi: u64) -> u64 {
    if x < lo { lo } else if x > hi { hi } else { x }
}
