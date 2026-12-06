//! LLM-owned (here: hand-written).

pub fn clamp(x: i32, lo: i32, hi: i32) -> i32 {
    if x < lo { lo } else if x > hi { hi } else { x }
}

pub fn scale_down(x: u32, d: u32) -> u32 {
    x / d
}
