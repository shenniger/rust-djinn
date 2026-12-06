//! LLM-owned: the implementation of the `func`s of the specification.

pub fn clamp_u8(x: u8, lo: u8, hi: u8) -> u8 {
    if x < lo { lo } else if x > hi { hi } else { x }
}

pub fn clamp_i64(x: i64, lo: i64, hi: i64) -> i64 {
    if x < lo { lo } else if x > hi { hi } else { x }
}

pub fn clamp_u32(x: u32, lo: u32, hi: u32) -> u32 {
    if x < lo { lo } else if x > hi { hi } else { x }
}

pub fn clamp_i16(x: i16, lo: i16, hi: i16) -> i16 {
    if x < lo { lo } else if x > hi { hi } else { x }
}

pub fn clamp_u16(x: u16, lo: u16, hi: u16) -> u16 {
    if x < lo { lo } else if x > hi { hi } else { x }
}

pub fn in_band(x: u8) -> bool {
    x >= 10 && x <= 20
}

pub fn clamp_mid(x: i32, lo: i32, hi: i32) -> i32 {
    if x < lo { lo } else if x > hi { hi } else { x }
}

pub fn larger_of(a: i32, b: i32) -> i32 {
    if a >= b { a } else { b }
}

pub fn clamp_nested(x: i32, lo: i32, hi: i32) -> i32 {
    if x < lo { lo } else if x > hi { hi } else { x }
}

pub fn echo(k: u32) -> u32 {
    k
}
