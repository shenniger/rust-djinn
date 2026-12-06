//! LLM-owned: the implementation of the `func`s of the specification, inside `verus! { … }`.
use vstd::prelude::*;

verus! {

pub fn clamp_u8(x: u8, lo: u8, hi: u8) -> (r: u8)
    requires
        lo <= hi,
    ensures
        lo <= r <= hi,
        x < lo ==> r == lo,
        x > hi ==> r == hi,
        lo <= x <= hi ==> r == x,
{
    if x < lo { lo } else if x > hi { hi } else { x }
}

pub fn clamp_i64(x: i64, lo: i64, hi: i64) -> (r: i64)
    requires
        lo <= hi,
    ensures
        lo <= r <= hi,
        x < lo ==> r == lo,
        x > hi ==> r == hi,
        lo <= x <= hi ==> r == x,
{
    if x < lo { lo } else if x > hi { hi } else { x }
}

pub fn clamp_u32(x: u32, lo: u32, hi: u32) -> (r: u32)
    requires
        lo <= hi,
    ensures
        lo <= r <= hi,
        x < lo ==> r == lo,
        x > hi ==> r == hi,
        lo <= x <= hi ==> r == x,
{
    if x < lo { lo } else if x > hi { hi } else { x }
}

pub fn clamp_i16(x: i16, lo: i16, hi: i16) -> (r: i16)
    requires
        lo <= hi,
    ensures
        lo <= r <= hi,
        x < lo ==> r == lo,
        x > hi ==> r == hi,
        lo <= x <= hi ==> r == x,
{
    if x < lo { lo } else if x > hi { hi } else { x }
}

pub fn clamp_u16(x: u16, lo: u16, hi: u16) -> (r: u16)
    requires
        lo <= hi,
    ensures
        lo <= r <= hi,
        x < lo ==> r == lo,
        x > hi ==> r == hi,
        lo <= x <= hi ==> r == x,
{
    if x < lo { lo } else if x > hi { hi } else { x }
}

pub fn clamp_mid(x: i32, lo: i32, hi: i32) -> (r: i32)
    requires
        lo <= hi,
    ensures
        lo <= r <= hi,
        x < lo ==> r == lo,
        x > hi ==> r == hi,
        lo <= x <= hi ==> r == x,
{
    if x < lo { lo } else if x > hi { hi } else { x }
}

pub fn clamp_nested(x: i32, lo: i32, hi: i32) -> (r: i32)
    requires
        (if lo >= hi { lo } else { hi }) == hi,
    ensures
        lo <= r <= hi,
        x < lo ==> r == lo,
        x > hi ==> r == hi,
        lo <= x <= hi ==> r == x,
{
    if x < lo { lo } else if x > hi { hi } else { x }
}

pub fn in_band(x: u8) -> (b: bool)
    ensures
        b == (10 <= x && x <= 20),
{
    x >= 10 && x <= 20
}

pub fn larger_of(a: i32, b: i32) -> (r: i32)
    ensures
        r == (if a >= b { a } else { b }),
{
    if a >= b { a } else { b }
}

pub fn echo(k: u32) -> (r: u32)
    ensures
        r == k,
        // the witness of the specification's `some k_1` (its trigger)
        crate::vocab::trig(k),
{
    proof { assert(crate::vocab::trig(k)); }
    k
}

} // verus!
