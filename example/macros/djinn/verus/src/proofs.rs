//! The implementer's file. Written once by `cargo djinn translate`, never
//! overwritten. Fill in every `proof fn` (replace the TODO marker with a proof);
//! add any helper lemmas you need in this file, or in modules under `proofs/`
//! (`mod helper;` here loads `proofs/helper.rs`).
#![allow(unused_imports, unused_variables, unused_parens, non_snake_case, dead_code)]
use vstd::prelude::*;
use crate::relations::*;
use crate::vocab::*;

verus! {

// ---- clamp_u8

pub proof fn clamp_u8_unambiguous(x: u8, lo: u8, hi: u8, o1: u8, o2: u8)
    requires
        clamp_u8_spec(x, lo, hi, o1),
        clamp_u8_spec(x, lo, hi, o2),
    ensures
        clamp_u8_unambiguous_post(x, lo, hi, o1, o2),
{
    // TODO(implementer): prove this (replace this comment; an obligation that already verifies needs nothing more)
}

// ---- in_band

pub proof fn in_band_unambiguous(x: u8, o1: bool, o2: bool)
    requires
        in_band_spec(x, o1),
        in_band_spec(x, o2),
    ensures
        in_band_unambiguous_post(x, o1, o2),
{
    // TODO(implementer): prove this (replace this comment; an obligation that already verifies needs nothing more)
}

pub proof fn in_band_wf(x: u8, b: bool)
    requires
        in_band_spec(x, b),
    ensures
        in_band_wf_post(x, b),
{
    // TODO(implementer): prove this (replace this comment; an obligation that already verifies needs nothing more)
}

// ---- clamp_mid

pub proof fn clamp_mid_unambiguous(x: i32, lo: i32, hi: i32, o1: i32, o2: i32)
    requires
        clamp_mid_spec(x, lo, hi, o1),
        clamp_mid_spec(x, lo, hi, o2),
    ensures
        clamp_mid_unambiguous_post(x, lo, hi, o1, o2),
{
    // TODO(implementer): prove this (replace this comment; an obligation that already verifies needs nothing more)
}

// ---- larger_of

pub proof fn larger_of_unambiguous(a: i32, b: i32, o1: i32, o2: i32)
    requires
        larger_of_spec(a, b, o1),
        larger_of_spec(a, b, o2),
    ensures
        larger_of_unambiguous_post(a, b, o1, o2),
{
    // TODO(implementer): prove this (replace this comment; an obligation that already verifies needs nothing more)
}

// ---- clamp_nested

pub proof fn clamp_nested_unambiguous(x: i32, lo: i32, hi: i32, o1: i32, o2: i32)
    requires
        clamp_nested_spec(x, lo, hi, o1),
        clamp_nested_spec(x, lo, hi, o2),
    ensures
        clamp_nested_unambiguous_post(x, lo, hi, o1, o2),
{
    // TODO(implementer): prove this (replace this comment; an obligation that already verifies needs nothing more)
}

// ---- echo

pub proof fn echo_unambiguous(k: u32, o1: u32, o2: u32)
    requires
        echo_spec(k, o1),
        echo_spec(k, o2),
    ensures
        echo_unambiguous_post(k, o1, o2),
{
    // TODO(implementer): prove this (replace this comment; an obligation that already verifies needs nothing more)
}

// ---- clamp_i64

pub proof fn clamp_i64_unambiguous(x: i64, lo: i64, hi: i64, o1: i64, o2: i64)
    requires
        clamp_i64_spec(x, lo, hi, o1),
        clamp_i64_spec(x, lo, hi, o2),
    ensures
        clamp_i64_unambiguous_post(x, lo, hi, o1, o2),
{
    // TODO(implementer): prove this (replace this comment; an obligation that already verifies needs nothing more)
}

// ---- clamp_u32

pub proof fn clamp_u32_unambiguous(x: u32, lo: u32, hi: u32, o1: u32, o2: u32)
    requires
        clamp_u32_spec(x, lo, hi, o1),
        clamp_u32_spec(x, lo, hi, o2),
    ensures
        clamp_u32_unambiguous_post(x, lo, hi, o1, o2),
{
    // TODO(implementer): prove this (replace this comment; an obligation that already verifies needs nothing more)
}

// ---- clamp_u16

pub proof fn clamp_u16_unambiguous(x: u16, lo: u16, hi: u16, o1: u16, o2: u16)
    requires
        clamp_u16_spec(x, lo, hi, o1),
        clamp_u16_spec(x, lo, hi, o2),
    ensures
        clamp_u16_unambiguous_post(x, lo, hi, o1, o2),
{
    // TODO(implementer): prove this (replace this comment; an obligation that already verifies needs nothing more)
}

// ---- clamp_i16

pub proof fn clamp_i16_unambiguous(x: i16, lo: i16, hi: i16, o1: i16, o2: i16)
    requires
        clamp_i16_spec(x, lo, hi, o1),
        clamp_i16_spec(x, lo, hi, o2),
    ensures
        clamp_i16_unambiguous_post(x, lo, hi, o1, o2),
{
    // TODO(implementer): prove this (replace this comment; an obligation that already verifies needs nothing more)
}

} // verus!
