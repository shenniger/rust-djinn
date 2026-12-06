//! Unverified Rust-API glue (the style of a same-API crate or a backend
//! crate): it cannot prove `clamp`'s and `scale_down`'s preconditions for its
//! callers' arguments, so it calls the checked companions and hands a failure
//! back as an error instead of running a verified function outside its
//! contract.

use djinn::PreconditionFailed;

/// `x` clamped into `lo..=hi`, or the failed precondition (`lo <= hi`).
pub fn clamp_to(x: i32, lo: i32, hi: i32) -> Result<i32, PreconditionFailed> {
    crate::spec::clamp_checked(x, lo, hi)
}

/// The average of `xs` scaled down by `d`: two checked calls, `?` on each.
pub fn scaled_sum(xs: &[u32], d: u32) -> Result<u64, PreconditionFailed> {
    let mut s = 0u64;
    for &x in xs {
        s += crate::spec::scale_down_checked(x, d)? as u64;
    }
    Ok(s)
}

/// Where the glue establishes the precondition itself (a constant divisor),
/// the plain call is fine and costs nothing extra.
pub fn eighth(x: u32) -> u32 {
    crate::spec::scale_down(x, 8)
}
