//! The verified part: two functions with preconditions. Beside each `fn`,
//! `djinn!` also emits (not translated, not verified) `clamp_pre` /
//! `clamp_checked` and `scale_down_pre` / `scale_down_checked`; see
//! docs/implementation-notes/CHECKED_CALLS.md.

use djinn::djinn;

djinn! {
    #[requires(lo <= hi)]
    pub fn clamp(x: i32, lo: i32, hi: i32) -> r: i32 {
        lo <= r <= hi;
        x < lo => r == lo;
        x > hi => r == hi;
        lo <= x <= hi => r == x;
    }

    #[requires(d > 0)]
    #[requires(d <= 1024)]
    pub fn scale_down(x: u32, d: u32) -> r: u32 {
        r == x / d;
    }
}
