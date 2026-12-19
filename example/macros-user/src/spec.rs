//! Macros across Djinn crates (docs/implementation-notes/MACROS.md, docs/implementation-notes/MODULES.md).
//!
//! `macrodemo` produces most of its specification with macros, and exports
//! two of them. Here:
//! - a macro of the dependency generates a declaration of this crate;
//! - a statement macro of the dependency is called inside a declaration;
//! - declarations of the dependency that a macro generated there are used
//!   by name: `macrodemo::clamp_u8`, and `macrodemo::clamp_i16`, which a
//!   macro call produces in a module of `macrodemo` without any `djinn!`
//!   block.
//!
//! `cargo djinn` reads `macrodemo`'s specification from its expansion, so
//! its generated declarations are there to name.

use djinn::djinn;
use macrodemo::{clamp_for, within};

clamp_for!(clamp_u64, u64);

djinn! {
    use macrodemo::{clamp_u8, clamp_i16};

    pub fn band(x: u8) -> r: u8 {
        within!(r, 10, 20);
        r == clamp_u8(x, 10, 20);
    }

    pub rel narrow(x: i16) -> r: i16 {
        r == clamp_i16(x, 0, 5);
    }
}
