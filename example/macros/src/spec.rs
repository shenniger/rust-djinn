//! Specification produced by macros.
//!
//! rust-djinn's macro system is Rust's: a `macro_rules!` (or a proc macro)
//! that expands to a `djinn!` block produces declarations like any typed
//! into the file, and one that expands to `djinn::stmts!` or `djinn::expr!`
//! may be called inside a declaration. `cargo djinn` reads the result from
//! the crate's expansion (`djinn-expand`), so each generated declaration is
//! implemented, verified and listed by `status` on its own, and a
//! handwritten one may call it. See docs/implementation-notes/MACROS.md.

use djinn::djinn;

/// One `clamp` per integer type. Exported: a crate that depends on this one
/// generates its own (see `example/macros-user`); hence the full path of
/// `djinn!`, which the caller may not have imported.
#[macro_export]
macro_rules! clamp_for {
    ($name:ident, $t:ty) => {
        ::djinn::djinn! {
            #[requires(lo <= hi)]
            pub fn $name(x: $t, lo: $t, hi: $t) -> r: $t {
                lo <= r <= hi;
                x < lo => r == lo;
                x > hi => r == hi;
                lo <= x <= hi => r == x;
            }
        }
    };
}

clamp_for!(clamp_u8, u8);
clamp_for!(clamp_i64, i64);

// A macro call is an item like any other: `#[cfg]` selects it, and with it
// the declarations it produces (`wide` is a default feature here; `cargo
// djinn expand --no-default-features` shows the crate without them).
#[cfg(feature = "wide")]
clamp_for!(clamp_u32, u32);

/// A macro in statement position expands to `djinn::stmts! { … }`:
/// constraint statements, put in the place of the call. `tt` matchers,
/// since constraint syntax is not Rust expression syntax. Exported too.
#[macro_export]
macro_rules! within {
    ($x:tt, $lo:tt, $hi:tt) => {
        ::djinn::stmts! { $lo <= $x; $x <= $hi; }
    };
}

/// A macro in expression position expands to `djinn::expr! { … }`: an
/// expression of the constraint language, put in the place of the call (in
/// parentheses).
macro_rules! larger {
    ($a:tt, $b:tt) => {
        djinn::expr! { if $a >= $b { $a } else { $b } }
    };
}

/// One statement macro may call another (a call is several tokens: one
/// `tt` once parenthesised).
macro_rules! within_larger {
    ($x:tt, $lo:tt, $hi:tt) => {
        djinn::stmts! { within!($x, $lo, (larger!($lo, $hi))); }
    };
}

/// A macro that introduces a binder of its own. The `k` it writes is not the
/// caller's `k` (macro hygiene, as in Rust): `cargo djinn` renames it apart.
macro_rules! equal_via_witness {
    ($r:tt, $x:tt) => {
        djinn::stmts! { exists k: u32 { k == $x; $r == k; } }
    };
}

djinn! {
    // a macro call among the declarations of a block is expanded in place
    clamp_for!(clamp_u16, u16);

    // a handwritten function over a generated one
    pub fn in_band(x: u8) -> b: bool {
        b == (clamp_u8(x, 10, 20) == x);
    }

    // a statement macro; after `=>` all of its statements are implied; under
    // `#[cfg]` all of them are selected (here: dropped while `wide` is on)
    #[requires(lo <= hi)]
    pub fn clamp_mid(x: i32, lo: i32, hi: i32) -> r: i32 {
        within!(r, lo, hi);
        lo > 0 => within!(r, 1, hi);
        #[cfg(not(feature = "wide"))]
        within!(r, lo, hi);
        x < lo => r == lo;
        x > hi => r == hi;
        lo <= x <= hi => r == x;
    }

    // an expression macro
    pub fn larger_of(a: i32, b: i32) -> r: i32 {
        r == larger!(a, b);
    }

    // nested macros, and an expression macro in a `requires`: `djinn!`
    // cannot evaluate that one, so `clamp_nested` gets no `_pre`/`_checked`
    // companions (fail-closed; the hidden `__DJINN_NO_PRE_clamp_nested` says
    // why)
    #[requires(larger!(lo, hi) == hi)]
    pub fn clamp_nested(x: i32, lo: i32, hi: i32) -> r: i32 {
        within_larger!(r, lo, hi);
        x < lo => r == lo;
        x > hi => r == hi;
        lo <= x <= hi => r == x;
    }

    // hygiene: the macro's `exists k` and the parameter `k` are two names
    pub fn echo(k: u32) -> r: u32 {
        equal_via_witness!(r, k);
    }
}
