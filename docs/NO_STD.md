# `no_std` crates

A Djinn crate can also build without the standard library, on `core` +
`alloc`. The verified files stay as they are: the specification and the
solution are written against the std prelude (`Vec`, `vec!`, `String`,
`format!`, `Box`, …), and the `no_std` build includes the same files with
those names imported from `alloc`.

## Opting in

Declare a cargo feature `std`, on by default, and make the library `no_std`
without it:

```toml
[features]
default = ["std"]
std = []
```

```rust
// src/lib.rs
#![cfg_attr(not(feature = "std"), no_std)]
extern crate alloc;

#[cfg(feature = "std")]
pub mod spec;
#[cfg(not(feature = "std"))]
djinn::no_std_mod!(pub mod spec);

djinn::solution!();
```

`djinn::no_std_mod!(pub mod spec)` stands for `pub mod spec;` in the build
without `std`: it reads `src/spec.rs` (or `src/spec/mod.rs`, or the path
given as `pub mod spec = "src/x.rs"`) and its out-of-line child modules and
emits them as one inline module, with
`use alloc::{vec, vec::Vec, string::{String, ToString}, format, boxed::Box, borrow::ToOwned};`
at the top of every module (minus the names a module already declares or
imports) and `std::` paths spelled `alloc::` or `core::` outside `djinn! { … }`.
`djinn::solution!()` does the same for the solution when the crate opts in
(a `std` feature, on by default; a `std` that is not on by default is an
ordinary feature). Nothing is written to disk, and the files the build gate
fingerprints are the original ones. Code that needs std (a binary, a bench,
I/O glue) goes under `#[cfg(feature = "std")]`.

## What `cargo djinn verify` checks

Verification runs on the default (std) build, as for any crate. For a crate
that opts in, `verify` also runs
`cargo check --lib --no-default-features` (with the profile's other
features, as an rlib) after `cargo build`: a solution that reaches for a
std-only item (`HashMap`, threads, I/O) fails at the `no_std` stage. The
agent's guide says so.

`std` names no feature profile (see the feature profiles in
[FIRST_STEPS.md](FIRST_STEPS.md)): the build without it reads the default profile's
solution and report, because it compiles the same verified files. For the
same reason neither the specification nor the solution may test
`feature = "std"`; `verify` refuses a crate whose files do.
