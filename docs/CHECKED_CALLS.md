# Checked calls: preconditions at the glue boundary

A verified `fn` is proved correct *under its `#[requires]`*. Inside the
specification every call site has to establish the callee's precondition (the
`wf` obligations). Unverified glue (a Rust API over the verified core, a C ABI
shell) calls verified functions with whatever its callers pass, and nothing
proves the precondition there. A
checked call closes that gap at run time: it evaluates the precondition and
calls the function only when it holds; otherwise it fails cleanly, without
running the verified code outside its contract.

## What `djinn!` emits

Beside every `fn f` of a `djinn!` block (plain Rust, never translated: `cargo
djinn verify` starts Charon from the specification's declarations, and none of
them reaches a companion, so the translated program, every Lean/Verus file and
every obligation are unchanged, and `report.toml` fingerprints stay valid).
Under `#[cfg(feature)]` profiles, the precondition is the one of the active
profile, as for the verified `fn`:

```rust
pub fn f_pre(<f's parameters, by shared reference>) -> bool;
pub fn f_checked(<f's parameters>) -> Result<R, djinn::PreconditionFailed>;
```

* `f_pre` is the conjunction of `f`'s `requires`, lowered to executable Rust
  (`djinn_syntax::pre`): mathematical integers as `i128` with checked
  arithmetic; an overflow, a division by zero or an index out of bounds while
  evaluating a clause makes it `false` (fail-closed). It covers literals,
  parameters and their fields, `.len()`, indexing and slicing, `+ - * / %`
  (Euclidean), `pow/min/max/abs`, comparison chains, `&& || !`, `if`-values,
  bit operations on non-negative values, `.iter().all/any/sum`,
  `filter(..).count()`, `filter(..).sum()`, `map(..).sum()`,
  `(a..b)[.filter(..)].map(..).sum()`, `windows(2).all`, `x in s`, enum variants and `None`
  in `==`/`!=`, the file's constants and tables, ambient functions on scalars,
  calls to other non-weak `fn`s (after their own `_pre`), and relations whose
  body is `v == e` or a list of executable constraints (`for`, `if`, `=>`).
  `&mut T` parameters become `&T`, non-scalars by value become `&T`: a check
  never moves or changes its arguments.
* `f_checked(args)` evaluates `f_pre` on its arguments; when it holds it
  returns `Ok(f(args))`, otherwise `Err(PreconditionFailed { function: "f",
  clause, requires })` with the 1-based index and the text of the first
  failing `requires`, and `f` is not called. With no `requires` it is
  `Ok(f(args))`.

Both are `#[inline]`: no code is generated in a crate that does not call them,
and where it does, the fast path is exactly the `_pre` evaluation and the
call. The cost is that of the clauses themselves: integer comparisons cost a
few instructions; a relation with a `for` loop over a slice costs a pass over
it (see the opt-out below when that matters).

`djinn::PreconditionFailed` implements `Display`, `Debug` and
`core::error::Error`.

### Preconditions that are not executable (policy: fail-closed)

When one `requires` of `f` cannot be lowered (it uses `exists`/`for x: T`/`any`/`cases`/
`match`, a recursive relation, `x in range(f)`/`domain(f)`, maps, a binder
over a non-integer domain, a constant beyond `i128`, ..), `djinn!` emits
neither `f_pre` nor `f_checked`, only a hidden constant
`__DJINN_NO_PRE_f: &str` whose text says which clause and why. A caller of
`f_checked` therefore does not build (`cannot find function f_checked`):
the boundary is never silently half-checked. The fixes, in order of
preference:

1. restate the precondition executably (a relation `b == expr` instead of an
   existential, a bound instead of a recursive value);
2. put a total glue-spec `fn` (no `#[requires]`, returning a status) in front
   of `f` and call that from the glue;
3. opt out explicitly (below) where the glue provably establishes it.

A name clash (a spec declaration or a top-level item of a specification file
named `f_pre` / `f_checked`) is handled the same way.

### Turning it off

`checked_calls = false` in `[package.metadata.djinn]` removes the companions
from a crate's expansion. A crate that depends on the macros as
`djinn = { package = "djinn-macros", .. }` (not on the `djinn` crate) gets
`f_pre` only, as `djinn::PreconditionFailed` is not reachable there.

## Hand-written glue

```rust
use djinn::PreconditionFailed;

pub fn clamp_to(x: i32, lo: i32, hi: i32) -> Result<i32, PreconditionFailed> {
    crate::spec::clamp_checked(x, lo, hi)          // Err when lo > hi
}

pub fn scaled_sum(xs: &[u32], d: u32) -> Result<u64, PreconditionFailed> {
    let mut s = 0u64;
    for &x in xs { s += crate::spec::scale_down_checked(x, d)? as u64; }
    Ok(s)
}
```

The companions live in the module of the specification file (`crate::spec`
above), whatever the crate root re-exports. Call the plain `f` where the glue
itself establishes the precondition (a constant argument, a value it just
clamped); say so in a comment.

## Example

`example/checked-call`: a verified `clamp` and `scale_down` (both with
`requires`), Rust-API glue (`src/glue.rs`) calling them, and
`tests/boundary.rs` showing the failing preconditions caught (an error value
naming the clause, no division by zero) while the crate stays verified.
