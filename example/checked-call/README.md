# example/checked-call — checked calls at the glue boundary

Two verified funcs with preconditions, and unverified Rust glue that calls
them through the companions `djinn!` emits beside each `fn`
([docs/implementation-notes/CHECKED_CALLS.md](../../docs/implementation-notes/CHECKED_CALLS.md)): `clamp_pre` /
`clamp_checked` and `scale_down_pre` / `scale_down_checked`.

```rust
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
```

`src/glue.rs` is the glue: a Rust API over the verified core that cannot
prove the preconditions for its callers' arguments, so it calls
`clamp_checked` and `scale_down_checked` and hands a
`djinn::PreconditionFailed` back as an error instead of running a verified
function outside its contract. Where it establishes a precondition itself (a
constant divisor), it calls `scale_down` plainly. `tests/boundary.rs` checks
that a failing precondition is caught at the boundary and names its clause.

The solution under `djinn/solution/` is hand-written; `djinn/report.toml` is
the verifier's report (both funcs proved). The companions are never
translated or verified, so the Lean project is that of the two funcs alone.

```sh
cargo djinn verify
cargo test
```
