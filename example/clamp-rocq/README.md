# example/clamp-rocq: `example/clamp`, verified with Rocq

This crate has the same specification as [`../clamp`](../clamp) (`src/spec.rs`
is identical), verified with `cargo djinn --backend rocq` instead of Lean.
The differences:

| | `clamp` (Lean) | `clamp-rocq` |
|---|---|---|
| `Cargo.toml` | Charon/Aeneas paths | the same, plus `backend = "rocq"` (and optionally `rocq = …`) |
| solution | `djinn/solution/mod.rs` | `djinn/rocq/solution/mod.rs`: the same plain Rust |
| proof project | `djinn/proofs/`, Lean | `djinn/rocq/proofs/`, Rocq: `Spec.v`, `Statements.v`, `Obligations.v`, `Audit.v` and the Aeneas model `Code_*.v` (generated, rewritten on every verify), `Proofs.v` and `Proofs/Count.v` (hand-written) |
| report | `djinn/report.toml` | `djinn/rocq/report.toml`, with `backend = "rocq"` |

```sh
export DJINN_ROCQ=/path/to/bin/rocq   # unless `rocq` is on PATH
cargo djinn verify        # == charon, == aeneas, == rocq compile …, == axiom audit, == rocqchk, PASS
cargo build               # the gate accepts the verified crate
printf -- "-3\n7\n2\n" | cargo run -- 1 5   # the driver, as in example/clamp
```

The proofs cover 12 obligations: `unambiguous`, `impl_correct` and the
derived `exists` for each of `clamp`, `count_negative`, `min` and `max`.
- `clamp`, `min` and `max` are straight-line code. Their proofs unfold the
  model, split on its comparisons and finish with `lia`.
- `count_negative` has a loop. Aeneas turns it into a fuel-indexed
  recursive function. `Proofs/Count.v` proves the loop's invariant
  (`count_loop`), and `count_negative_impl_correct` gives `S (length v)` as
  the fuel.

[docs/ROCQ.md](../../docs/ROCQ.md) explains what is generated and what makes
the PASS trustworthy.
