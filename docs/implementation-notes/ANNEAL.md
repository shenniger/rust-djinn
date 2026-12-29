# The Anneal backend

`cargo djinn --backend anneal` proves the implementation correct against the
**MIR that rustc makes from it**, in the semantics of
[Anneal](https://github.com/google/anneal), instead of
against the Aeneas model of it. The specification language, the Lean
relations, the specification-level obligations, the build gate, the jail, the
sandbox and the axiom audit are the Lean backend's; what changes is the
statement of `impl_correct`.

Anneal is used as a library: its MIR capture (`anneal-rustc-capture`) and its
Lean semantics. `cargo anneal verify`, its specification language and its
receipts are not used.

## Choosing it

```toml
[package.metadata.djinn]
backend = "anneal"
anneal = "../../tools/anneal"                       # an Anneal checkout, or DJINN_ANNEAL
# anneal_capture = "…/anneal-rustc-capture"         # or DJINN_ANNEAL_CAPTURE, or on PATH
# anneal_sysroot = "…"                              # or DJINN_ANNEAL_SYSROOT, or rustup's nightly-2026-05-31
```

plus the Lean backend's `aeneas_lean`, `charon` and `aeneas`. A crate can hold
an implementation for each backend: this one's is in `djinn/anneal/`
(`solution/`, `proofs/`, `report.toml`), its jails and logs in
`.djinnscratch/anneal/`. Installing: [the install guide](../src/install/anneal.md).

## What `verify` does

1. `cargo build`, Charon and Aeneas, as with the Lean backend. Aeneas still
   gives the Lean types of the specification and the models of its ambient
   functions, so v1 accepts only what Aeneas accepts too.
2. Capture: the specification modules and the solution are copied verbatim into
   a small crate (`.djinnscratch/anneal/mirror/`) in which every `fn` of the
   specification calls its implementation, and `anneal-rustc-capture` writes
   that crate's MIR to `Captured.lean`.
3. `Mir.lean` (what an obligation means), `Views.lean` (the representation of
   the specification's types), `Captured.lean` and `MirProof.lean` (lemmas and
   tactics) are regenerated next to `Spec.lean`.
4. The sandboxed `lake build` and the axiom audit, both phases, as with the
   Lean backend.

Anneal's Lean modules are built once per version of the checkout into
`~/.cache/djinn/anneal/<hash>` (`DJINN_ANNEAL_CACHE`), about 200 MB, and linked
into the project as `.lake/anneal`; the lakefile, which is part of the
evidence, names no path of the machine.

## The obligation

```lean
theorem f.impl_correct : ∀ (x : T), f_pre x →
  Djinn.Mir.Meets Captured.program k [R.arg x] (fun e_ => ∃ r, e_.returns R' r ∧ f_spec x r)
```

`Meets` (`Mir.lean`) quantifies over every valid memory of a caller and all
argument values that represent `x` in it, and says that the call

- has no undefined behavior, does not panic or abort, and terminates;
- leaves the caller's memory alone: an allocation the arguments do not own is
  still there, and each byte of it that they do not `&mut`-borrow is unchanged;
- returns with the postcondition.

`Rep` relates MIR values to the Lean values of the relations. A slice or `Vec` is
read out of memory element by element; a `&mut` is judged by what it points
to afterwards (`e_.leaves`). For each captured function `Views.lean` proves that the
MIR's signature is the one the representations expect, so a mismatch is an
error and not a vacuous statement.

`f.exists` is derived from `impl_correct` where all arguments are scalars passed by
value: there a caller's memory is easy to give. Elsewhere it is an obligation
like any other.

## Side effects

Reads and writes through borrows are covered by the frame condition above. Effects outside memory
have no semantics here, and are refused rather than ignored: the capture
rejects I/O, time, threads, atomics, statics, thread-locals, `Cell`, FFI and
inline assembly, and a captured program with a node outside the semantics
(`process::exit`) fails at the capture.

## What it does not support

- Types: `String`, `&str`, `HashMap`, recursive types, and whatever
  `verify` names when it stops at the capture.
- Code whose meaning depends on how it is compiled: `cfg`, `debug_assert!`,
  `env!`, `file!`, `Location`, … The capture has no features and no debug
  assertions. Also macros defined in the crate root, and djinn dependencies.
- `unsafe`: still forbidden in the solution, though Anneal's semantics cover much of it.
- Automation is thin. `MirProof.lean` has tactics for scalar code, comparisons,
  `usize` addition, slice reads, loops, building structs and enums, and integer writes
  through `&mut`. `Vec` operations, calls, loads through `&T` and other arithmetic have to
  be proved from Anneal's lemmas or the semantics.

## What a PASS rests on

As with the Lean backend: Lean's kernel, `propext`, `Classical.choice`,
`Quot.sound`, the translation of the specification. In place of Aeneas's model of the solution:

- **Anneal's semantics of MIR** (`Trusted/`) and its **capture**. Anneal calls itself alpha-quality.
- **The compiler.** The capture is made by `nightly-2026-05-31` at `opt-level` 0;
  the crate is compiled by whichever rustc you use. That both read the source
  alike is assumed.
- **`Mir.lean` and `Views.lean`.**
- The modules of Aeneas's and Anneal's libraries are built from source, but
  the audit replays only the project's own modules in the kernel.

Not claimed: which buffer a returned `Vec` lives in (nothing says that it is fresh),
behavior when allocation fails, stack use, and time.

## Trying it

`example/clamp` and `example/sort` hold a solution for this backend next to the
Lean backend's: `cargo djinn verify --backend anneal`. `clamp` has branches and a
loop over a slice; `sort` sorts a `&mut Vec<i32>` in place.
