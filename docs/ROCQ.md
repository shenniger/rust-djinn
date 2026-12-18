# The Rocq backend

`cargo djinn --backend rocq` verifies a Djinn crate with
[Rocq](https://rocq-prover.org) (formerly Coq) instead of Lean. Like the Lean
backend, it goes through [Aeneas](https://github.com/AeneasVerif/aeneas):
Charon and Aeneas (`-backend coq`) translate the implementation into a
functional Rocq model, and Rocq's kernel checks that the model satisfies the
specification. The specification language, the `djinn!` macro and the build
gate are the same. This document covers what the backend generates, what
makes a `PASS` trustworthy, and what it does not support yet.

**Status: experimental.** There is no agent loop: `cargo djinn implement`,
`optimize`, `supervise`, `mcp` and `smoke-test` refuse `--backend rocq`. You
write the solution and the proofs yourself, and `cargo djinn verify` checks
them. The supported subset is smaller than Lean's (see
[What is not supported](#what-is-not-supported)).

Choosing the backend works as for Verus ([VERUS.md](VERUS.md)): `--backend
rocq` (or `coq`) on the command line, then `DJINN_BACKEND`, then `backend =
"rocq"` in `[package.metadata.djinn]`, then the backend whose report exists.
The build gate always judges by the report of the backend it builds for.

## What the crate needs

```toml
[dependencies]
djinn = { path = "/path/to/rust-djinn/rust-djinn" }

[package.metadata.djinn]
backend = "rocq"
charon = "../../tools/aeneas/charon/bin/charon"
aeneas = "../../tools/aeneas/bin/aeneas"
# rocq = "/path/to/bin/rocq"     # or DJINN_ROCQ, or `rocq` on PATH; `rocqchk` is looked up beside it
```

`src/lib.rs` includes the solution with `djinn::solution!();`, which reads
`djinn/rocq/solution/` when the build is for the Rocq backend. Installing
Rocq: [INSTALL.md](INSTALL.md#2c-rocq-for---backend-rocq).

## Layout

```
djinn/rocq/
  solution/mod.rs        the implementation (yours)
  report.toml            what the last verify found (the build gate reads it)
  proofs/                a Rocq project, logical path `-R . <namespace>`
    _RocqProject
    Primitives.v         trusted: machine integers, slices, arrays, Vec (djinn's fork of Aeneas's library)
    Vocab.v              trusted: the specification vocabulary and bridging lemmas
    Code_Types.v         Aeneas: the model of your types
    Code_Funs.v          Aeneas: the model of your functions
    Code_FunsExternal.v  djinn: models of the std functions the code calls (only when needed)
    Spec.v               trusted: `<f>_pre` and `<f>_spec`, the specification in Rocq
    Statements.v         trusted: every obligation, as `Definition X : Prop`
    Obligations.v        trusted: pins each proof to its statement
    Audit.v              trusted: `Print Assumptions` for every obligation
    Proofs.v             yours: `Theorem X : <NS>.Statements.X.` for each obligation
    Proofs/              yours: helper files (any names except djinn's own)
```

`cargo djinn verify` regenerates every trusted file and the Aeneas model on
every run. On the first run it writes a skeleton `Proofs.v` with an
`Admitted` stub for each obligation. On later runs it appends stubs for new
obligations and reports references to obligations that no longer exist.
`.djinnscratch/rocq/GUIDE.md` explains the files and the
proof helpers to whoever writes the proofs.

## The obligations

For each specified `fn f` (and `rel`, where they apply):

| obligation | statement |
|---|---|
| `f_unambiguous` | two outputs satisfying `f_spec` on the same inputs are equal |
| `f_wf` | every partial operation of the specification (index, division, a callee's precondition, …) is in its domain |
| `f_ens_<i>` | the `i`-th `#[ensures]` clause follows from `f_spec` |
| `f_impl_correct` | `forall params, f_pre … -> exists (djinn_fuel : nat) r, spec_f djinn_fuel params = Ok r /\ f_spec … r` |
| `f_exists` | an output exists on the precondition: for a `fn`, djinn proves it from `impl_correct`; for a `#[total] rel`, you prove it |
| `l_holds` | for a `lemma l`: its body holds, from the relations alone (`l_spec`) |

The specification is stated over mathematical views: sequences are `list`s
(`slice_to_list`, `alloc_vec_Vec_to_list`), and integers are compared through
`to_Z`. `impl_correct` relates the Aeneas model, over Aeneas types, to those
views. Functions with loops or recursion take **fuel** (Aeneas's
`-use-fuel -loops-to-rec`). `impl_correct` asks for *some* fuel that makes the
model return `Ok`, so a diverging implementation cannot satisfy it.
`example/clamp-rocq` proves a loop this way: `Proofs/Count.v` holds the loop
invariant, and the proof gives `S (length l)` as the fuel.

## Why a PASS is trustworthy

A `PASS` means the following checks all succeeded:

1. **The statement is the generated one.** `Obligations.v` contains
   `Definition X : NS.Statements.X := NS.Proofs.X.` for every obligation.
   The kernel checks that each proof has exactly the generated type, so
   weakening a statement inside `Proofs.v` fails to compile. `Statements.v`
   is elaborated before `Proofs.v` is ever read.
2. **The model is Aeneas's.** `Code_Types.v` and `Code_Funs.v` are copied
   from a fresh Aeneas run. A line declaring an `Axiom`, `Parameter` or
   `Admitted` in them fails the verify. Aeneas's template of external
   functions becomes `Code_FunsExternal.v` only if djinn has a model for
   every function in it. Otherwise the verify fails and names the missing
   model.
3. **No escape hatches in your files.** Comments are stripped, then the
   following are refused:
   - `Axiom`, `Parameter`, `Conjecture`
   - `Declare ML Module`, `Load`, the load-path commands
   - every checker flag (`Unset Guard Checking`, `bypass_check`, `Typing Flags`, …)
   - `Extract`, `Register`, `Primitive`, `Drop`, `Reset`
   - a file whose name shadows a trusted module

   Charon's output is also checked for literals that Aeneas's Rocq printer
   would mangle: string and char literals, and names containing `(*` or `*)`.
4. **Nothing admitted, nothing assumed.** `Audit.v` runs `Print Assumptions`
   on every obligation in `Obligations.v`. An `Admitted` proof shows up there
   as an assumption, and the obligation is reported as `admitted`. Any other
   assumption must be one of these axioms:
   - `classic`, for classical logic
   - `constructive_indefinite_description`, the choice behind
     `djinn_decide`, which turns a `Prop` into a `bool` in value-level `if`s
   - `functional_extensionality_dep`
   - `proof_irrelevance`, which `scalar_ext` needs because scalars are
     subset types
5. **The kernel, again, from the `.vo` files.** `rocqchk -o -silent -R .
   NS NS.Obligations` re-checks the compiled library independently of the
   elaborator. It must report no axioms outside the allowed list and nothing
   under type-in-type, unsafe definitions or disabled positivity.

What you still trust:
- Rocq's kernel and `rocqchk`.
- Charon and Aeneas, which must translate the Rust faithfully. This is the
  same trust as in the Lean backend.
- `Primitives.v`, which says what Rust's integer, slice and `Vec` operations
  do.
- `Vocab.v` and the lowering of the specification into `Spec.v`.

### djinn's `Primitives.v`

Aeneas's own Rocq library (`backends/coq/Primitives.v`) is less complete
than its Lean library, and has bugs that make it unsound as a trusted model.
djinn ships a fork (`cargo-djinn/src/rocq/Primitives.v`) in which every
upstream `Axiom` is a definition. It fixes the following:

| upstream | fork |
|---|---|
| `mk_array : forall T n l, array T n` is an axiom, which proves `False` at an empty `T` | checks the literal's length by computation |
| `scalar_div` uses `Z.div`, which floors | `Z.quot`, which truncates as Rust does |
| `scalar_rem x 0` returns `Ok x` | fails, as Rust panics |
| `U128_MAX` is `u64::MAX`, and `U8_MIN` and others have the wrong type | correct values and types |
| `as` between integers fails out of range | wraps, as Rust does |
| slice, array and `Vec` indexing and `usize_max` are axioms marked TODO | definitions over lists; `usize` is 64 bits (Lean's `platform_64`) |
| bit operations and shifts are missing | defined; a shift by the bit width or more fails |
| `Vec::deref` is missing | a `Vec` and a slice are the same bounded list |

These are worth reporting upstream.

## What is not supported

The lowering refuses these with an error that names the construct and
suggests the Lean backend:

- `String`, `&str` and `char`: the Rocq library has no string type
- `HashMap`, and arrays whose length is not a literal
- recursive declarations (`#[decreases]`): recursion is fine in the
  implementation, but not in the specification
- Djinn dependencies (declarations from another crate)

Calls into `std` need a model in `Primitives.v`. Today that covers integer
arithmetic, comparisons, casts and bit operations; slices and arrays
(indexing, `len`); and `Vec` (`new`, `len`, `push`, `index`, `insert`,
`deref`). A call outside this set fails at `Code_Funs.v` with Rocq's "The
reference … was not found".

Macros that produce specification ([MACROS.md](MACROS.md)) go through the
same front end and should work, but they are untested with this backend.

Within that subset, `example/sort` and `example/sudoku` translate and compile
end to end under `--backend rocq`, leaving only the `Admitted` stubs:
`sudoku` has 32 obligations, including `wf`, `ens_i` and choices. Only
`example/clamp-rocq` has its proofs written.

## Writing the proofs

`GUIDE.md` lists the helpers. The ones you will use most:
- `scalar_ext`: two scalars with the same `to_Z` are equal.
- `to_Z_bounds`: a scalar's value is within its type's range.
- `zify_cmp`: rewrites Aeneas's boolean comparisons (`x s< y`) in the
  hypotheses into `Z` comparisons, so that `lia` can use them.
- `djinn_decide_spec`: says what `djinn_decide` returns.
- `scalar_add_ok`, `scalar_sub_ok`, `scalar_mul_ok`: say when the operation
  succeeds and what it returns.

Unfold the model with `unfold spec_f, solution_f` and split on its tests with
`destruct (x s< y) eqn:E`. Open `Primitives_scope` for Aeneas's notations.
`example/clamp-rocq/djinn/rocq/proofs/Proofs.v` is a worked example: four
functions with 12 obligations, one of them a loop. It verifies in about
40 seconds.

## Implementation

- `syntax/src/lower_rocq.rs`: lowers a specification into Rocq terms.
- `syntax/src/emit_rocq.rs`: writes `Spec.v`, `Statements.v`,
  `Obligations.v`, `Audit.v` and the skeleton, and parses the audit.
- `cargo-djinn/src/verify_rocq.rs`: runs Charon and Aeneas, copies the model
  in, audits the sources, compiles in dependency order, and runs the audit
  and `rocqchk`.
- `cargo-djinn/src/guide_rocq.rs`: writes `GUIDE.md`.
- `cargo-djinn/src/rocq/`: `Primitives.v` and `Vocab.v`.
