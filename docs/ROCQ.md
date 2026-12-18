# The Rocq backend

`cargo djinn --backend rocq` verifies a Djinn crate with
[Rocq](https://rocq-prover.org) (formerly Coq) instead of Lean. Like the Lean
backend, it goes through [Aeneas](https://github.com/AeneasVerif/aeneas):
Charon and Aeneas (`-backend coq`) translate the implementation into a
functional Rocq model, and Rocq's kernel checks that the model satisfies the
specification. The specification language, the `djinn!` macro and the build
gate are the same. This document covers what the backend generates, what
makes a `PASS` trustworthy, and what it does not support yet.

**Status: experimental.** `cargo djinn implement`, `supervise` and `mcp`
run an agent in a jail, as for Lean ([Agent runs](#agent-runs)); `optimize`
and `smoke-test` refuse `--backend rocq`. You can equally write the solution
and the proofs yourself, and `cargo djinn verify` checks them. The supported subset is smaller than Lean's (see
[What is not supported](#what-is-not-supported)). In exchange, a
specification can refer to definitions in an existing Rocq library, such as
CompCert's semantics of C
([Referring to a Rocq library](#referring-to-a-rocq-library)).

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
    Mirror.v             trusted: conversions from mirrored Rust types to the library's (only with a mirror)
    Defs/                yours, but trusted: Rocq definitions the `#[rocq(..)]` rels name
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
   - with `rocq_libs`, the axioms the crate lists in `rocq_axioms`: those of
     the library (see below)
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
- With a library: the library, the files in `Defs/` (they are part of the
  specification), the mirror's `Mirror.v` and its leaf conversions, and
  the axioms in `rocq_axioms`.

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

## Referring to a Rocq library

A specification can state its meaning with definitions from an existing
Rocq library instead of restating them. For example, a C compiler can be
specified with CompCert's semantics of C and of x86: its source language is
Clight, and what correct means is one relation, which CompCert defines:

```rust
djinn! {
    #[rocq("Correct.refines")]
    pub rel refines(s: &Statement, c: &[Instruction]) -> b: bool;

    pub rel sound(s: &Statement, r: &Option<Vec<Instruction>>) -> b: bool {
        match r {
            Some(c) => { b == refines(s, c); }
            None => { b == true; }
        }
    }

    #[weakly_specified]
    pub fn compile(s: &Statement) -> r: Option<Vec<Instruction>> {
        any o: Option<Vec<Instruction>> where sound(s, o);
        r == o;
    }
}
```

As in CompCert, the compiler may reject a program, and the theorem covers
what it accepts.

Three pieces make this work.

### `#[rocq("term")]` rels

A rel with `#[rocq("term")]` has no body: write `;` in place of `{ .. }`.
`b` is true exactly when the Rocq proposition `term x1 .. xn` holds for the
arguments. In `Spec.v`, that is `(b = true <-> (term x1 .. xn))`. The rel
must return `bool` and take no other attributes. The term must be a single
term: a qualified name, an application, or a `fun`. It may not contain a
`.` that ends a sentence, a comment, or a string. Only the Rocq backend
accepts such a rel. Lean and Verus refuse it, because the term means nothing
to them.

An argument of a mirrored type (below) reaches the term converted to the
library's value: `djinn_mirror_T x`, mapped over lists and options. Any
other argument is passed as its Aeneas value.

### The library: `rocq_libs` and `Defs/`

```toml
[package.metadata.djinn]
rocq_libs = ["../../tools/compcert"]       # each with a _RocqProject or _CoqProject
rocq_axioms = ["compcert.x86_64.Archi.win64", "…"]
```

Each library in `rocq_libs` must already be compiled with the same Rocq.
djinn reads the `-R`/`-Q` lines of its `_RocqProject` or `_CoqProject` and
passes them to every `rocq compile` and to `rocqchk`. The generated
`_RocqProject` names the libraries by relative paths, so it can be
committed.

Definitions that the specification needs but the library lacks go in
`proofs/Defs/*.v`. For the compiler above, `Defs/Correct.v` would state
CompCert's semantic preservation between the Clight and the x86 program, and
add the conditions CompCert imposes outside its theorem, such as a printable
output. These files are yours, but they are
part of the specification: read them as you would read `src/spec.rs`. The
audit holds them to the same rules as the proofs (no `Axiom`, `Admitted`,
checker flags, and so on). They are compiled before `Spec.v`, and the `#[rocq]`
terms refer to them by module (`Correct.refines`). A `Defs/NOTES.md`, if there
is one, goes into the implementer's `GUIDE.md` verbatim: the place to say
which of the library's theorems help and what to watch for. A library may also
be generated, for instance CompCert's passes with their OCaml oracles turned
into functor parameters.

A library brings its own axioms. CompCert, for example, leaves the target's
`win64` flag and the semantics of external calls abstract. List them, by
full name, in `rocq_axioms`. `Print Assumptions` and `rocqchk` then accept
them in addition to the four standard ones. `rocqchk` reads every library
the proofs load, so the list may also need axioms that the proofs do not
use.

### The mirror: Rust types generated from the library

The implementation needs Rust types for the library's data (C statements,
x86 instructions). djinn generates them from the compiled library, so
nothing is copied by hand:

```toml
[package.metadata.djinn.mirror]
rust = "src/compcert.rs"                        # generated; list it in `spec`
require = ["compcert.cfrontend.Clight", "compcert.x86.Asm"]
types = [
  { rocq = "(compcert.common.AST.program (compcert.cfrontend.Ctypes.fundef compcert.cfrontend.Clight.function) compcert.cfrontend.Ctypes.type)", rust = "CProgram" },
  { rocq = "compcert.x86.Asm.program", rust = "AsmProgram" },
  { rocq = "compcert.cfrontend.Clight.expr", only = ["Econst_int", "Ebinop"] },   # a subset
]
[package.metadata.djinn.mirror.leaves]
"compcert.lib.Integers.Int.int" = { rust = "i32", rocq = "fun x => compcert.lib.Integers.Int.repr (to_Z x)" }
[package.metadata.djinn.mirror.rename]
"compcert.cfrontend.Clight.function" = "CFunction"
```

`cargo djinn mirror`, and every `cargo djinn verify` before it starts, runs
an Ltac2 program (`cargo-djinn/src/rocq/MirrorDump.v`). The program loads
`require` and prints the constructors of each listed type, and of every
inductive type their arguments mention, with fully qualified argument types.
From that output djinn writes two files:

- **The Rust file**, named by `rust`. It has one `enum` per inductive type,
  or one `struct` per type with a single constructor (records and pairs:
  `prod` has fields `fst` and `snd`; unnamed fields are `f0`, `f1`, …; a
  field named like a Rust keyword gets a `_`). It keeps only the constructors listed in
  `only`; an unlisted type that a kept constructor mentions is mirrored
  whole. `Box` is added where a type recurs, and the rest of djinn ignores
  `Box`. Rocq's `list` becomes `Vec` (or a cons list, below) and `option`
becomes `Option`. The file
  is rewritten only when its contents change.
- **`Mirror.v`** has a function `djinn_mirror_T` for each type. Each maps
  the Aeneas model of the Rust type to the Rocq type, constructor for
  constructor, as a `Fixpoint` where the types recur.

A **leaf** is a Rocq type the mirror does not descend into. You give it a
Rust type and a trusted conversion. It may be an inductive type or a defined
one; other defined types are unfolded (CompCert's `ident` is `positive`).
The built-in leaves are:
- `bool`
- `Z` as `i64`
- `N` as `u64`
- `positive` as `u64`, shifted by one

For CompCert, one would add leaves for its machine integers (by value), its
floats (by their bits, `Float.of_bits`) and strings (as `Vec<u8>`).

A type that recurs through a list, such as Clight's `type`, whose
`Tfunction` holds a `list type`, gets a cons list of its own: `TypeList`,
with `Nil` and `Cons`. A `Vec` would not work, because Aeneas models `Vec`
as a subset type, and Rocq rejects an inductive type nested in one (it is
not strictly positive). A dependent type and recursion through a list
inside an `Option` are refused; the error names the type.

A type with parameters is mirrored per instantiation. `types` may name an
applied type (`(AST.program F V)`, a Rocq term), and each instantiation that
a mirrored type reaches gets its own Rust type, named after the type and its
arguments (`GlobdefFundefFunctionType`). `[mirror.rename]` renames one, by
that name or by its Rocq type; `rust` in `types` names a root. Two Rust types
with the same name are an error that names both.

Mirroring a subset is sound only one way. A Rust value always stands for a
library value, but the library values outside the subset have no Rust value
at all. A theorem over the Rust type says nothing about them, so the subset
is part of what the specification means. Mirroring a whole syntax and
letting the implementation reject what it does not handle keeps the
limitation visible in the answer rather than hidden in the type.

### Upstream: Aeneas and single-constructor enums

Aeneas `7d2dc399` translates a `match` on an enum with exactly one variant
into `let Ctor x := s in …`. That is not valid Rocq, so `Code_Funs.v` fails
to compile. Until this is fixed, keep at least two constructors in each
mirrored type that the implementation matches on (for Clight, `Sskip`
beside `Sreturn`, say). Types matched only in the specification
are not affected.

## Specification-only extensions

The Rocq and Lean backends accept more in specifications than the Verus
backend, enough to write an operational semantics. None of it
can appear in a `fn`'s signature: a `fn` must be implementable. The Verus
backend refuses all of it. In Lean, an inductive rel is a least fixpoint
(`inductive_fixpoint`), a ghost type an `inductive` or `structure` of
`Spec.lean`, an open rel an `axiom`, and an assumption an `axiom` with the
same `consistent` obligation. Only `#[rocq(..)]` rels and the mirror (below
them, a Rocq library) are the Rocq backend's alone.

- **Inductive relations.** `#[inductive] pub rel step(..) { … }`: a recursive
  (or mutually recursive) rel, meaning the least relation closed under its
  body, a Rocq `Inductive`. No measure is needed. Several rules are written
  `cases { { a; b; } { c; } }`. Rocq rejects a recursive call under a Rocq
  `match` (not strictly positive), so a `match` whose arms call the group is
  written as a disjunction instead, one equation per arm:
  `(exists x, t = C x /\ body) \/ (~(exists x, t = C x) /\ rest)`.
- **Predicates.** A rel without an output (`pub rel even(n: int) { … }`) is a
  condition: `even(n);`, `!even(n)`, `b == even(n)`.
- **Ghost types.** `#[djinn::ghost]` on a `struct` or `enum` beside the
  blocks: a type only the specification uses, erased from the Rust program.
  Its fields may be `int`, `Stream<T>` and `TotalMap<K, V>`; ghost types may be
  recursive and mutually recursive. `Spec.v` defines them (`Record`, or one
  `Inductive` per group), with sequences as lists and names without a module
  prefix (`Val_t`, `Val_Vint`, `mem_contents`).
- **Infinite sequences.** `Stream<T>`: `s[i]` for an `int` `i >= 0`
  (Rocq `nat -> T`).
- **Total maps.** `TotalMap<K, V>`: `m[k]`, `m.set(k, v)` (`djinn_upd` in
  `Vocab.v`), `TotalMap::constant(v)` (Rocq `K -> V`).
- **Open relations and assumptions.** `#[open] pub rel ext(..);` (no body)
  leaves a relation open: `Spec.v` declares it as a `Parameter`, as CompCert
  leaves the semantics of external calls open. `#[assume] pub rel name() { … }`
  (no parameters, no output) states what is known of open rels: `Spec.v`
  makes it an `Axiom`, over the open rels its body names (it must name them
  itself, not through another rel). Both are trusted, like the rest of the
  specification, and the axiom audit accepts them; in return each assumption
  has an obligation `name.consistent`: some instance of its open rels
  satisfies it.
- **Values.** `vec![a, b]`, `[xs, ys].concat()`, struct values
  `S { f: e, .. }` with functional update `S { f: e, ..base }`;
  `Box::new(e)` and `e.clone()` are `e`.

## What is not supported

The lowering refuses these with an error that names the construct and
suggests the Lean backend:

- `String`, `&str` and `char`: the Rocq library has no string type
- `HashMap`, and arrays whose length is not a literal
- recursive declarations with `#[decreases]` (use `#[inductive]`)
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
`sudoku` has 32 obligations, including `wf`, `ens_i` and choices.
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

## Agent runs

`cargo djinn implement --backend rocq` runs the agent in a jail as for Lean
([FIRST_STEPS.md](FIRST_STEPS.md#having-it-implemented)). What differs:

- The jail holds a copy of the Rocq project with its compiled `.vo` files and
  a `_RocqProject` with absolute library paths. The trusted files (the
  generated ones and `Defs/`) are read-only; each `verify` takes back
  `Proofs.v` and `Proofs/` and refreshes everything else, compiled form
  included.
- `./rocq-check` compiles the agent's files against those `.vo` files, in
  dependency order, in seconds. It never compiles anything outside the
  project, so the libraries stay as they were built. `Scratch*.v` files at
  the project's root are the agent's experiments (`Search`, `Print
  Assumptions`): never taken back, never compiled by `verify`.
- `GUIDE.md` lists the libraries of `rocq_libs` with their directories (the
  agent may use any theorem in them), the axioms of `rocq_axioms`, and
  `Defs/NOTES.md`.
- There is no `verify --quick`: a verify compiles everything and runs
  `rocqchk`, which takes minutes with a large library.

## Implementation

- `syntax/src/lower_rocq.rs`: lowers a specification into Rocq terms.
- `syntax/src/emit_rocq.rs`: writes `Spec.v`, `Statements.v`,
  `Obligations.v`, `Audit.v` and the skeleton, and parses the audit.
- `cargo-djinn/src/verify_rocq.rs`: runs Charon and Aeneas, copies the model
  in, audits the sources, compiles in dependency order, and runs the audit
  and `rocqchk`.
- `cargo-djinn/src/guide_rocq.rs`: writes `GUIDE.md`.
- `cargo-djinn/src/jail.rs`, `agent.rs`, `mcp.rs`: the Rocq branches of the
  agent harness (`generated_rocq`, `./rocq-check`, the prompt).
- `cargo-djinn/src/mirror_rocq.rs`: the mirror. It reads the library's
  types and writes the Rust file and `Mirror.v`.
- `cargo-djinn/src/rocq/`: `Primitives.v`, `Vocab.v` and `MirrorDump.v`, the
  Ltac2 program that reads inductive types.
