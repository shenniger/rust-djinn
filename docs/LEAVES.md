# Leaves: the specification's meaning comes from Aeneas

The Lean backend no longer translates constraints into Lean itself. Every
constraint of a `djinn!` block becomes a Rust function (a *leaf*) that the
`djinn!` macro emits next to the block; Charon and Aeneas translate it like
any other Rust; and `Spec.lean` states `leaf … = ok true`. What `cargo djinn`
still writes by hand is the *structure* between the leaves (`∀`, `∃`, `∨`,
`match`, and the reading of relation calls), nine rules in
`rust-djinn/syntax/src/trusted/spec.rs`.

The specification language, the editor support, the smoke test and the
Verus backend are unchanged. This note says what the macro emits, how to
read the generated Lean, what moved out of the trusted base, and the three
places where the meaning of a specification shifted.

## What the macro emits

For a block whose first declaration is `f`:

- a ghost module `djinn_ghost_f` with a mathematical integer type `Z`
  (`of_i32`, `add`, `div`, `lt`, …), the partial operations of the language
  (`at`, `slice`, `first`, `unwrap`, …) and generic equality. The bodies are
  `unreachable!()`: the module is opaque to Charon, and each item's Lean
  meaning is one line in `rust-djinn/syntax/src/trusted/ghost_models.rs`,
  written into `Code/FunsExternal.lean` against the signature Aeneas printed;
- one trait `DjinnRel_f_g` per declaration `g` the block's leaves call, with
  `g`'s signature: the *dictionary* through which a leaf calls `g`;
- one function `djinn_leaf_<decl>_<k>` per constraint (and per loop bound,
  scrutinee, quantifier body or `#[decreases]` measure the structure needs
  as a value), over the variables in scope at that point.

`cargo expand` shows them. For `max`:

```rust
pub fn djinn_leaf_max_0<'a>(list: &'a [i32], r: i32) -> bool {
    djinn_ghost_max::contains(list, &(r))
}
pub fn djinn_leaf_max_1<'a>(list: &'a [i32], r: i32, x: i32) -> bool {
    djinn_ghost_max::Z::of_i32(x).le(djinn_ghost_max::Z::of_i32(r))
}
```

The printer (`trusted/leaf.rs`) makes two amendments to Rust's reading of an
expression, both through the ghost module: integers are mathematical (every
arithmetic operand becomes a `Z`; `/` and `%` are the Euclidean operations
`Spec.lean` always used; a cast between integer types is the identity on the
value), and the partial operations fail exactly where the old lowering put
a `wf` guard (an index out of range, a slice out of bounds, a negative
exponent, `unwrap` of `None`, a value that does not fit the machine type it
flows into). A failed leaf admits no output.

## Reading `Spec.lean`

```lean
def max_spec (list : Aeneas.Std.Slice I32) (r : I32) : Prop :=
  max_pre list ∧
  (Sort.spec.djinn_leaf_max_0 list r) = ok true ∧
  (∀ x ∈ list.val, (Sort.spec.djinn_leaf_max_1 list r x) = ok true)
```

- A plain constraint is `leaf … = ok true`. `for x in s` is `∀ x ∈ s.val`;
  `for i in a..b` is `∀ i : ℤ, a ≤ i → i < b → …` with non-trivial bounds
  bound first; `some` is `∃`; `cases` is `∨`; `match` is Lean's `match`.
- `if c { … } else { … }` and `c => …` bind the condition's value:
  `∃ b, cond = ok b ∧ (b = true → …) ∧ (b = false → …)`. A value a statement
  needs (a bound, a scrutinee, `s.iter().filter(..).count()`) is bound the
  same way, `∃ v, leaf = ok v ∧ …`, and the quantifier methods are
  `Djinn.Vocab.countM`, `allM`, `anyM`, `windows2AllM`, `mapSumM`,
  `filterSumM`, `rangeSumM` over the predicate's own leaf.
- A call `g(args)` inside a leaf goes through a selection function of `g`'s
  relation, quantified existentially per statement:

  ```lean
  ∃ (sel_g : A → Result O), Djinn.Vocab.Selects (fun a v => g_spec a v) sel_g ∧
    (leaf ⟨fun _ a => sel_g (a)⟩ () …) = ok true
  ```

  `Selects R sel` says that whatever `sel` returns `R` admits, and that `sel`
  returns something wherever `R` admits something. A single call `g(a) == x`
  is therefore exactly `g_spec a x`. A recursive call selects from `f_spec`
  below the `#[decreases]` measure (`∃ _ : measure … < measure …, f_spec …`),
  which makes the definition well-founded by construction; a weakly specified
  callee selects from `g_body` with the caller's lifted choices, so `any`
  keeps its meaning.
- Parameters are the Aeneas types of the Rust signature (`I32`, `Slice I32`,
  `alloc.vec.Vec U8`, user types, `String`); there are no `.val` views any
  more, and `impl_correct` passes the implementation's values as they are.
- `f.wf` states, for every leaf with a partial operation or a call, that it
  evaluates to `ok` under its context (binders, guards, the statements before
  it). It is a diagnostic: the relation already admits nothing where a leaf
  fails.

In a proof, `simp [f_spec, djinn_leaves]` turns a relation into the plain
proposition: `djinn_leaves` is a simp set (registered in `Vocab.lean`) that
`Spec.lean` fills with the leaves and `Code/FunsExternal.lean` with the ghost
models. The partial operations are `dite`s on their side conditions, so the
bounds (`0 ≤ i`, `i.toNat < s.val.length`) go into the `simp` call too. The
convention is one bridge lemma `f_spec_iff` per relation
(`example/clamp/djinn/proofs/ClampDemo/Proofs.lean`,
`example/checked-call/…`). `Vocab.lean` also proves, once: `countM_ok'`,
`allM_ok'`, `anyM_ok'` (the quantifier helpers over a total predicate),
`bind_ok_iff` (a leaf's `do` block split at a bind), and for the selection
functions `exists_selects`, `exists_sel_const`, `exists_sel_iff` (a single
call `g(a) == v` is `g_spec a v`) and `exists_sel_call_iff`. None of these is
trusted: they are theorems.

## Reusing old proofs: `Conjecture.lean`

The former lowering is kept as an *untrusted oracle*
(`rust-djinn/syntax/src/conjecture/`). `cargo djinn translate` writes
`Conjecture.lean` next to `Spec.lean`: every relation in its former
first-order form (`f_spec_old`, over `List` views) and, per declaration, the
conjecture `f_spec_iff : f_spec … ↔ f_spec_old (views …)` with `sorry`.
Nothing the audit reads imports it. The implementer proves the conjectures
(or restates one that is false for a specification that uses the three
readings below) and then works in the old form, where the proofs written for
the former `Spec.lean` apply almost verbatim. On the examples this cut an
agent's re-implementation from 64 minutes and about $40 (lz77, without it)
to 24 minutes and $14 (sudoku); gzip's 36 relations took two hours and $58.
All eight examples verify on the new pipeline.

## What changed in the trusted base

Before, a `PASS` rested on the parser, on `lower.rs` (2,700 lines deciding
the meaning of every operator, method, cast and index) and `emit.rs`, on the
`Vocab` lemmas about the views, and on the model library. Now:

| trusted | lines | what for |
|---|---|---|
| `trusted/ast.rs`, `parse.rs`, `cfg.rs` | unchanged | the grammar and feature selection; rustc re-parses every leaf, so a mis-parse that still parses is far less likely to be silent |
| `trusted/leaf.rs` | ~900 | the printer: which ghost operation each DSL construct becomes, and the ghost module |
| `trusted/spec.rs` | ~800 | the nine structural rules, atoms, selection functions, `wf` contexts |
| `trusted/ghost_models.rs` | 60 one-liners | the Lean meaning of each ghost item |
| `trusted/emit.rs` | smaller | `Spec.lean`, obligations, the `Vocab` (now `Selects`, `measure` and seven monadic helpers), the audit template |
| `cargo-djinn/src/models.rs` | unchanged | standard-library models the implementation needs |
| Charon, Aeneas, Lean | unchanged | now also give the specification its meaning |

Gone: `lower.rs` and the expression-level `Vocab` lemmas. The `check`,
`project`, `smoke`, `guide`, `status` and agent modules cannot change what a
verified function means; `rust-djinn/syntax/src/trusted/mod.rs` keeps the
inventory.

## What changed in meaning

Equivalence proofs for the four kinds of declaration in the examples
(clamp, a quantifier method, an ambiguous relation under `==`, a recursive
relation through the dictionary) are in `tools/leaf-experiment` when it is
present; the differences below are the only ones, and no example
specification is affected by them.

1. **A relation call denotes an admitted output.** Before, a boolean rel in
   boolean position read as the proposition "`true` is admitted", with
   negation outside. Now `!r(x)` is "`false` is admitted". Identical for a
   rel that is unambiguous at `x` and has an output there.
2. **A call of a relation that admits nothing at its arguments makes the
   statement false** instead of behaving like `false` (so the `else` branch
   of `if g(x) == 0` is no longer taken when `g` is empty at `x`). Strictly
   fail-closed.
3. **Equal calls in one statement see the same value.** Per statement, one
   selection function serves every call; before, each call site had its own
   witness, so `g(x) != g(x)` was satisfiable for an ambiguous `g`.
4. **A wrong `#[decreases]` is a false relation, not a rejected file.** The
   non-decreasing call is never selected. A right measure gives the same
   fixed point as before.

Two changes of definition without a change of verdict: ill-formedness is
falsity inside the relation (before: a default element plus a separate `wf`
obligation, which is kept as a diagnostic), and sequence binders range over
`Slice`/`Vec` values, whose length fits in `usize`.

## Follow-up: macros and dependencies

Two features of the specification language are not served by the leaves
yet, and `cargo djinn translate` refuses a crate that uses them under the Lean
backend (the Verus backend is unaffected):

- **Specification produced by macros** (docs/MACROS.md). The `djinn!` macro
  emits a constraint's leaf at expansion time, when a macro call inside the
  constraint is still a placeholder; only `cargo djinn`, reading the crate's
  expansion through `djinn-expand`, sees the constraint.
- **Djinn dependencies** (docs/MODULES.md). A dependency's declarations are
  lowered into the crate's `Spec.lean`, so their leaves must be translated in
  this crate's Charon run; they are emitted in the dependency's crate.

The design that serves both: `cargo djinn translate` writes the leaves itself,
one file per block under `djinn/leaves/`, and the `djinn!` macro expands to an
`include!` of that file (when it exists) in the block's module, so the leaves
see the module's private items as they do now. A dependency's leaves are
written into the dependent crate from the dependency's parsed specification,
with its types qualified. The gate already covers staleness: the leaves are
regenerated by the same `translate` that regenerates `Spec.lean`, and
`leaves_available` compares the recorded leaf text with the current one before
`Spec.lean` is allowed to refer to `Code/Funs.lean`.
