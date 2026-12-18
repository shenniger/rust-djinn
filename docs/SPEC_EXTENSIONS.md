# Specification-only extensions

The Lean backend accepts a few constructs that let a specification state an
operational semantics: inference rules, states that are not Rust values,
relations left open, and assumptions about them. None of them can appear in
a `fn`'s signature: a `fn` must be implementable. The Rocq backend accepts
them too ([ROCQ.md](ROCQ.md) says what `Spec.v` makes of them). The Verus
backend refuses all of them with an error that names the construct.

A specification that uses none of these constructs is translated exactly as
before. Its generated files (`Vocab.lean`, `Spec.lean`, `Statements.lean`,
`Obligations.lean`, `Audit.lean`) are byte for byte the same.

## Inductive relations

```rust
djinn! {
    #[inductive]
    pub rel even(n: int) { n == 0 || (n >= 2 && odd(n - 1)); }
    #[inductive]
    pub rel odd(n: int) { n >= 1 && even(n - 1); }
}
```

An `#[inductive]` rel is the least relation closed under its body, as a set
of inference rules is. It may call itself or others of its group (mutual
recursion) and needs no `#[decreases]` measure. Write several rules as
`cases { { premise; premise; } { premise; } }`; a `{ … }` block is a
conjunction of its statements. Each group of mutually recursive rels must be
`#[inductive]` as a whole. An inductive rel cannot be `#[total]`,
`#[decreases]` or weakly specified.

`Spec.lean` defines the group as one `mutual` block of least fixpoints:

```lean
mutual
def even_spec (n : ℤ) : Prop :=
  even_pre n ∧
  (n = 0 ∨ (n ≥ 2 ∧ (odd_spec (n - 1))))
inductive_fixpoint
def odd_spec (n : ℤ) : Prop :=
  odd_pre n ∧
  (n ≥ 1 ∧ (even_spec (n - 1)))
inductive_fixpoint
end
```

Lean proves each body monotone when it elaborates the definition. A
recursive call under a negation is therefore refused by Lean. No axiom and no
new obligation is involved: the rel holds exactly where its rules derive it.

## Predicates

A rel without an output (`pub rel even(n: int) { … }`) is a condition. Use it
as a statement (`even(n);`), negated (`!even(n)`), in a condition
(`even(n) => …`), or as a `bool` (`b == even(n)`). It is `even_spec n` in
Lean. Using it as a value (`even(n) + 1`) is an error.

## Ghost types

```rust
#[djinn::ghost]
pub struct Mem { pub contents: TotalMap<int, TotalMap<int, Val>>, pub next: int }

#[djinn::ghost]
pub enum Cont { Kstop, Kcall(Frame, Box<Cont>) }
```

`#[djinn::ghost]` on a `struct` or `enum` beside the blocks marks a type that
only the specification uses. The attribute erases it from the Rust program,
so Charon and Aeneas never see it. Its fields may also be `int`, `Stream<T>`
and `TotalMap<K, V>`. Ghost types may be recursive and mutually recursive,
with `Box<T>` read as `T`.

`Spec.lean` defines them at the head of its namespace (`<NS>.Spec.Mem`), with
fields in their views (sequences as `List`, `int` as `ℤ`). A lone struct
becomes a `structure`. A group of mutually recursive types becomes one
`mutual` block of `inductive`s, with a projection per struct field. Each type
gets an `Inhabited` instance built from a variant (or the struct) that holds
nothing of its own group. Values of ghost types are written as constructor
expressions (`Cont::Kstop`) and struct literals (below). They are matched
with `match` like any enum.

## Infinite sequences and total maps

- `Stream<T>` is an infinite sequence `s[0], s[1], …`. Its indices are
  `int`s. Lean models it as `ℕ → T`, and `s[i]` gets the `wf` obligation
  `0 ≤ i`.
- `TotalMap<K, V>` is a total function. It supports `m[k]`, `m.set(k, v)`
  (`m` with `k` mapped to `v`) and `TotalMap::constant(v)`. Lean models it
  as `K → V`. `m.set(k, v)` is `djinn_upd m k v`. `Vocab.lean` defines
  `djinn_upd` only when `Spec.lean` uses it. A `TotalMap<K, V>` is inhabited
  when `V` is.

Both types may appear in `rel` signatures, ghost types, and `exists`/`for`
binders, never in a `fn`.

## Open relations and assumptions

```rust
djinn! {
    /// The semantics of an external call: left open, as CompCert leaves it.
    #[open]
    pub rel external_call(name: &[u8], args: &[i64], res: i64);

    /// What every external call is assumed to satisfy.
    #[assume]
    pub rel external_calls_deterministic() {
        for name: Vec<u8>, args: Vec<i64>, r1: i64, r2: i64 {
            external_call(&name, &args, r1) && external_call(&name, &args, r2) => r1 == r2;
        }
    }
}
```

- `#[open]` declares a rel with no body (`;` in place of `{ … }`) that the
  specification leaves undetermined. `Spec.lean` declares it as
  `axiom external_call_spec : List U8 → List I64 → I64 → Prop`. It is an
  opaque constant of a type that is obviously inhabited, so it adds no
  logical strength. Every obligation must hold for every relation it could
  stand for. An open rel takes no other attribute.
- `#[assume]` states what is known of open rels. It is a rel with no
  parameters and no output. `Spec.lean` states it over the open rels it
  names, as `def a_spec_of (external_call_spec : …) : Prop`, and assumes it:
  `axiom a_holds : a_spec`. Its body must name the open rels it constrains
  itself, not through another rel.

Both are trusted, like the rest of `Spec.lean`. The audit's list of allowed
axioms names exactly these declarations: `<NS>.Spec.<r>_spec` for each open
rel and `<NS>.Spec.<a>_holds` for each assumption.

### Consistency: one obligation per group of assumptions

Assumptions are checked for consistency together, not one at a time. Two
assumptions about the same open rel can each be satisfiable and still
contradict each other: `ext(0, 0)` holds of `fun _ _ => True` and `!ext(0, 0)`
of `fun _ _ => False`, but no `ext` satisfies both, and assuming both proves
`False`. So the assumptions are put in groups. Two assumptions are in the same
group when they name a common open rel, directly or through other assumptions
of the group. Each group has one obligation, on its first assumption in
source order:

```lean
theorem a.consistent :
    ∃ (ext_spec : ℤ → ℤ → Prop) (other_spec : ℤ → Prop),
      a_spec_of ext_spec ∧
      b_spec_of ext_spec other_spec ∧
      c_spec_of other_spec
```

One instance of all the group's open rels satisfies all its assumptions at
once. The group's other assumptions (`b`, `c`) have no `consistent`
obligation of their own: they are covered by this one. An assumption that
shares no open rel with any other is a group by itself, and its obligation is
`a.consistent : ∃ (external_call_spec : …), a_spec_of external_call_spec`.
Assumptions in different groups constrain disjoint sets of open rels, so
instances that satisfy each group combine into one that satisfies them all.

A `consistent` obligation must be proved without the assumptions: the audit
refuses it if it depends on any `<NS>.Spec.<a>_holds` axiom (`allowedFor` in
`Audit.lean`). Otherwise `⟨ext_spec, a_holds⟩` would prove any assumption
consistent. Every other obligation may use the assumptions.

## Values

- `vec![a, b, c]` is the list `[a, b, c]`.
- `[xs, ys].concat()` is `xs ++ ys`.
- `S { f: e, g: e2 }` is a struct value, and `S { f: e, ..base }` is
  functional update. The fields not given come from `base`.
- `Box::new(e)` and `e.clone()` are `e`.
- `if c { a } else { b }` unifies a branch whose element type is still open
  (`vec![]`, `None`, `TotalMap::constant(..)`) with the other branch.

`cases` alternatives written as blocks (`{ p; q; }`) check each statement's
partial operations only where the alternative's earlier statements hold. For
example, `{ l.len() > 0; r == l[0]; }` asks for `l[0]` only when `l` is
non-empty.

## What a reader must trust

The trusted files are still `Spec.lean`, `Statements.lean`, `Obligations.lean`
and `Audit.lean`, plus `Vocab.lean`. Each extension changes them as follows.

| Construct | Generated Lean | Trust impact |
|---|---|---|
| `#[inductive]` rel | `def r_spec … : Prop := r_pre … ∧ body` with `inductive_fixpoint`, one `mutual` block per group | Adds no axiom and no obligation. Lean checks the definition, including monotonicity. The reader reviews the body as a set of rules: the rel holds only where they derive it. |
| predicate (rel without output) | `r_spec args` in proposition position | None. This is new syntax for an existing kind of definition. |
| `#[djinn::ghost]` type | `structure` / `inductive` + projections + `Inhabited` in `Spec.lean` | Adds trusted definitions, reviewed like rels. They are not tied to any Rust type, and Charon and Aeneas never see them. |
| `Stream<T>`, `TotalMap<K, V>` | `ℕ → T`, `K → V`; `djinn_upd` in `Vocab.lean` (only when used) | `djinn_upd` is a definition over `Classical.propDecidable`, which the audit already allows. A stream index has the `wf` obligation `0 ≤ i`. |
| `#[open]` rel | `axiom r_spec : … → Prop` | Adds a new axiom, listed by name in the audit's allowed set. It is an opaque constant of an inhabited type, so it adds no logical strength. Every theorem must hold for all interpretations of the rel. |
| `#[assume]` rel | `def a_spec_of (open rels) : Prop`, `axiom a_holds : a_spec`; one obligation per group of assumptions sharing open rels, `a.consistent : ∃ rels, a_spec_of rels ∧ b_spec_of rels ∧ …` | Adds a real logical assumption, listed by name in the audit's allowed set. The obligation, proved without any `_holds` axiom, shows that one instance of the open rels satisfies all the assumptions of the group at once. |
| values (`vec!`, `concat`, struct update, blocks) | list literals, `++`, `S.mk …` | None. These are new syntax for existing terms. |

The audit's allowed axioms grow only by the `#[open]` and `#[assume]`
declarations of the crate's own `Spec.lean`, named one by one. A
specification without them gets the same audit as before.
