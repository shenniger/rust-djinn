---
name: djinn-specs
description: Write, check and repair djinn specifications (the `djinn! { … }` blocks in Rust crates that use rust-djinn). Use when the user asks to specify a function with djinn, edits a djinn! block, or gets an error or counterexample from `cargo djinn smoke-test`, `translate` or `verify`.
---

# Writing djinn specifications

djinn is a specification language embedded in Rust. Inside `djinn! { … }`,
a `fn` is not code but a set of **facts** relating its inputs to its output.
An LLM agent (run by `cargo djinn implement`) later writes the Rust code and
Lean proofs. Your job is the specification: it must say exactly what the
user means, and allow **exactly one output for every valid input**.

## Ground rules

- **Never write the implementation or the proofs.** Leave `djinn/solution/`
  and `djinn/proofs/` alone; that's the implementer's job.
- **Never run `cargo djinn implement` or `cargo djinn optimize` without the
  user's go-ahead.** They start paid agent runs. `smoke-test`, `translate`,
  `status` and `verify` are free; use them freely.
- **Describe the answer, not the algorithm.** Ask "how would I recognize the
  right output?", not "how would I compute it?". No loops, no `let`, no
  assignments: every line is a fact, and all facts hold at once.
- **Ask when the intent is unclear** (ties, empty inputs, errors, overflow).
  Ambiguity in the request becomes ambiguity in the specification.

## The loop

1. Read the crate's existing `djinn!` blocks and types first. Reuse their
   rels and naming.
2. Write or change the declaration. Check it against
   [rules.md](references/rules.md): most failed specifications break one of
   those rules.
3. Run `cargo djinn smoke-test --only NAME` and read every line:
   - `ok`: nothing found on small inputs. Good, but not a proof.
   - `AMBIGUOUS`: an input with two outputs. A fact is missing; the
     counterexample shows which.
   - `NO OUTPUT FOR SOME INPUT`: facts clash for that input, or the output
     type is too small.
   - `CONTRADICTION`: facts always clash. The listed lines are the culprits.
   - `unsupported`: the smoke-test can't check this (structs, `match` on an
     `Option` or `Result`, `Option` of an enum, quantifiers over whole lists,
     deep recursion, `domain(…)`). Not an error. Reason about uniqueness
     yourself, and still check that the specification translates (step 4).
     Where you have the choice, prefer forms it can check: for an
     `Option` output, `if c { exists x: T { r == Some(x); … } } else { r == None; }`
     rather than `match r { … }`.
   - `INCONCLUSIVE`: the solver gave up. Typical causes: large
     multiplications, nested quantifiers, counting (`filter(…).count()`).
     Try `--timeout 120`; if it stays inconclusive, reason it through and say
     so.
   - `--only NAME` checks only that declaration, not the rels it uses. Run
     the plain `cargo djinn smoke-test` once before handing back (it also
     checks existence for `#[total]` rels).
4. Run `cargo djinn translate`. If the toolchain is installed, check that the
   generated Lean type-checks: `(cd djinn/proofs && lake build <NS>.Spec
   <NS>.Statements)`, where `<NS>` is the crate's `namespace`. Errors such as
   "omega could not prove the goal" come from recursion (see rules.md).
5. Before handing back, go through the checklist below, then tell the user
   which checks passed and which said `unsupported`.

## Checklist

- Is there exactly one output for every input that meets `#[requires]`?
  Think of ties, empty lists, duplicates, `0`, the type's minimum and maximum.
- Does the output type hold every answer? Specification arithmetic never
  overflows; `abs` of an `i32` needs an `i64`.
- Is *every* part of the output pinned down: the length of a `Vec` as well as
  its elements, every struct field, unchanged elements of a `&mut` parameter?
- Are multisets compared by counting, not membership?
- Is every index, division and `unwrap` guarded where it might be undefined?
- Does a relation with many answers appear under `!=`, `<` or `!`? Those
  mean "*some* answer". See rules.md.
- Is every precondition something callers can actually establish? Should
  bad input be an error (`Result`) instead?

## References

- [references/rules.md](references/rules.md): precise rules, restrictions and
  traps. Read before writing anything non-trivial.
- [references/patterns.md](references/patterns.md): tested patterns, from
  binary search to graphs, encoders and state with invariants.
- [references/language.md](references/language.md): everything the language
  offers, in one table.
- The book, for humans: <https://djinn.rs/introduction.html>.
