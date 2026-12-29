//! What GUIDE.md says differently with the Anneal backend: `impl_correct` is about the compiler's
//! MIR in Anneal's semantics, not about an Aeneas model.

use crate::config::Config;

/// Sections 4 to 6 (the Lean backend's describe Aeneas).
pub fn sections(cfg: &Config) -> String {
    format!(
        r#"## 4. Rust the Anneal backend accepts

`verify` compiles your solution with Anneal's pinned compiler and captures its MIR as Lean data
(`{proofs}/{ns}/Captured.lean`: `Captured.program`, one `Captured.body_k` per function).
Charon and Aeneas still run (types and ambient functions of the specification are theirs), so
both must accept the code.

- Safe Rust only. Scalars, `bool`, `char`, structs, enums, `Option`, `Result`, arrays, slices, `Vec`,
  `&` and `&mut` of these. No `String`, `HashMap`, `&str`, trait objects, atomics, statics, I/O.
- No code that depends on how it is compiled: `cfg`, `cfg!`, `debug_assert!`, `env!`,
  `option_env!`, `file!`, `line!`, `Location::caller` are refused (the capture is a separate
  compilation without the crate's features).
- Prefer an index loop over `[T]` with `len()`, `x[i]`, scalar arithmetic and comparisons:
  those are what the tactics below step through. For anything else (`Vec` operations, calls,
  loads through `&T`, casts, subtraction and multiplication) find the lemma in Anneal's library
  or prove one from the definitions of `Trusted.MirSemantics`; both are imported.
- Every step must be free of undefined behavior, overflow and panics.

## 5. `impl_correct` with this backend

```lean
Djinn.Mir.Meets Captured.program k [arg₀, …] (fun e_ => ∃ r, e_.returns R r ∧ f_spec … r)
```

says: function `k` of the captured program, called on ANY memory and argument values that
represent the arguments, has no undefined behavior, does not panic, terminates, leaves
everything outside its `&mut` borrows and owned buffers unchanged, and returns with the
postcondition. `Djinn.Mir.Rep` (in `{proofs}/{ns}/Mir.lean`) says which MIR value represents
which Lean value; the `rep_T` of your specification's types are in `Views.lean`. `e_.leaves i R x'`
says that the `i`-th argument, a `&mut`, points to `x'` afterwards.

## 6. Proof patterns that work

```lean
theorem max.impl_correct : … := by
  intro a b hpre
  refine Meets.of_runs Captured.body_0 rfl (by rfl) (by rfl) ?_
  intro vs cm hcm hv ha
  match vs, ha with
  | [_, _], ⟨rfl, rfl, _⟩ =>                               -- the arguments' values
  mir_run
  by_cases h : a.val ≥ b.val
  · mir_true h; mir_branch                                 -- the comparison, then the switch
    mir_return hcm
    exact ⟨a, ⟨_, _, rfl, rfl⟩, …⟩
  · mir_false h; mir_branch
    mir_return hcm
    exact ⟨b, ⟨_, _, rfl, rfl⟩, …⟩
```

The pattern follows the representation in `ha`: a scalar is `[_], ⟨rfl, _⟩`; a struct of two
scalars `[.tuple [_, _]], ⟨⟨rfl, rfl⟩, _⟩`; a
fieldless enum by `[.enumVal _ _], ⟨⟨rfl, rfl⟩, _⟩` (then `cases` the Lean value); a slice by
`[.slicePtr p n], ⟨⟨hn, he⟩, _⟩`; a `&mut u32` by `[.ptr p], ⟨⟨w, ⟨aid, hp, hl⟩, _⟩, _⟩`.

| Tactic | Steps over |
|---|---|
| `mir_run` | storage markers, jumps, copies, constants, `!b`, discriminants, building structs/tuples/variants: until something must be decided |
| `mir_true h`, `mir_false h` | an integer comparison that comes out so because of `h` |
| `mir_branch` | a `switchInt` or `assert` on a decided value, then `mir_run` |
| `mir_add z h` | a checked `usize` addition; `h : z.val = x.val + y.val` |
| `mir_reborrow hr hc`, `mir_len hr` | `&*x` and `x.len()` of a slice; `hr := arg_valid hv rfl rfl`, `hc := arg_typed hv rfl rfl` |
| `mir_metadata hr`, `mir_index hi hs` | the length a bounds check reads; `x[i]`, with `hs : StoredAt …` from `he i hi` |
| `mir_write w d p l st` | `*x = v` for a `&mut` integer |
| `mir_write_index hi p s l st` | `x[i] = v` for a `&mut` slice of integers |
| `mir_return hcm`, `mir_return_mut w` | `return` with memory unchanged; with memory changed (`w : Within …`) |

**Loops.** Take the state at the loop head from the goal after `mir_run`, state a lemma
`RunsV2 (entryProgForBody Captured.program k) post (At k cm m block stmt slots)` for it with the
loop variables as `usize`s (`uval .isize i`) and the stale temporaries as variables, and prove it
by induction on what is left to do: one iteration of tactics, then `exact ih …`. In the caller,
`usize_const` turns an initial constant into a `usize`.

**Writing through `&mut`.** `store_int` gives, for a store of an integer, the memory after it, that
it is still `Within` what may be written, the value stored, and that everything disjoint is
as it was. Take `ArgsWrite …` of the goal as the set `w`, so that `mir_return_mut` closes the frame
condition, and `StoredAt.returned` to read the result in the caller's memory.

**Speed.** State facts about symbolic values with lemmas, not `rfl` or `decide`: unfolding the
semantics on a symbolic value can take minutes. If a tactic hangs, a value in the goal is
not in the form the tactics expect (`uval`, `sval`, a literal).

Facts about scalars (`I32`, `Usize`, `scalar_tac`), lists and slices are Aeneas's `Std`, as in the
specification.

"#,
        proofs = cfg.proofs_rel(),
        ns = cfg.ns
    )
}

/// The guide `g` of the Lean backend, for this one.
pub fn adapt(cfg: &Config, g: &str) -> String {
    let (Some(from), Some(to)) = (g.find("## 4. Rust that Aeneas can model"), g.find("## 6a. Specification features")) else {
        return format!("{g}\n{}", sections(cfg));
    };
    let mut out = format!("{}{}{}", &g[..from], sections(cfg), &g[to..]);
    for (a, b) in REPLACE {
        out = out.replace(a, b);
    }
    out
}

/// What the common sections say of the Aeneas model.
const REPLACE: &[(&str, &str)] = &[
    ("You are the implementer in a Djinn-on-Aeneas project.", "You are the implementer in a Djinn-on-Anneal project: `impl_correct` is proved of the MIR\nthe Rust compiler made from your code (sections 4 to 6)."),
    ("`⦃ ⦄` is `Aeneas.Std.WP.spec`,\n  inhabited only by `ok`.", "`Djinn.Mir.Meets`\n  (section 5), which also excludes undefined behavior and stray writes."),
    ("4. rejects opaque/external items (no escape hatches);", "4. rejects opaque/external items (no escape hatches), and captures the MIR of your\n   Rust as `Captured.lean`;"),
    ("because their statements name the\n  Aeneas model of your Rust;", "because their statements name the\n  captured MIR of your Rust;"),
    ("the Aeneas model of **your** Rust (regenerated by every `verify`;", "the Aeneas model of **your** Rust, which no obligation here mentions (`Captured.lean`, `Mir.lean`, `Views.lean` and `MirProof.lean` beside it are what `impl_correct` is about: sections 4 to 6; regenerated by every `verify`;"),
    ("A `func`'s Aeneas model is the stub in `Code/Funs.lean` named below, which\nunfolds to your `solution::f`; its loops become `…_loop…` helpers.\n", ""),
];

#[cfg(test)]
mod tests {
    #[test]
    fn the_replaced_texts_are_in_the_guide() {
        let g = include_str!("guide.rs");
        for (a, _) in super::REPLACE {
            assert!(g.contains(a), "guide.rs no longer says {a:?}");
        }
        assert!(g.contains("## 4. Rust that Aeneas can model") && g.contains("## 6a. Specification features"));
    }
}
