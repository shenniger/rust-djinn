# The kernel audit and shared-guard `wf` statements

Opt-in speed-ups of the Lean backend's verify that touch the trusted base:

- `DJINN_AUDIT_KERNEL=1`, the kernel audit: `Obligations.lean` is no longer
  built; the audit checks each proof against the statement `Statements.lean`
  elaborates without the proofs, in the kernel.
- `DJINN_WF_LINEAR=1`, shared-guard `wf` statements: a guard that several
  well-formedness items hold under is written once, as a `let`. It takes
  effect only together with `DJINN_AUDIT_KERNEL=1` (see below).
- `DJINN_REPLAY_SHARDS=N`, the audit's kernel replay on N threads (§4).

With all of them unset, the generated files and the audit are the same, byte
for byte, as without them. This note says what each one changes and argues
that none weakens what a `PASS` means.

## 1. The kernel audit: no `Obligations.lean` build

### What the default route establishes

1. `Statements.lean`: `axiom X : S_R`. `S_R` is the statement text,
   elaborated on Spec, Code, Vocab (and Tables), without `Proofs`.
2. `Obligations.lean`: `theorem X : S_O := <ns>.Proofs.X`. `S_O` is the same
   text, elaborated again, this time with `Proofs` imported. The elaborator
   checks `type(Proofs.X) =?= S_O`, then the kernel checks the theorem. On a
   big crate this is a file of several megabytes, built serially after
   `Proofs`.
3. Audit, `statements` phase (it imports `Obligations` and reads
   `Statements.olean` as data):
   - `O.X` is a theorem declared by `Obligations.lean`;
   - `S_O == S_R` as `Expr`s; the auxiliary constants each statement made
     (`match_k`) are compared too, and every other constant must come from the
     same module on both sides;
   - `collectAxioms O.X` contains only propext, Classical.choice, Quot.sound
     and Djinn.Vocab.platform_64, and no `sorryAx`.
4. Audit, `replay` phase: every package constant reachable from the `O.X` is
   re-added by the kernel onto the trusted imports (Mathlib, Aeneas, Lean). A
   declaration that skipped the kernel fails here.

Net result: the kernel accepted a theorem whose type is `S_R`, the statement
elaborated without the proofs, and whose proof is `Proofs.X`; its axioms are
allowed, and everything it uses passed the kernel.

### What the kernel route establishes (`emit::AUDIT_KERNEL_TEMPLATE`)

1. `Statements.lean` is the same, with one change: the generator's own proofs
   (`f.exists`, derived from `f.impl_correct`) are written there as theorems.
   The proof text is the one `Obligations.lean` has, elaborated without
   `Proofs`, from the axiom `f.impl_correct`.
2. `lake build <ns>.Proofs <ns>.Statements`. `Obligations.lean` is still
   generated, so that agents can read the pinned statements, but it is not
   built.
3. Audit, `statements` phase. The environment is `Proofs` plus the modules
   `Statements.lean` imports; `Statements.olean` is read as data. For each
   obligation `X`:
   - `D_X := theorem X : S_R := <ns>.Proofs.X`, at `S_R`'s universe
     parameters. For a generated proof, `D_X` is Statements.lean's own
     theorem.
   - Provenance (`statementPart`): every constant in `S_R`, and in the values
     of the Statements constants it reaches (match auxiliaries, the generated
     proofs), must be a Statements.lean constant or come from a module
     Statements.lean imports. Nothing in the statement can come from `Proofs`.
     Inside a generated proof, a reference to another obligation
     (`impl_correct`) becomes that obligation's `D`; only its type is walked,
     because its value is the implementer's proof.
   - Name clash: if `Proofs` declares any name that Statements.lean declares,
     every obligation fails, unless both hold the same declaration (the same
     kind, universe parameters, type and value: an equation lemma or an
     instance's auxiliary definition, which Lean realizes on demand in
     whichever module first asks for it). Otherwise `Proofs` could stand in
     for part of a statement.
   - The kernel (`Kernel.Environment.replay` of `D_X` with its Statements
     part) accepts `D_X` on that environment. This is the same
     `type(Proofs.X) =?= S_R` check the kernel did for `Obligations.lean`, now
     against `S_R` directly. It runs on a dedicated thread with the `--tstack`
     stack.
   - Axioms (`axiomsWalk`): every axiom reachable from `D_X`, walking the
     constants themselves (types, values, the constructors of inductives:
     what Lean's `collectAxioms` visits) rather than the per-module axiom
     records, with one memo for the whole run. A result is memoized only once
     it is complete (Tarjan's low-link: the walk of an inductive and its
     constructors meets itself). Same allowed set, same `sorry` verdict.
4. Audit, `replay` phase: the package's modules are read from `Proofs` and
   `Statements` down, the obligations are replaced by their `D_X`, and
   everything reachable is replayed onto the trusted base: the default
   route's replay, with `D_X` in place of `O.X`.

### Why it is no weaker

- **Same statement term.** The default route accepts only when `S_O == S_R`.
  The kernel route checks the proof against `S_R` itself, so the statement
  proved is literally the term `S_O` had to equal. Elaborating the text with
  `Proofs` in scope (the reason for the comparison: a macro, elaborator or
  instance in `Proofs` changing what the text means) no longer happens; that
  class of attack is gone rather than detected.
- **Same proof check.** In both routes the kernel checks `Proofs.X` against
  the statement's type. The default route also ran the elaborator's
  `isDefEq` first, which is not part of the trusted base. The only proofs the
  kernel route accepts beyond the default's are ones where the kernel accepts
  `Proofs.X : S_R` but Meta `isDefEq` failed or `S_O` elaborated differently:
  in both cases the kernel has certified a proof of the trusted statement.
- **Same axioms.** `collectAxioms O.X` is the set of axioms reachable from
  `S_O`'s constants and from `Proofs.X`. The kernel route walks the same graph
  from `D_X` (type `S_R`, value `Proofs.X`). For `exists`, the old value was
  the generated proof over `O.f.impl_correct`, whose value was
  `Proofs.f.impl_correct`; the new value is the same proof over the axiom
  `f.impl_correct`, which the audit replaces with `D_{f.impl_correct}` (same
  name, same type, value `Proofs.f.impl_correct`). The dependency sets are
  equal. Walking the constants is at least as strong as reading the modules'
  axiom records, which the Lean process that compiled `Proofs` wrote.
- **Same replay**, over the same kind of start set.
- **Every statements-phase check still runs:** `sorry`, axioms beyond the
  allowed set, statement mismatch (now: the kernel rejects `Proofs.X` for
  `S_R`, or a provenance or name-clash violation), and a missing or
  non-axiom Statements entry.
- **Still trusted, as before:** the generator's text, the Lean elaborator for
  `Statements.lean` (without `Proofs`), the kernel, and `findOLean` /
  `readModuleDataParts`. The per-module axiom records are no longer trusted.
  **New trusted code:** about 150 lines of Lean in `AUDIT_KERNEL_TEMPLATE`
  (`obligationDecl`, `statementTerms`, `statementPart`,
  `usedBy`/`axiomsWalk`, the two phases), and the Rust that selects the
  template and the lake targets.

### Negative tests (the `choice` example, both flags on)

| change to `Proofs.lean` | verdict |
|---|---|
| `safe_div.ens_0` proves a weaker statement (`… → True`) | FAIL: the kernel does not accept the proof for the statement Statements.lean elaborates (also in the replay) |
| `safe_div.ens_0 := by sorry` | FAIL: uses `sorryAx` |
| `safe_div.ens_0 := ax_ens0` (an `axiom` in Proofs) | FAIL: uses `AnyDemo.Proofs.ax_ens0` |
| Proofs declares `AnyDemo.Obligations.pick.unambiguous` | FAIL, every obligation: declared by Statements.lean and by the proofs |
| a theorem `bogusF : False` added past the kernel (`debug.skipKernelTC` + `addDecl`), used by `safe_div.ens_0` | the statements phase passes it (as the default route's does); FAIL in the replay |
| `pick_twice.ens_0` stated as `lo.val ≤ out.val` instead of `out.val ≥ lo.val` (definitionally equal) | PASS (the default route passes it too) |

## 2. `wf` statements with shared guards

### The form

Each `wf` item is its whole context chain, `C₁ (C₂ (… item))`, where a
context is `∀ x : T,`, `∀ i : ℤ, lo ≤ i → i < hi →`, a guard `g →`, or a
`match` arm. A guard can be the whole body of a `some` or of a lifted call,
repeated in every item under it, which makes the statement quadratic in the
specification.

With `DJINN_WF_LINEAR=1`, every guard `g` (40 characters or longer) that two
or more items hold under, at the same binders in scope, is written once:

    f_spec ins outs →
      (let wf₀ := fun (x₁ : T₁) … (xₘ : Tₘ) => (g : Prop);
      (… ∀ x₁ : T₁, … wf₀ x₁ … xₘ → item₁) ∧
      (… wf₀ x₁ … xₘ → item₂) ∧ …)

`x₁ … xₘ` are exactly the `∀`/`for` binders above that guard (an inner binder
hiding an outer one of the same name). Guards below a `match` arm stay in
place: the pattern binds names the context does not list.

### Why it states the same property, definitionally

1. **Zeta and beta give back the per-item term.** Instantiating each `let`
   (zeta) turns `wfₖ x⃗` into `(fun x⃗ => g) x⃗`, and beta reduction turns that
   into `g`, with `x⃗` the very binders `g` was written under. Both are
   definitional rules of the kernel, so the new statement and the per-item one
   are one proposition up to `rfl`. The conjunction is not re-associated and
   no `∀` or `→` moves, so after reduction the shape is the old one, item for
   item.
2. **The text elaborates to the same terms.** `g` inside
   `fun (x⃗ : T⃗) => (g : Prop)` and `g` as the antecedent of `→` under
   `∀ x⃗ : T⃗` are elaborated in the same local context, at the same expected
   sort. The names `wfₖ` cannot be captured: they use subscript digits, which
   no Rust identifier contains (U+2080..U+2089 are category No, not XID).
3. **The generator checks itself.** `emit::wf_conclusion` re-expands its own
   output as text (drops the `let`s, writes each `wfₖ x⃗ → ` back as `g → `)
   and must get the per-item text character for character; otherwise it emits
   the per-item form. It also falls back when the structured items
   (`Lowered::wf_items`) do not render to `Lowered::wf`.
4. **Old proofs still check, unchanged.** A proof of the per-item statement
   proves the shared-guard one (the kernel unfolds the `let`s), so no proof
   has to change. A "tree" form `C → (p₁ ∧ p₂)` would be shorter still, but
   only propositionally equivalent (`imp_and`, `forall_and`), and every
   existing `wf` proof would have to be rewritten.

Why only with the kernel audit: `Obligations.lean` elaborates a `theorem`'s
`let` as `have` (Lean marks it non-dependent) while the `axiom` in
`Statements.lean` keeps `let`, so the default audit's `Expr` comparison of
the two would fail on every shared-guard `wf`. The kernel route never
compares two elaborations.

Switching it on changes the statement text: `Statements` rebuilds once;
proofs do not change.

## 3. What it saves

Measured on three large crates (a bzip2 decoder, a PNG codec, an Opus
decoder), with `LEAN_NUM_THREADS=2` on a loaded machine (single numbers good
to about ±20%), seconds:

| stage | bzip2 off → on | png off → on | opus off → on |
|---|---|---|---|
| Statements.lean size | 72 KB → 56 KB | 2.66 MB → 0.80 MB | 7.33 MB → 1.71 MB |
| `lake build <ns>.Statements` | 11 → 12 | 214 → 44 | 756 → 118 |
| `Obligations.lean` build (serial, after Proofs) | 15 → 0 | 228 → 0 | 665 → 0 |
| audit, statements phase | 17 → 24 | 328 → 39 | 299 → 150 |
| audit, replay phase | 104 → 117 | 714 → 712 | 1425 → 1060 |

The obligations' verdicts were the same either way (78, 565 and 868 ok), and
for every declaration the shared-guard statement's elaborated type, after
zeta and beta reduction, was `Expr`-equal to the per-item one. On a big crate
the critical path loses the Obligations build and most of the Statements
build (minutes to a quarter of an hour); a small crate saves nothing
measurable.

## 4. The replay on several threads (`DJINN_REPLAY_SHARDS`)

A third opt-in speed-up, independent of the two above: `DJINN_REPLAY_SHARDS=N`
(N >= 2) runs the audit's `replay` phase on N threads of its one process (one
process, because the threads then share the imported library). Unset, 0 or 1,
`Audit.lean` is byte for byte what it was. With N >= 2 `verify` makes six
fixed edits to it (`emit::audit_lean_sharded`; each must match exactly once or
`verify` refuses): it inserts `replayShards`, a copy of Lean's own
`Kernel.Environment.replay` (`Lean/Replay.lean`) with one function changed,
the phase takes the thread count (`replay N`; a bare `replay` is refused), and
the one call `Kernel.Environment.replay newC base.toKernelEnv` becomes
`replayShards newC base N`. The statements phase, the axiom whitelist, the
constants that are read and replayed, and the output are unchanged.

How it checks: every thread walks all of `newC` in exactly the order the
replay does. A definition, theorem, opaque or axiom goes to the kernel for
checking in the one thread whose number is `hash name % N`; the other threads
add it unchecked. Inductive types and `Quot` are checked in every thread, as
the replay checks them (constructors and recursors are compared as it compares
them). After every addition, checked or not, the thread asserts that the
kernel now holds exactly the declaration that was read.

Why that is the same check: in every thread, after each step, the environment
is the one the single-threaded replay has after that step (a checked step adds
what the replay adds; an unchecked step adds the declaration as read, and the
assertion confirms it is stored as read). So each constant is checked, by its
thread, on exactly the environment the replay checks it on. If all threads
succeed, every constant passed the kernel; if the replay fails, the step it
fails at is checked by some thread on the same environment, and that thread
fails. Unsafe and partial constants are skipped as before, and a name that
clashes with the trusted imports is caught by the owning thread's kernel
check.

Tests: `emit`'s unit test rebuilds the default `Audit.lean` from the sharded
one (both templates), so the default path is untouched; an ignored test
(`cargo test -p djinn-syntax replay_shards_in_lean -- --ignored`, needs `lean`
on the PATH) runs the Lean code itself on hand-made constants for N = 2, 3, 4
and 7: good ones pass, and a false theorem, an ill-typed definition used by a
theorem of another thread, a theorem that is false only through another
thread's definition and a redeclared base name each fail, placed in every
thread in turn, as `Kernel.Environment.replay` fails on them. A theorem of
`False` added past the kernel (`debug.skipKernelTC` + `addDecl`) and used by an
obligation fails the sharded replay whichever thread owns it.

What it saves: the replay is the longest audit phase on a big crate; with 4
threads it ran about 3x faster on a loaded 16-core host and about 4x faster
with 16 threads on an idle large machine, where it levels off (the slowest
single constants and the import remain). Memory grows little: a few hundred
MB at 4 threads, about 25% at 16.
