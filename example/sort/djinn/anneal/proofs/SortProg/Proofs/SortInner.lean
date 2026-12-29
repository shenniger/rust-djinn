/-  SortInner.lean — the inner loop of `sort`. -/
import SortProg.Spec
import SortProg.MirProof
import SortProg.Captured
import SortProg.Proofs.SpecFacts
import SortProg.Proofs.VecBorrow
import SortProg.Proofs.SortMem

open Aeneas Std Result
open SortProg.Spec
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Djinn.Mir

set_option maxHeartbeats 1000000

namespace SortProg.Proofs

/-- The locals at the head of the inner loop. -/
noncomputable abbrev innerSlots (r p : PtrVal) (n : UInt64) (i k j : Usize) (o9 o15 o16 o17 o24 o25 o26 o29 o30 o31 o33 o34 o36 o39 o40 o41 o44 o45 o46 o49 o50 o51 o54 o55 o56 o57 o58 o60 : Option Val) : List LocalSlot :=
  [.immediate (some .unit), .immediate (some (.ptr r)), .immediate (some (.slicePtr p n)), .dead, .dead, .immediate (some (lenVal n)),
   .dead, .immediate (some (uval .isize i)), .immediate (some .unit), .immediate o9, .dead, .dead,
   .immediate (some (uval .isize k)), .immediate (some (uval .isize j)), .dead, .immediate o15, .immediate o16, .immediate o17,
   .immediate (some (uval .isize j)), .immediate (some (lenVal n)), .dead, .dead, .dead, .dead,
   .immediate o24, .immediate o25, .immediate o26, .dead, .dead, .immediate o29,
   .immediate o30, .immediate o31, .dead, .immediate o33, .immediate o34, .dead,
   .immediate o36, .dead, .dead, .immediate o39, .immediate o40, .immediate o41,
   .dead, .dead, .immediate o44, .immediate o45, .immediate o46, .dead,
   .dead, .immediate o49, .immediate o50, .immediate o51, .dead, .dead,
   .immediate o54, .immediate o55, .immediate o56, .immediate o57, .immediate o58, .dead,
   .immediate o60]

/-- The locals once the inner loop is over. -/
noncomputable abbrev exitSlots (r p : PtrVal) (n : UInt64) (i k j : Usize) (o9 o15 o24 o25 o26 o29 o30 o31 o33 o34 o36 o37 o39 o40 o41 o44 o45 o46 o49 o50 o51 o54 o55 o56 o57 o58 o60 : Option Val) : List LocalSlot :=
  [.immediate (some .unit), .immediate (some (.ptr r)), .immediate (some (.slicePtr p n)), .dead, .dead, .immediate (some (lenVal n)),
   .dead, .immediate (some (uval .isize i)), .immediate (some .unit), .immediate o9, .dead, .dead,
   .immediate (some (uval .isize k)), .immediate (some (uval .isize j)), .dead, .immediate o15, .dead, .dead,
   .dead, .dead, .dead, .dead, .dead, .dead,
   .immediate o24, .immediate o25, .immediate o26, .dead, .dead, .immediate o29,
   .immediate o30, .immediate o31, .dead, .immediate o33, .immediate o34, .dead,
   .immediate o36, .immediate o37, .immediate (some (uval .isize i)), .immediate o39, .immediate o40, .immediate o41,
   .dead, .dead, .immediate o44, .immediate o45, .immediate o46, .dead,
   .dead, .immediate o49, .immediate o50, .immediate o51, .dead, .dead,
   .immediate o54, .immediate o55, .immediate o56, .immediate o57, .immediate o58, .dead,
   .immediate o60]

/-- The bounds check of `x[i]` for `x : &mut [i32]`: `ok` that `x` is valid, `w` the width of its pointer. -/
macro "mir_bounds" ok:term:max w:term:max : tactic => `(tactic| (
  mir_assign (fake_rv rfl rfl $ok) (check_raw $w); mir_tidy
  mir_assign (metadata_raw_rv rfl) (check_len _); mir_tidy))

/-- `x[i] = value` for `x : &mut [i32]` and a value that is not a literal (`mir_write_index` checks its type by `rfl`). -/
macro "mir_write_i32" hi:term:max p:term:max s:term:max l:term:max st:term:max : tactic => `(tactic| (
  refine runsV2_step (step_store rfl rfl rfl rfl (index_dest rfl rfl rfl $hi rfl $p $s) rfl (write_elem (check_i32 _) $l $st) rfl) ?_; mir_tidy))

/-- The inner loop: `k` ends as the position of a smallest element of `l[i..]`. -/
theorem inner_loop {post : TerminalOut → Prop} {cm : CallerMemory} {r p : PtrVal} {n : UInt64} {m : MemoryState} {l : List I32}
    (hu : l.length ≤ Usize.max) (hpw : p.width = .isize) (h : Inv cm p n m l) (i : Usize)
    (hx : ∀ (k j : Usize) (o9 o15 o24 o25 o26 o29 o30 o31 o33 o34 o36 o37 o39 o40 o41 o44 o45 o46 o49 o50 o51 o54 o55 o56 o57 o58 o60 : Option Val), i.val ≤ k.val → (hk : k.val < l.length) →
      (∀ x (hx : x < l.length), i.val ≤ x → l[k.val].val ≤ l[x].val) →
      RunsV2 (entryProgForBody Captured.program 0) post
        (stateV2 (frameV2 0 14 10 (exitSlots r p n i k j o9 o15 o24 o25 o26 o29 o30 o31 o33 o34 o36 o37 o39 o40 o41 o44 o45 o46 o49 o50 o51 o54 o55 o56 o57 o58 o60)) cm m)) (d : Nat) :
    ∀ (k j : Usize) (o9 o15 o16 o17 o24 o25 o26 o29 o30 o31 o33 o34 o36 o39 o40 o41 o44 o45 o46 o49 o50 o51 o54 o55 o56 o57 o58 o60 : Option Val), l.length - j.val = d → j.val ≤ l.length → i.val ≤ k.val → i.val < j.val →
      (hk : k.val < l.length) → (∀ x (hx : x < l.length), i.val ≤ x → x < j.val → l[k.val].val ≤ l[x].val) →
      RunsV2 (entryProgForBody Captured.program 0) post
        (stateV2 (frameV2 0 6 5 (innerSlots r p n i k j o9 o15 o16 o17 o24 o25 o26 o29 o30 o31 o33 o34 o36 o39 o40 o41 o44 o45 o46 o49 o50 o51 o54 o55 o56 o57 o58 o60)) cm m) := by
  have hn := h.len
  induction d with
  | zero =>
    intro k j o9 o15 o16 o17 o24 o25 o26 o29 o30 o31 o33 o34 o36 o39 o40 o41 o44 o45 o46 o49 o50 o51 o54 o55 o56 o57 o58 o60 hd hj hik hij hk hle
    mir_false (show ¬ j.val < n.toNat by omega)
    mir_branch
    exact hx k j _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hik hk fun x hx h1 => hle x hx h1 (by omega)
  | succ d ih =>
    intro k j o9 o15 o16 o17 o24 o25 o26 o29 o30 o31 o33 o34 o36 o39 o40 o41 o44 o45 o46 o49 o50 o51 o54 o55 o56 o57 o58 o60 hd hj hik hij hk hle
    have hjl : j.val < l.length := by omega
    have hjn : j.val < n.toNat := by omega
    have hkn : k.val < n.toNat := by omega
    mir_true hjn
    mir_branch
    mir_bounds h.ok hpw
    mir_true hjn
    mir_branch
    mir_index hjn (h.el j.val hjl)
    mir_run
    mir_bounds h.ok hpw
    mir_true hkn
    mir_branch
    mir_index hkn (h.el k.val hk)
    obtain ⟨z, hz⟩ := usize_succ j (by omega)
    by_cases hc : l[j.val].val < l[k.val].val
    · mir_true hc
      mir_branch
      mir_add z hz
      mir_branch
      refine ih j z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) hjl fun x hx h1 h2 => ?_
      by_cases hxj : x = j.val
      · subst hxj; exact _root_.le_refl _
      · have := hle x hx h1 (by omega); omega
    · mir_false hc
      mir_branch
      mir_add z hz
      mir_branch
      refine ih k z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) hik (by omega) hk fun x hx h1 h2 => ?_
      by_cases hxj : x = j.val
      · subst hxj; omega
      · exact hle x hx h1 (by omega)

end SortProg.Proofs
