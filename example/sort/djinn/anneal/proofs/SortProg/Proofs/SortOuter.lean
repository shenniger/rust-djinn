/-  SortOuter.lean — the outer loop of `sort`. -/
import SortProg.Spec
import SortProg.MirProof
import SortProg.Captured
import SortProg.Proofs.SpecFacts
import SortProg.Proofs.VecBorrow
import SortProg.Proofs.SortInner

open Aeneas Std Result
open SortProg.Spec
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Djinn.Mir

set_option maxHeartbeats 1000000

namespace SortProg.Proofs

/-- The locals at the head of the outer loop. -/
noncomputable abbrev outerSlots (r p : PtrVal) (n : UInt64) (i : Usize) (o9 o15 o24 o25 o26 o29 o30 o31 o33 o34 o36 o39 o40 o41 o44 o45 o46 o49 o50 o51 o54 o55 o56 o57 o58 o60 : Option Val) : List LocalSlot :=
  [.immediate (some .unit), .immediate (some (.ptr r)), .immediate (some (.slicePtr p n)), .dead, .dead, .immediate (some (lenVal n)),
   .dead, .immediate (some (uval .isize i)), .immediate (some .unit), .immediate o9, .immediate (some (uval .isize i)), .immediate (some (lenVal n)),
   .dead, .dead, .dead, .immediate o15, .dead, .dead,
   .dead, .dead, .dead, .dead, .dead, .dead,
   .immediate o24, .immediate o25, .immediate o26, .dead, .dead, .immediate o29,
   .immediate o30, .immediate o31, .dead, .immediate o33, .immediate o34, .dead,
   .immediate o36, .dead, .dead, .immediate o39, .immediate o40, .immediate o41,
   .dead, .dead, .immediate o44, .immediate o45, .immediate o46, .dead,
   .dead, .immediate o49, .immediate o50, .immediate o51, .dead, .dead,
   .immediate o54, .immediate o55, .immediate o56, .immediate o57, .immediate o58, .dead,
   .immediate o60]

/-- The outer loop: each round puts one more element in its final place. -/
theorem outer_loop {post : TerminalOut → Prop} {cm : CallerMemory} {r p : PtrVal} {n : UInt64} {l0 : List I32}
    (hu : l0.length ≤ Usize.max) (hpw : p.width = .isize) (hwr : 0 < l0.length → ∃ ba, p.allocId = some ba ∧ Writable cm ba)
    (hQ : ∀ m l sl, Inv cm p n m l → l.Perm l0 → l.Pairwise (fun a b => a.val ≤ b.val) →
      post (.returned ⟨.unit, extractReturnMemoryV2 cm m sl⟩)) (d : Nat) :
    ∀ (m : MemoryState) (l : List I32) (i : Usize) (o9 o15 o24 o25 o26 o29 o30 o31 o33 o34 o36 o39 o40 o41 o44 o45 o46 o49 o50 o51 o54 o55 o56 o57 o58 o60 : Option Val), Inv cm p n m l → l.Perm l0 → Placed l i.val →
      l.length - i.val = d → i.val ≤ l.length →
      RunsV2 (entryProgForBody Captured.program 0) post
        (stateV2 (frameV2 0 3 5 (outerSlots r p n i o9 o15 o24 o25 o26 o29 o30 o31 o33 o34 o36 o39 o40 o41 o44 o45 o46 o49 o50 o51 o54 o55 o56 o57 o58 o60)) cm m) := by
  induction d with
  | zero =>
    intro m l i o9 o15 o24 o25 o26 o29 o30 o31 o33 o34 o36 o39 o40 o41 o44 o45 o46 o49 o50 o51 o54 o55 o56 o57 o58 o60 h hp hpl hd hi
    have hn := h.len
    mir_false (show ¬ i.val < n.toNat by omega)
    mir_branch
    refine runsV2_done (evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) (hQ m l _ h hp ?_)
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    exact hpl a b hab hb (by omega)
  | succ d ih =>
    intro m l i o9 o15 o24 o25 o26 o29 o30 o31 o33 o34 o36 o39 o40 o41 o44 o45 o46 o49 o50 o51 o54 o55 o56 o57 o58 o60 h hp hpl hd hi
    have hn := h.len
    have hll := hp.length_eq
    have hil : i.val < l.length := by omega
    have hin : i.val < n.toNat := by omega
    obtain ⟨ba, hba, hwb⟩ := hwr (by omega)
    obtain ⟨z, hz⟩ := usize_succ i (by omega)
    mir_true hin
    mir_branch
    mir_add z hz
    mir_branch
    refine inner_loop (by omega) hpw h i ?_ _ i z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl (by omega) (_root_.le_refl _) (by omega) hil ?_
    · intro k j o9 o15 o24 o25 o26 o29 o30 o31 o33 o34 o36 o37 o39 o40 o41 o44 o45 o46 o49 o50 o51 o54 o55 o56 o57 o58 o60 hik hk hmin
      have hkn : k.val < n.toNat := by omega
      mir_bounds h.ok hpw
      mir_true hin
      mir_branch
      mir_index hin (h.el i.val hil)
      mir_run
      mir_bounds h.ok hpw
      mir_true hkn
      mir_branch
      mir_index hkn (h.el k.val hk)
      mir_run
      mir_bounds h.ok hpw
      mir_true hin
      mir_branch
      obtain ⟨m1, hst1, h1⟩ := h.set hba hwb hil l[k.val]
      obtain ⟨_, e, hl0⟩ := h.el i.val hil
      cases hba.symm.trans e
      mir_write_i32 hin hba (h.el i.val hil) hl0 hst1
      mir_run
      mir_bounds h1.ok hpw
      mir_true hkn
      mir_branch
      have hk1 : k.val < (l.set i.val l[k.val]).length := by rw [List.length_set]; exact hk
      obtain ⟨m2, hst2, h2⟩ := h1.set hba hwb hk1 l[i.val]
      obtain ⟨_, e, hl1⟩ := h1.el k.val hk1
      cases hba.symm.trans e
      mir_write_i32 hkn hba (h1.el k.val hk1) hl1 hst2
      mir_run
      mir_add z hz
      mir_branch
      refine ih m2 _ z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h2 ((List.set_set_perm hil hk).trans hp) ?_ ?_ ?_
      · rw [hz]; exact hpl.swap hil hk hik hmin
      · simp only [List.length_set]; omega
      · simp only [List.length_set]; omega
    · intro x hx h1 h2
      have : x = i.val := by omega
      subst this
      exact _root_.le_refl _

end SortProg.Proofs
