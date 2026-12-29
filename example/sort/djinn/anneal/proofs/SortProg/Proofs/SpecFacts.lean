/-  SpecFacts.lean — facts about the specification alone. -/
import Aeneas
import SortProg.Spec
import SortProg.Vocab
import SortProg.MirProof
import SortProg.Code.Funs
import SortProg.Views

open Aeneas Std Result
open SortProg.Spec
open Djinn.Vocab
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Djinn.Mir
open scoped Classical

set_option maxHeartbeats 1000000

namespace SortProg.Proofs

/-! ## Helpers about the specification -/

theorem perm_of_spec {l t : List I32} (h : perm_spec l t) : t.Perm l := by
  obtain ⟨-, -, h1, h2⟩ := h
  rw [List.perm_iff_count]
  intro x
  by_cases hl : x ∈ l
  · exact_mod_cast h1 x hl
  by_cases ht : x ∈ t
  · exact_mod_cast h2 x ht
  rw [List.count_eq_zero_of_not_mem hl, List.count_eq_zero_of_not_mem ht]

theorem pairwise_of_spec {v : List I32}
    (h : ∀ i : ℤ, 0 ≤ i → i < ((v.length : ℤ) - 1) → (v[i.toNat]!).val ≤ (v[((i + 1) : ℤ).toNat]!).val) :
    v.Pairwise (fun a b => a.val ≤ b.val) := by
  have : IsTrans I32 (fun a b => a.val ≤ b.val) := ⟨fun _ _ _ h1 h2 => _root_.le_trans h1 h2⟩
  rw [← List.isChain_iff_pairwise, List.isChain_iff_getElem]
  intro i hi
  have := h i (by omega) (by omega)
  rw [show ((i : ℤ) + 1).toNat = i + 1 by omega, Int.toNat_natCast] at this
  rwa [getElem!_pos v i (by omega), getElem!_pos v (i+1) (by omega)] at this

theorem spec_of_sorted {l t : List I32} (hp : t.Perm l) (hs : t.Pairwise (fun a b => a.val ≤ b.val)) : sort_spec l t := by
  refine ⟨trivial, ⟨trivial, by rw [hp.length_eq], fun x _ => by rw [hp.count_eq], fun x _ => by rw [hp.count_eq]⟩, ?_⟩
  intro i h0 h1
  rw [getElem!_pos t _ (by omega), getElem!_pos t _ (by omega)]
  exact List.pairwise_iff_getElem.1 hs _ _ _ _ (by omega)

/-- The largest element exists. -/
theorem exists_max (l : List I32) (h : l ≠ []) : ∃ r ∈ l, ∀ x ∈ l, x.val ≤ r.val := by
  induction l with
  | nil => exact absurd rfl h
  | cons a l ih =>
    by_cases hl : l = []
    · subst hl; exact ⟨a, by simp, by simp⟩
    obtain ⟨r, hr, hm⟩ := ih hl
    by_cases hc : a.val ≤ r.val
    · exact ⟨r, .tail _ hr, by simpa [hc] using hm⟩
    · refine ⟨a, .head _, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact _root_.le_refl _
      · have := hm x hx; omega

/-- The MIR constants `0` and `1` as `usize`s. -/
theorem const0 : truncateBits .isize 0#128 = (0#usize).bv.setWidth 128 := by
  rw [← usize_const (k := 0) 0#usize rfl]; rfl
theorem const1 : truncateBits .isize 1#128 = (1#usize).bv.setWidth 128 := by
  rw [← usize_const (k := 1) 1#usize rfl]; rfl

theorem usize_succ (i : Usize) (h : i.val + 1 ≤ Usize.max) : ∃ z : Usize, z.val = i.val + 1 := by
  have h2 : i.val + 1 < 2 ^ System.Platform.numBits := by have := Usize.max_def; have := Nat.two_pow_pos System.Platform.numBits; scalar_tac
  exact ⟨⟨BitVec.ofNat _ (i.val + 1)⟩, by
    change (BitVec.ofNat System.Platform.numBits (i.val + 1)).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2]⟩

end SortProg.Proofs
