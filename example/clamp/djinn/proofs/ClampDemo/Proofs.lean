/-  Proofs.lean — the implementer's file. Written once by `cargo djinn
    translate`, never overwritten. Replace every `sorry`; add any helper
    lemmas you need (loop invariants, bridging lemmas) in this file. -/
import Aeneas
import ClampDemo.Spec
import ClampDemo.Vocab
import ClampDemo.Code.Funs

open Aeneas Std Result
open ClampDemo.Spec
open ClampDemo.spec
open spec.djinn_ghost_clamp
open Djinn.Vocab

namespace ClampDemo.Proofs

/-! ## the leaves, unfolded: each relation in the form the proofs use -/

attribute [local simp] Z.of_i32 Z.of_usize Z.lit Z.le Z.lt Z.gt Z.ge Z.eq

theorem clamp_pre_iff (x lo hi : I32) : clamp_pre x lo hi ↔ lo.val ≤ hi.val := by
  simp [clamp_pre, djinn_leaf_clamp_0]

theorem clamp_spec_iff (x lo hi r : I32) :
    clamp_spec x lo hi r ↔
      lo.val ≤ hi.val ∧ (lo.val ≤ r.val ∧ r.val ≤ hi.val) ∧ (x.val < lo.val → r = lo) ∧
      (x.val > hi.val → r = hi) ∧ ((lo.val ≤ x.val ∧ x.val ≤ hi.val) → r = x) := by
  simp only [clamp_spec, clamp_pre_iff, djinn_leaf_clamp_1, djinn_leaf_clamp_2, djinn_leaf_clamp_3,
    djinn_leaf_clamp_4, djinn_leaf_clamp_5, djinn_leaf_clamp_6, djinn_leaf_clamp_7]
  simp [IScalar.eq_equiv]
  by_cases h1 : lo.val ≤ r.val <;> by_cases h2 : lo.val ≤ x.val <;> simp [h1, h2]
  all_goals (intros; rcases (show hi.val < x.val ∨ x.val ≤ hi.val by omega) with hx | hx <;> first | simp [hx, _root_.not_le.mpr hx] | simp [hx, _root_.not_lt.mpr hx])

theorem count_negative_spec_iff (v : Aeneas.Std.Slice I32) (r : Usize) :
    count_negative_spec v r ↔ (r.val : ℤ) = (v.val.countP (fun y => decide (y.val < 0)) : ℤ) := by
  simp only [count_negative_spec, count_negative_pre, djinn_leaf_count_negative_0, djinn_leaf_count_negative_1]
  -- the monadic count never fails: its predicate is total
  rw [Djinn.Vocab.countM_ok _ (fun y : I32 => decide (y.val < 0)) (by intro y; simp)]
  simp

theorem min_spec_iff (a b r : I32) : min_spec a b r ↔ r.val ≤ a.val ∧ r.val ≤ b.val ∧ (r = a ∨ r = b) := by
  simp [min_spec, min_pre, djinn_leaf_min_0, djinn_leaf_min_1, djinn_leaf_min_2, IScalar.eq_equiv]
  by_cases h : r.val = a.val <;> simp [h]

theorem max_spec_iff (a b r : I32) : max_spec a b r ↔ r.val ≥ a.val ∧ r.val ≥ b.val ∧ (r = a ∨ r = b) := by
  simp [max_spec, max_pre, djinn_leaf_max_0, djinn_leaf_max_1, djinn_leaf_max_2, IScalar.eq_equiv]
  by_cases h : r.val = a.val <;> simp [h]

/-! ## clamp -/

theorem clamp.unambiguous :
    ∀ (x : I32) (lo : I32) (hi : I32) (o₁ : I32) (o₂ : I32),
      clamp_spec x lo hi o₁ → clamp_spec x lo hi o₂ → o₁ = o₂ := by
  intro x lo hi o₁ o₂ h₁ h₂
  rw [clamp_spec_iff] at h₁ h₂
  obtain ⟨_, _, hl₁, hh₁, hm₁⟩ := h₁
  obtain ⟨_, _, hl₂, hh₂, hm₂⟩ := h₂
  by_cases hl : x.val < lo.val
  · exact (hl₁ hl).trans (hl₂ hl).symm
  by_cases hh : x.val > hi.val
  · exact (hh₁ hh).trans (hh₂ hh).symm
  exact (hm₁ (by omega)).trans (hm₂ (by omega)).symm

theorem clamp.impl_correct (x lo hi : I32) (h : clamp_pre x lo hi) :
    ClampDemo.spec.clamp x lo hi ⦃ r => clamp_spec x lo hi r ⦄ := by
  unfold ClampDemo.spec.clamp ClampDemo.solution.clamp
  rw [clamp_pre_iff] at h
  simp only [clamp_spec_iff]
  split <;> (try split) <;> step* <;>
    simp_all [IScalar.lt_equiv] <;> omega

/-! ## count_negative -/

theorem count_negative.unambiguous :
    ∀ (v : Aeneas.Std.Slice I32) (o₁ : Usize) (o₂ : Usize),
      count_negative_spec v o₁ → count_negative_spec v o₂ → o₁ = o₂ := by
  intro v o₁ o₂ h₁ h₂
  rw [count_negative_spec_iff] at h₁ h₂
  apply UScalar.eq_of_val_eq
  omega

def CountInv (v : Aeneas.Std.Slice I32) (count i : Usize) : Prop :=
  i.val ≤ v.val.length ∧
  count.val = (v.val.take i.val).countP (fun y => decide (y.val < 0))

theorem count_body (v : Aeneas.Std.Slice I32) (count i : Usize)
    (h : CountInv v count i) :
    ClampDemo.solution.count_negative_loop.body v count i ⦃ r =>
      match r with
      | .done c => count_negative_spec v c
      | .cont s => CountInv v s.1 s.2 ∧ v.val.length - s.2.val < v.val.length - i.val ⦄ := by
  obtain ⟨hi, hc⟩ := h
  have hci : count.val ≤ i.val := by
    have := List.countP_le_length (p := fun y : I32 => decide (y.val < 0))
      (l := v.val.take i.val)
    simp only [List.length_take] at this
    omega
  unfold ClampDemo.solution.count_negative_loop.body
  step*
  · rename_i hlt
    have hil : i.val < v.val.length := by
      simpa only [UScalar.lt_equiv, Slice.len_val, Slice.length] using hlt
    have ht : (v.val.take (i.val + 1)).countP (fun y => decide (y.val < 0)) =
        count.val + if i2.val < 0 then 1 else 0 := by
      rw [List.take_add_one, List.countP_append]
      simp [List.getElem?_eq_getElem hil, ← hc, i2_post]
    split
    · step* <;> try scalar_tac
      all_goals simp_all [CountInv, IScalar.lt_equiv] <;> omega
    · step* <;> try scalar_tac
      all_goals simp_all [CountInv, IScalar.lt_equiv] <;> omega
  · rename_i hstop
    have he : i.val = v.val.length := by
      simp only [UScalar.lt_equiv, Slice.len_val, Slice.length] at hstop
      omega
    simp only [he, List.take_length] at hc
    rw [count_negative_spec_iff]
    omega

theorem count_negative.impl_correct (v : Aeneas.Std.Slice I32)
    (_h : count_negative_pre v) :
    ClampDemo.spec.count_negative v ⦃ r => count_negative_spec v r ⦄ := by
  unfold ClampDemo.spec.count_negative ClampDemo.solution.count_negative
    ClampDemo.solution.count_negative_loop
  apply loop.spec_decr_nat (fun (_, i) => v.val.length - i.val)
    (fun (count, i) => CountInv v count i)
  · rintro ⟨count, i⟩ hinv
    simp only at hinv ⊢
    refine Aeneas.Std.WP.spec_mono (count_body v count i hinv) ?_
    intro r hr
    cases r <;> exact hr
  · simp [CountInv]

/-! ## min -/

theorem min.unambiguous :
    ∀ (a : I32) (b : I32) (o₁ : I32) (o₂ : I32),
      min_spec a b o₁ → min_spec a b o₂ → o₁ = o₂ := by
  intro a b o₁ o₂ h₁ h₂
  rw [min_spec_iff] at h₁ h₂
  obtain ⟨ha₁, hb₁, rfl | rfl⟩ := h₁
  all_goals obtain ⟨ha₂, hb₂, rfl | rfl⟩ := h₂
  all_goals apply IScalar.eq_of_val_eq; omega

theorem min.impl_correct (a b : I32) (h : min_pre a b) :
    ClampDemo.spec.min a b ⦃ r => min_spec a b r ⦄ := by
  unfold ClampDemo.spec.min ClampDemo.solution.min
  simp only [min_spec_iff]
  split <;> step* <;> simp_all [IScalar.le_equiv] <;> omega

/-! ## max -/

theorem max.unambiguous :
    ∀ (a : I32) (b : I32) (o₁ : I32) (o₂ : I32),
      max_spec a b o₁ → max_spec a b o₂ → o₁ = o₂ := by
  intro a b o₁ o₂ h₁ h₂
  rw [max_spec_iff] at h₁ h₂
  obtain ⟨ha₁, hb₁, rfl | rfl⟩ := h₁
  all_goals obtain ⟨ha₂, hb₂, rfl | rfl⟩ := h₂
  all_goals apply IScalar.eq_of_val_eq; omega

theorem max.impl_correct (a b : I32) (h : max_pre a b) :
    ClampDemo.spec.max a b ⦃ r => max_spec a b r ⦄ := by
  unfold ClampDemo.spec.max ClampDemo.solution.max
  simp only [max_spec_iff]
  split <;> step* <;> simp_all [IScalar.le_equiv] <;> omega

end ClampDemo.Proofs
