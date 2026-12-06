/-  Proofs.lean — the implementer's file. Written once by `cargo djinn
    translate`, never overwritten. Replace every `sorry`; add any helper
    lemmas you need (loop invariants, bridging lemmas) in this file. -/
import Aeneas
import CheckedCall.Spec
import CheckedCall.Vocab
import CheckedCall.Code.Funs

open Aeneas Std Result
open CheckedCall.Spec
open Djinn.Vocab

set_option maxHeartbeats 1000000

namespace CheckedCall.Proofs

/-! ## the relations, unfolded -/

theorem clamp_pre_iff (x lo hi : I32) : clamp_pre x lo hi ↔ lo.val ≤ hi.val := by
  simp [clamp_pre, djinn_leaves]

theorem clamp_spec_iff (x lo hi r : I32) :
    clamp_spec x lo hi r ↔
      lo.val ≤ hi.val ∧ (lo.val ≤ r.val ∧ r.val ≤ hi.val) ∧ (x.val < lo.val → r = lo) ∧
      (x.val > hi.val → r = hi) ∧ ((lo.val ≤ x.val ∧ x.val ≤ hi.val) → r = x) := by
  simp only [clamp_spec, clamp_pre_iff]
  simp [djinn_leaves, IScalar.eq_equiv]
  by_cases h1 : lo.val ≤ r.val <;> by_cases h2 : lo.val ≤ x.val <;> simp [h1, h2]
  all_goals (intros; rcases (show hi.val < x.val ∨ x.val ≤ hi.val by omega) with hx | hx <;> first | simp [hx, _root_.not_le.mpr hx] | simp [hx, _root_.not_lt.mpr hx])

theorem scale_down_pre_iff (x d : U32) : scale_down_pre x d ↔ 0 < d.val ∧ d.val ≤ 1024 := by
  simp [scale_down_pre, djinn_leaves]

theorem scale_down_spec_iff (x d r : U32) :
    scale_down_spec x d r ↔ (0 < d.val ∧ d.val ≤ 1024) ∧ (r.val : ℤ) = (x.val : ℤ) / (d.val : ℤ) := by
  simp only [scale_down_spec, scale_down_pre_iff]
  simp [djinn_leaves]
  by_cases hd : d.val = 0 <;> simp [hd]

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
    CheckedCall.spec.clamp x lo hi ⦃ r => clamp_spec x lo hi r ⦄ := by
  unfold CheckedCall.spec.clamp CheckedCall.solution.clamp
  rw [clamp_pre_iff] at h
  simp only [clamp_spec_iff]
  split <;> (try split) <;> step* <;> simp_all [IScalar.lt_equiv] <;> omega

/-! ## scale_down -/

theorem scale_down.unambiguous :
    ∀ (x : U32) (d : U32) (o₁ : U32) (o₂ : U32),
      scale_down_spec x d o₁ → scale_down_spec x d o₂ → o₁ = o₂ := by
  intro x d o₁ o₂ h₁ h₂
  rw [scale_down_spec_iff] at h₁ h₂
  apply UScalar.eq_of_val_eq
  omega

theorem scale_down.wf :
    ∀ (x : U32) (d : U32) (r : U32),
      scale_down_spec x d r →
      ∃ r_, (CheckedCall.spec.djinn_leaf_scale_down_2 x d r) = ok r_ := by
  intro x d r h
  rw [scale_down_spec_iff] at h
  have hd : d.val ≠ 0 := by omega
  simp [djinn_leaves, hd]

theorem scale_down.impl_correct (x d : U32) (h : scale_down_pre x d) :
    CheckedCall.spec.scale_down x d ⦃ r => scale_down_spec x d r ⦄ := by
  unfold CheckedCall.spec.scale_down CheckedCall.solution.scale_down
  rw [scale_down_pre_iff] at h
  simp only [scale_down_spec_iff]
  step*
  first
    | exact ⟨h, by simp_all [Int.natCast_ediv]⟩
    | exact ⟨h.1, h.2, by simp_all [Int.natCast_ediv]⟩
    | (constructor <;> simp_all [Int.natCast_ediv] <;> omega)

end CheckedCall.Proofs
