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

/-! ## clamp -/

theorem clamp.unambiguous :
    ∀ (x : I32) (lo : I32) (hi : I32) («o₁» : I32) («o₂» : I32),
      clamp_spec x lo hi «o₁» → clamp_spec x lo hi «o₂» → o₁ = o₂ := by
  intro x lo hi o₁ o₂ h₁ h₂
  obtain ⟨_, _, hl₁, hh₁, hm₁⟩ := h₁
  obtain ⟨_, _, hl₂, hh₂, hm₂⟩ := h₂
  by_cases hl : x.val < lo.val
  · exact (hl₁ hl).trans (hl₂ hl).symm
  by_cases hh : x.val > hi.val
  · exact (hh₁ hh).trans (hh₂ hh).symm
  exact (hm₁ (by omega)).trans (hm₂ (by omega)).symm

/-! ## scale_down -/

theorem scale_down.unambiguous :
    ∀ (x : U32) (d : U32) («o₁» : U32) («o₂» : U32),
      scale_down_spec x d «o₁» → scale_down_spec x d «o₂» → o₁ = o₂ := by
  intro x d o₁ o₂ h₁ h₂
  apply UScalar.eq_of_val_eq
  have h₁ := h₁.2
  have h₂ := h₂.2
  omega

theorem scale_down.wf :
    ∀ (x : U32) (d : U32) (r : U32),
      scale_down_spec x d r →
      ((d.val : ℤ) ≠ 0) := by
  intro x d r h
  have := h.1.1
  omega

theorem clamp.impl_correct (x lo hi : I32) (h : clamp_pre x lo hi) :
    CheckedCall.spec.clamp x lo hi ⦃ r => clamp_spec x lo hi r ⦄ := by
  unfold CheckedCall.spec.clamp CheckedCall.solution.clamp
  simp only [clamp_pre] at h
  split <;> (try split) <;> step* <;>
    simp_all [clamp_spec, clamp_pre, IScalar.lt_equiv] <;> omega

theorem scale_down.impl_correct (x d : U32) (h : scale_down_pre x d) :
    CheckedCall.spec.scale_down x d ⦃ r => scale_down_spec x d r ⦄ := by
  unfold CheckedCall.spec.scale_down CheckedCall.solution.scale_down
  obtain ⟨h0, h1⟩ := h
  step*
  refine ⟨⟨h0, h1⟩, ?_⟩
  simp_all [Int.natCast_ediv]

end CheckedCall.Proofs
