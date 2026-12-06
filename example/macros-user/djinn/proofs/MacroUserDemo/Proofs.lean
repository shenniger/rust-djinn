/-  Proofs.lean — the implementer's file. Written once by `cargo djinn
    translate`, never overwritten. Replace every `sorry`; add any helper
    lemmas you need (loop invariants, bridging lemmas) in this file. -/
import Aeneas
import MacroUserDemo.Spec
import MacroUserDemo.Vocab
import MacroUserDemo.Code.Funs

open Aeneas Std Result
open MacroUserDemo.Spec
open Djinn.Vocab

set_option maxHeartbeats 1000000

namespace MacroUserDemo.Proofs

/-! ## band (over `macrodemo::clamp_u8`, which a macro generated there) -/

theorem band.unambiguous :
    ∀ (x : U8) («o₁» : U8) («o₂» : U8),
      band_spec x «o₁» → band_spec x «o₂» → o₁ = o₂ := by
  intro x o₁ o₂ h₁ h₂
  obtain ⟨_, _, _, _, _, hl₁, hh₁, hm₁⟩ := h₁
  obtain ⟨_, _, _, _, _, hl₂, hh₂, hm₂⟩ := h₂
  have e10 : ((10#u8).val : ℤ) = 10 := by simp
  have e20 : ((20#u8).val : ℤ) = 20 := by simp
  rw [e10] at hl₁ hl₂ hm₁ hm₂
  rw [e20] at hh₁ hh₂ hm₁ hm₂
  by_cases hl : (x.val : ℤ) < 10
  · rw [hl₁ hl, hl₂ hl]
  by_cases hh : (x.val : ℤ) > 20
  · rw [hh₁ hh, hh₂ hh]
  rw [hm₁ ⟨by omega, by omega⟩, hm₂ ⟨by omega, by omega⟩]

theorem band.wf :
    ∀ (x : U8) (r : U8),
      band_spec x r →
      (macrodemo.clamp_u8_pre x 10#u8 20#u8) := by
  intro x r h
  exact h.2.2.2.1

theorem band.impl_correct :
    ∀ (x : U8), band_pre x →
      MacroUserDemo.spec.band x ⦃ r => band_spec x r ⦄ := by
  intro x _
  unfold MacroUserDemo.spec.band MacroUserDemo.solution.band
  split <;> (try split) <;> step* <;>
    simp_all [band_spec, band_pre, macrodemo.clamp_u8_spec, macrodemo.clamp_u8_pre, UScalar.lt_equiv] <;> omega

/-! ## clamp_u64 (generated here by `macrodemo::clamp_for!`) -/

theorem clamp_u64.unambiguous :
    ∀ (x : U64) (lo : U64) (hi : U64) («o₁» : U64) («o₂» : U64),
      clamp_u64_spec x lo hi «o₁» → clamp_u64_spec x lo hi «o₂» → o₁ = o₂ := by
  intro x lo hi o₁ o₂ h₁ h₂
  by_cases hl : (x.val : ℤ) < (lo.val : ℤ)
  · rw [h₁.2.2.1 hl, h₂.2.2.1 hl]
  by_cases hh : (x.val : ℤ) > (hi.val : ℤ)
  · rw [h₁.2.2.2.1 hh, h₂.2.2.2.1 hh]
  rw [h₁.2.2.2.2 ⟨by omega, by omega⟩, h₂.2.2.2.2 ⟨by omega, by omega⟩]

theorem clamp_u64.impl_correct :
    ∀ (x : U64) (lo : U64) (hi : U64), clamp_u64_pre x lo hi →
      MacroUserDemo.spec.clamp_u64 x lo hi ⦃ r => clamp_u64_spec x lo hi r ⦄ := by
  intro x lo hi h
  unfold MacroUserDemo.spec.clamp_u64 MacroUserDemo.solution.clamp_u64
  simp only [clamp_u64_pre] at h
  split <;> (try split) <;> step* <;>
    simp_all [clamp_u64_spec, clamp_u64_pre, UScalar.lt_equiv] <;> omega

/-! ## obligations added by a later `translate` (specification changed) -/

theorem narrow.wf :
    ∀ (x : I16) (r : I16),
      narrow_spec x r →
      (macrodemo.clamp_i16_pre x 0#i16 5#i16) := by
  intro x r h
  exact h.2.1

end MacroUserDemo.Proofs
