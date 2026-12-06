/-  Proofs.lean — the implementer's file. Written once by `cargo djinn
    translate`, never overwritten. Replace every `sorry`; add any helper
    lemmas you need (loop invariants, bridging lemmas) in this file. -/
import Aeneas
import MacroDemo.Spec
import MacroDemo.Vocab
import MacroDemo.Code.Funs

open Aeneas Std Result
open MacroDemo.Spec
open Djinn.Vocab

set_option maxHeartbeats 1000000

namespace MacroDemo.Proofs

/-! ## clamp_u8 -/

theorem clamp_u8.unambiguous :
    ∀ (x : U8) (lo : U8) (hi : U8) («o₁» : U8) («o₂» : U8),
      clamp_u8_spec x lo hi «o₁» → clamp_u8_spec x lo hi «o₂» → o₁ = o₂ := by
  intro x lo hi o₁ o₂ h₁ h₂
  by_cases hl : (x.val : ℤ) < (lo.val : ℤ)
  · rw [h₁.2.2.1 hl, h₂.2.2.1 hl]
  by_cases hh : (x.val : ℤ) > (hi.val : ℤ)
  · rw [h₁.2.2.2.1 hh, h₂.2.2.2.1 hh]
  rw [h₁.2.2.2.2 ⟨by omega, by omega⟩, h₂.2.2.2.2 ⟨by omega, by omega⟩]

theorem clamp_u8.impl_correct :
    ∀ (x : U8) (lo : U8) (hi : U8), clamp_u8_pre x lo hi →
      MacroDemo.spec.clamp_u8 x lo hi ⦃ r => clamp_u8_spec x lo hi r ⦄ := by
  intro x lo hi h
  unfold MacroDemo.spec.clamp_u8 MacroDemo.solution.clamp_u8
  simp only [clamp_u8_pre] at h
  split <;> (try split) <;> step* <;>
    simp_all [clamp_u8_spec, clamp_u8_pre, UScalar.lt_equiv] <;> omega

/-! ## clamp_i64 -/

theorem clamp_i64.unambiguous :
    ∀ (x : I64) (lo : I64) (hi : I64) («o₁» : I64) («o₂» : I64),
      clamp_i64_spec x lo hi «o₁» → clamp_i64_spec x lo hi «o₂» → o₁ = o₂ := by
  intro x lo hi o₁ o₂ h₁ h₂
  by_cases hl : (x.val : ℤ) < (lo.val : ℤ)
  · rw [h₁.2.2.1 hl, h₂.2.2.1 hl]
  by_cases hh : (x.val : ℤ) > (hi.val : ℤ)
  · rw [h₁.2.2.2.1 hh, h₂.2.2.2.1 hh]
  rw [h₁.2.2.2.2 ⟨by omega, by omega⟩, h₂.2.2.2.2 ⟨by omega, by omega⟩]

theorem clamp_i64.impl_correct :
    ∀ (x : I64) (lo : I64) (hi : I64), clamp_i64_pre x lo hi →
      MacroDemo.spec.clamp_i64 x lo hi ⦃ r => clamp_i64_spec x lo hi r ⦄ := by
  intro x lo hi h
  unfold MacroDemo.spec.clamp_i64 MacroDemo.solution.clamp_i64
  simp only [clamp_i64_pre] at h
  split <;> (try split) <;> step* <;>
    simp_all [clamp_i64_spec, clamp_i64_pre, IScalar.lt_equiv] <;> omega

/-! ## clamp_i16 -/

theorem clamp_i16.unambiguous :
    ∀ (x : I16) (lo : I16) (hi : I16) («o₁» : I16) («o₂» : I16),
      clamp_i16_spec x lo hi «o₁» → clamp_i16_spec x lo hi «o₂» → o₁ = o₂ := by
  intro x lo hi o₁ o₂ h₁ h₂
  by_cases hl : (x.val : ℤ) < (lo.val : ℤ)
  · rw [h₁.2.2.1 hl, h₂.2.2.1 hl]
  by_cases hh : (x.val : ℤ) > (hi.val : ℤ)
  · rw [h₁.2.2.2.1 hh, h₂.2.2.2.1 hh]
  rw [h₁.2.2.2.2 ⟨by omega, by omega⟩, h₂.2.2.2.2 ⟨by omega, by omega⟩]

theorem clamp_i16.impl_correct :
    ∀ (x : I16) (lo : I16) (hi : I16), clamp_i16_pre x lo hi →
      MacroDemo.extra.clamp_i16 x lo hi ⦃ r => clamp_i16_spec x lo hi r ⦄ := by
  intro x lo hi h
  unfold MacroDemo.extra.clamp_i16 MacroDemo.solution.clamp_i16
  simp only [clamp_i16_pre] at h
  split <;> (try split) <;> step* <;>
    simp_all [clamp_i16_spec, clamp_i16_pre, IScalar.lt_equiv] <;> omega

/-! ## clamp_u32 -/

theorem clamp_u32.unambiguous :
    ∀ (x : U32) (lo : U32) (hi : U32) («o₁» : U32) («o₂» : U32),
      clamp_u32_spec x lo hi «o₁» → clamp_u32_spec x lo hi «o₂» → o₁ = o₂ := by
  intro x lo hi o₁ o₂ h₁ h₂
  by_cases hl : (x.val : ℤ) < (lo.val : ℤ)
  · rw [h₁.2.2.1 hl, h₂.2.2.1 hl]
  by_cases hh : (x.val : ℤ) > (hi.val : ℤ)
  · rw [h₁.2.2.2.1 hh, h₂.2.2.2.1 hh]
  rw [h₁.2.2.2.2 ⟨by omega, by omega⟩, h₂.2.2.2.2 ⟨by omega, by omega⟩]

theorem clamp_u32.impl_correct :
    ∀ (x : U32) (lo : U32) (hi : U32), clamp_u32_pre x lo hi →
      MacroDemo.spec.clamp_u32 x lo hi ⦃ r => clamp_u32_spec x lo hi r ⦄ := by
  intro x lo hi h
  unfold MacroDemo.spec.clamp_u32 MacroDemo.solution.clamp_u32
  simp only [clamp_u32_pre] at h
  split <;> (try split) <;> step* <;>
    simp_all [clamp_u32_spec, clamp_u32_pre, UScalar.lt_equiv] <;> omega

/-! ## clamp_u16 -/

theorem clamp_u16.unambiguous :
    ∀ (x : U16) (lo : U16) (hi : U16) («o₁» : U16) («o₂» : U16),
      clamp_u16_spec x lo hi «o₁» → clamp_u16_spec x lo hi «o₂» → o₁ = o₂ := by
  intro x lo hi o₁ o₂ h₁ h₂
  by_cases hl : (x.val : ℤ) < (lo.val : ℤ)
  · rw [h₁.2.2.1 hl, h₂.2.2.1 hl]
  by_cases hh : (x.val : ℤ) > (hi.val : ℤ)
  · rw [h₁.2.2.2.1 hh, h₂.2.2.2.1 hh]
  rw [h₁.2.2.2.2 ⟨by omega, by omega⟩, h₂.2.2.2.2 ⟨by omega, by omega⟩]

theorem clamp_u16.impl_correct :
    ∀ (x : U16) (lo : U16) (hi : U16), clamp_u16_pre x lo hi →
      MacroDemo.spec.clamp_u16 x lo hi ⦃ r => clamp_u16_spec x lo hi r ⦄ := by
  intro x lo hi h
  unfold MacroDemo.spec.clamp_u16 MacroDemo.solution.clamp_u16
  simp only [clamp_u16_pre] at h
  split <;> (try split) <;> step* <;>
    simp_all [clamp_u16_spec, clamp_u16_pre, UScalar.lt_equiv] <;> omega

/-! ## clamp_mid -/

theorem clamp_mid.unambiguous :
    ∀ (x : I32) (lo : I32) (hi : I32) («o₁» : I32) («o₂» : I32),
      clamp_mid_spec x lo hi «o₁» → clamp_mid_spec x lo hi «o₂» → o₁ = o₂ := by
  intro x lo hi o₁ o₂ h₁ h₂
  by_cases hl : (x.val : ℤ) < (lo.val : ℤ)
  · rw [h₁.2.2.2.2.1 hl, h₂.2.2.2.2.1 hl]
  by_cases hh : (x.val : ℤ) > (hi.val : ℤ)
  · rw [h₁.2.2.2.2.2.1 hh, h₂.2.2.2.2.2.1 hh]
  rw [h₁.2.2.2.2.2.2 ⟨by omega, by omega⟩, h₂.2.2.2.2.2.2 ⟨by omega, by omega⟩]

theorem clamp_mid.impl_correct :
    ∀ (x : I32) (lo : I32) (hi : I32), clamp_mid_pre x lo hi →
      MacroDemo.spec.clamp_mid x lo hi ⦃ r => clamp_mid_spec x lo hi r ⦄ := by
  intro x lo hi h
  unfold MacroDemo.spec.clamp_mid MacroDemo.solution.clamp_mid
  simp only [clamp_mid_pre] at h
  split <;> (try split) <;> step* <;>
    simp_all [clamp_mid_spec, clamp_mid_pre, IScalar.lt_equiv] <;> omega

/-! ## clamp_nested -/

theorem clamp_nested.unambiguous :
    ∀ (x : I32) (lo : I32) (hi : I32) («o₁» : I32) («o₂» : I32),
      clamp_nested_spec x lo hi «o₁» → clamp_nested_spec x lo hi «o₂» → o₁ = o₂ := by
  intro x lo hi o₁ o₂ h₁ h₂
  by_cases hl : (x.val : ℤ) < (lo.val : ℤ)
  · rw [h₁.2.2.2.1 hl, h₂.2.2.2.1 hl]
  by_cases hh : (x.val : ℤ) > (hi.val : ℤ)
  · rw [h₁.2.2.2.2.1 hh, h₂.2.2.2.2.1 hh]
  rw [h₁.2.2.2.2.2 ⟨by omega, by omega⟩, h₂.2.2.2.2.2 ⟨by omega, by omega⟩]

theorem clamp_nested.impl_correct :
    ∀ (x : I32) (lo : I32) (hi : I32), clamp_nested_pre x lo hi →
      MacroDemo.spec.clamp_nested x lo hi ⦃ r => clamp_nested_spec x lo hi r ⦄ := by
  intro x lo hi h
  -- the precondition, written with the `larger!` macro, says `lo ≤ hi`
  have hb : (if lo.val ≥ hi.val then lo else hi) = hi := h
  have hle : lo.val ≤ hi.val := by
    by_cases c : lo.val ≥ hi.val
    · rw [if_pos c] at hb
      rw [hb]
    · omega
  unfold MacroDemo.spec.clamp_nested MacroDemo.solution.clamp_nested
  simp only [clamp_nested_pre] at h
  split <;> (try split) <;> step* <;>
    simp_all [clamp_nested_spec, clamp_nested_pre, IScalar.lt_equiv] <;> omega

/-! ## in_band -/

theorem in_band.unambiguous :
    ∀ (x : U8) («o₁» : Bool) («o₂» : Bool),
      in_band_spec x «o₁» → in_band_spec x «o₂» → o₁ = o₂ := by
  intro x o₁ o₂ h₁ h₂
  have h := h₁.2.trans h₂.2.symm
  cases o₁ <;> cases o₂ <;> simp_all

theorem in_band.wf :
    ∀ (x : U8) (b : Bool),
      in_band_spec x b →
      (clamp_u8_pre x 10#u8 20#u8) := by
  intro x b _
  simp [clamp_u8_pre]

theorem in_band.impl_correct :
    ∀ (x : U8), in_band_pre x →
      MacroDemo.spec.in_band x ⦃ b => in_band_spec x b ⦄ := by
  intro x _
  unfold MacroDemo.spec.in_band MacroDemo.solution.in_band
  split <;> step* <;>
    simp_all [in_band_spec, in_band_pre, clamp_u8_spec, clamp_u8_pre, UScalar.le_equiv]

/-! ## larger_of -/

theorem larger_of.unambiguous :
    ∀ (a : I32) (b : I32) («o₁» : I32) («o₂» : I32),
      larger_of_spec a b «o₁» → larger_of_spec a b «o₂» → o₁ = o₂ := by
  intro a b o₁ o₂ h₁ h₂
  rw [h₁.2, h₂.2]

theorem larger_of.impl_correct :
    ∀ (a : I32) (b : I32), larger_of_pre a b →
      MacroDemo.spec.larger_of a b ⦃ r => larger_of_spec a b r ⦄ := by
  intro a b _
  unfold MacroDemo.spec.larger_of MacroDemo.solution.larger_of
  split <;> step* <;> simp_all [larger_of_spec, larger_of_pre, IScalar.le_equiv] <;>
    split <;> first | rfl | omega

/-! ## echo -/

theorem echo.unambiguous :
    ∀ (k : U32) («o₁» : U32) («o₂» : U32),
      echo_spec k «o₁» → echo_spec k «o₂» → o₁ = o₂ := by
  intro k o₁ o₂ h₁ h₂
  obtain ⟨_, a, ha, hra⟩ := h₁
  obtain ⟨_, b, hb, hrb⟩ := h₂
  rw [hra, hrb, ha, hb]

theorem echo.impl_correct :
    ∀ (k : U32), echo_pre k →
      MacroDemo.spec.echo k ⦃ r => echo_spec k r ⦄ := by
  intro k _
  unfold MacroDemo.spec.echo MacroDemo.solution.echo
  step*
  simp [echo_spec, echo_pre]

end MacroDemo.Proofs
