/-  VecMem.lean — facts about `&mut Vec<i32>` and the slice borrowed from it that the
    generated `MirProof.lean` does not have: the borrow itself, its bounds checks, and
    that writing an element keeps the slice a valid reference. -/
import SortProg.MirProof

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Djinn.Mir

namespace SortProg.Proofs

noncomputable section

abbrev I : MirTy := .int .i32 true

theorem sizeOf_I : Djinn.Mir.sizeOf I = 4 := rfl
theorem layout_I : layoutOfTyV2 I = some ⟨4, 2⟩ := rfl

/-- The slice `(p, n)` is a valid `&mut [i32]` in `m`. -/
abbrev SliceOk (m : MemoryState) (p : PtrVal) (n : UInt64) : Prop :=
  refValidInMem m .mut (.slice I) (.slicePtr p n) = .ok ()

theorem sliceOk_iff {m p n} : SliceOk m p n ↔ ∃ v, sliceFromRawPartsCheck m true 4 2 p n = .ok v := by
  have h := V2Memory.Internal.refValidInMem_slice_int_eq m .mut .i32 true p n
  unfold SliceOk
  rw [h]
  change (match sliceFromRawPartsCheck m true 4 2 p n with
    | .error k => Except.error k | .ok _ => .ok ()) = .ok () ↔ _
  cases sliceFromRawPartsCheck m true 4 2 p n <;> simp

theorem allInit_append {xs ys : List AllocByte} : isSliceAllInit (xs ++ ys) = (isSliceAllInit xs && isSliceAllInit ys) := by
  induction xs with
  | nil => simp [isSliceAllInit]
  | cons x xs ih => cases x with
    | uninit => rfl
    | init b q => exact ih

theorem allInit_iff {xs : List AllocByte} : isSliceAllInit xs = true ↔ ∀ x ∈ xs, x ≠ .uninit := by
  induction xs with
  | nil => simp [isSliceAllInit]
  | cons x xs ih => cases x with
    | uninit => simp [isSliceAllInit]
    | init b q =>
      rw [show isSliceAllInit (.init b q :: xs) = isSliceAllInit xs from rfl, ih]
      simp

theorem encode_init {sv : ScalarVal} {bs} (h : encodeValV2 profileV2TargetEndian I (.scalar sv) = .ok bs) :
    ∀ x ∈ bs, x ≠ .uninit := by
  have h' : (if (!checkValV2 (.scalar sv) I) = true then Except.error FaultKind.unsupported
      else encodeVal profileV2TargetEndian I (.scalar sv)) = .ok bs := h
  split at h'
  · cases h'
  unfold encodeVal at h'
  split at h'
  · cases h'
  cases h'
  simp

/-- `SliceOk`, spelled out for a slice with an allocation. -/
theorem sliceOk_some {m : MemoryState} {p : PtrVal} {n : UInt64} {aid : AllocId} (hp : p.allocId = some aid) :
    SliceOk m p n ↔ (n.toNat * 4).blt isizeMaxBytes = true ∧ ∃ a, findAllocation aid m.allocations = some a ∧
      a.live = true ∧ isInBounds a p.offsetBytes.toNat (n.toNat * 4) = true ∧ isAligned a p.offsetBytes.toNat 2 = true ∧
      (Nat.blt 0 (n.toNat * 4) = true → a.mutability.beq .mut = true) ∧
      isSliceAllInit ((a.bytes.drop p.offsetBytes.toNat).take (n.toNat * 4)) = true := by
  rw [sliceOk_iff]
  unfold sliceFromRawPartsCheck sliceRefRawCheck
  dsimp only
  rw [hp]
  dsimp only
  cases (n.toNat * 4).blt isizeMaxBytes
  · simp
  cases findAllocation aid m.allocations with
  | none => simp
  | some a =>
    dsimp only
    cases h1 : a.live <;> cases h2 : isInBounds a p.offsetBytes.toNat (n.toNat * 4) <;> cases h3 : isAligned a p.offsetBytes.toNat 2 <;>
      cases h4 : Nat.blt 0 (n.toNat * 4) <;> cases h5 : a.mutability.beq .mut <;>
      cases h : isSliceAllInit ((a.bytes.drop p.offsetBytes.toNat).take (n.toNat * 4)) <;> simp [h, h1, h2, h3, h5]

theorem sliceOk_none {m m' : MemoryState} {p : PtrVal} {n : UInt64} (hp : p.allocId = none) (h : SliceOk m p n) : SliceOk m' p n := by
  rw [sliceOk_iff] at h ⊢
  unfold sliceFromRawPartsCheck sliceRefRawCheck at h ⊢
  rw [hp] at h ⊢
  exact h

theorem find_replace {aid : AllocId} {xs : List Allocation} {a a' : Allocation} (h : findAllocation aid xs = some a)
    (ha : a'.allocId = aid) : findAllocation aid (replaceAllocation a' xs) = some a' := by
  subst ha
  exact Anneal.MirSymExec.V2.findAllocation_replaceAllocation_same xs a a' h

/-- Writing an `i32` anywhere keeps the slice valid. -/
theorem SliceOk.store {m m' : MemoryState} {p : PtrVal} {n : UInt64} {pl : MemPlace} {sv : ScalarVal}
    (h : SliceOk m p n) (hs : storeIndirectV2 m I pl (.scalar sv) = .ok m') : SliceOk m' p n := by
  cases hp : p.allocId with
  | none => exact sliceOk_none hp h
  | some aid =>
  rw [sliceOk_some hp] at h ⊢
  unfold storeIndirectV2 at hs
  rw [layout_I] at hs
  dsimp only at hs
  cases henc : encodeValV2 profileV2TargetEndian I (.scalar sv) with
  | error k => rw [henc] at hs; cases hs
  | ok bs =>
  rw [henc] at hs
  have hin := encode_init henc
  obtain ⟨b, hfb, -, hcase⟩ := Anneal.MirSymExec.V2.writeBytes_inv hs
  rcases hcase with ⟨-, rfl⟩ | ⟨-, -, hbd, hmut, rfl⟩
  · exact h
  have hid : b.allocId = pl.allocId := findAllocation_allocId_eq hfb
  have hle : pl.offset + bs.length ≤ b.bytes.length := Nat.le_of_ble_eq_true hbd
  obtain ⟨h0, a, hf, h1, h2, h3, h4, h5⟩ := h
  refine ⟨h0, ?_⟩
  by_cases he : aid = pl.allocId
  · subst he
    cases hfb.symm.trans hf
    have hlen : (b.bytes.take pl.offset ++ bs ++ b.bytes.drop (pl.offset + bs.length)).length = b.bytes.length := by
      simp only [List.length_append, List.length_take, List.length_drop]; omega
    refine ⟨_, find_replace hfb hid, h1, ?_, h3, h4, ?_⟩
    · unfold isInBounds at h2 ⊢; rw [hlen]; exact h2
    rw [allInit_iff] at h5 ⊢
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    simp only [List.length_take, List.length_drop, hlen] at hi
    rw [List.getElem_take, List.getElem_drop]
    have old : ∀ (hj : p.offsetBytes.toNat + i < b.bytes.length), b.bytes[p.offsetBytes.toNat + i] ≠ .uninit := fun hj =>
      h5 _ (List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp⟩)
    by_cases ho : p.offsetBytes.toNat + i < pl.offset
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega), List.getElem_take]
      exact old _
    · by_cases ho2 : p.offsetBytes.toNat + i < pl.offset + bs.length
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
        exact hin _ (List.getElem_mem _)
      · rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
        have e : pl.offset + bs.length + (p.offsetBytes.toNat + i - (b.bytes.take pl.offset ++ bs).length) = p.offsetBytes.toNat + i := by
          simp only [List.length_append, List.length_take]; omega
        simp only [e]
        exact old _
  · refine ⟨a, ?_, h1, h2, h3, h4, h5⟩
    exact (Anneal.MirSymExec.V2.findAllocation_replaceAllocation_ne aid _ (by simpa [hid] using fun h => he h.symm) m.allocations).trans hf

/-- The place whose length a bounds check of `x[i]` reads, for `x : &mut [i32]`. -/
theorem fake_rv {ls : List MirTy} {l : List LocalSlot} {m : MemoryState} {k : LocalId} {p : PtrVal} {n : UInt64} {vt}
    (hT : Trusted.MirSemantics.getElem? ls k = some (.ref .mut (.slice I)))
    (hS : Trusted.MirSemantics.getElem? l k = some (.immediate (some (.slicePtr p n)))) (h : SliceOk m p n) :
    evalRvalueV2 ls l m (.rawPtr .shared (.slice I)) (.fakeAddressOf ⟨k, [.deref]⟩) vt = .ok (.slicePtr p n, l, m) := by
  unfold evalRvalueV2 evalFakeAddressOfRvalueV2
  dsimp only
  rw [hT, hS]
  dsimp only
  rw [show refValidInMemWithVTables vt m .mut (.slice I) (.slicePtr p n) = .ok () from h]
  rfl

end

end SortProg.Proofs
