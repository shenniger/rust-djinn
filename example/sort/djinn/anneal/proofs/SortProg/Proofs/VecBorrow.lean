/-  VecBorrow.lean — `&mut **v` of a `v : &mut Vec<i32>`: the slice it gives is valid, and
    its elements are not where the `Vec` itself is stored. -/
import SortProg.Proofs.VecMem

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Djinn.Mir

namespace SortProg.Proofs

noncomputable section

/-- What a valid `&mut Vec<i32>` says of the buffer: it is not where the `Vec` itself is, and it is valid. -/
theorem vec_ref {m : MemoryState} {r : PtrVal} {aid : AllocId} {p : PtrVal} {cap n : UInt64} (hr : r.allocId = some aid)
    (h : refValidInMem m .mut (.vec I) (.ptr r) = .ok ())
    (hl : loadIndirectV2 m (.vec I) ⟨aid, r.offsetBytes.toNat⟩ = .ok (some (.vec p cap n))) :
    p.allocId ≠ some aid ∧ ownedHeapBufValidInMem m true I p cap n = .ok () ∧ cap.toNat < isizeMaxBytes := by
  have hL : layoutOfTyV2 (.vec I) = some ⟨24, 3⟩ := rfl
  rw [V2Memory.Internal.refValidInMem_ptr_eq m .mut (.vec I) r rfl] at h
  unfold V2Memory.Internal.refPtrBody at h
  unfold loadIndirectV2 readBytes at hl
  rw [hL] at h hl
  rw [hr] at h
  dsimp only at h hl
  split at h
  · cases h
  cases hf : findAllocation aid m.allocations with
  | none => rw [hf] at h; cases h
  | some a =>
  rw [hf] at h hl
  dsimp only at h hl
  split at h
  · cases h
  rename_i hacc
  rw [ite_eq_right (by decide), ite_eq_right hacc] at hl
  split at h
  · cases h
  rw [ite_eq_right (by decide)] at h
  dsimp only at h hl
  rw [hl] at h
  dsimp only at h
  have h' : (match (if (!cap.toNat.blt isizeMaxBytes) = true then Except.error FaultKind.undefined
      else recEnterBufV2 m true (recOwnedValidAtV2 m true (m.allocations.length + 1)) [aid] I p cap n) with
      | .ok _ => Except.ok ()
      | .error k => Except.error k) = .ok () := h
  split at h'
  · rename_i vis hv
    split at hv
    · cases hv
    rename_i hcap
    unfold recEnterBufV2 at hv
    dsimp only at hv
    refine ⟨?_, ?_, ?_⟩
    · intro hp
      rw [hp] at hv
      dsimp only at hv
      rw [show allocIdListContains aid [aid] = true by
        change (Nat.beq aid aid || false) = true
        simp] at hv
      cases hv
    · split at hv
      · cases hv
      split at hv
      · cases hv
      · assumption
    · have : cap.toNat.blt isizeMaxBytes = true := by simpa using hcap
      exact Nat.le_of_ble_eq_true this
  · cases h'

theorem slice_of_heapBuf {m : MemoryState} {p : PtrVal} {cap n : UInt64}
    (h : ownedHeapBufValidInMem m true I p cap n = .ok ()) : SliceOk m p n := by
  have h : heapBufValidInMem m true I p cap n = .ok () := by
    unfold ownedHeapBufValidInMem at h
    cases hb : heapBufValidInMem m true I p cap n with
    | error k => rw [hb] at h; cases h
    | ok u => rfl
  unfold heapBufValidInMem at h
  rw [layout_I] at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i hn
  have hn : n.toNat ≤ cap.toNat := by
    have : n.toNat.ble cap.toNat = true := by simpa using (show Nat.beq 4 0 = false → n.toNat.ble cap.toNat = true by simpa using hn) rfl
    exact Nat.le_of_ble_eq_true this
  split at h
  · cases h
  rename_i hc
  have hc : cap.toNat * 4 < isizeMaxBytes := by
    have : (cap.toNat * 4).blt isizeMaxBytes = true := by simpa using hc
    exact Nat.le_of_ble_eq_true this
  rw [ite_eq_right (by decide)] at h
  split at h
  · rename_i h0
    have h0 : n.toNat = 0 := by have := Nat.eq_of_beq_eq_true h0; omega
    obtain ⟨o, ho⟩ := sliceRefRawCheck_of_zeroCap (isMut := true) (elemSize := 4) (len := n) (by omega) h
    rw [sliceOk_iff]
    unfold sliceFromRawPartsCheck
    dsimp only
    rw [ho, h0]
    cases o with
    | none => exact ⟨_, rfl⟩
    | some a => exact ⟨.slicePtr p n, by simp [isSliceAllInit]⟩
  cases hp : p.allocId with
  | none => rw [hp] at h; cases h
  | some aid =>
  rw [hp] at h
  dsimp only at h
  cases hf : findAllocation aid m.allocations with
  | none => rw [hf] at h; cases h
  | some a =>
  rw [hf] at h
  dsimp only at h
  split at h
  · cases h
  rename_i h1
  split at h
  · cases h
  rename_i h2
  rw [ite_eq_left (by rfl)] at h
  split at h
  · cases h
  rename_i h3
  simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false, Bool.true_and] at h1 h2 h3
  refine (sliceOk_some hp).2 ⟨Nat.ble_eq.mpr (by omega), a, hf, h1.1.1, ?_, h1.2, fun _ => h2, h3⟩
  have := Nat.le_of_ble_eq_true h1.1.2
  exact Nat.ble_eq.mpr (by omega)

theorem derefMut_ok {m : MemoryState} {r : PtrVal} {aid : AllocId} {p : PtrVal} {cap n : UInt64} (hr : r.allocId = some aid)
    (h : refValidInMem m .mut (.vec I) (.ptr r) = .ok ())
    (hl : loadIndirectV2 m (.vec I) ⟨aid, r.offsetBytes.toNat⟩ = .ok (some (.vec p cap n))) :
    execCoreCallOpWithMemOutcome m .vecDerefMut [(.ref .mut (.vec I), .ptr r)] (.ref .mut (.slice I)) = .ok (.slicePtr p n) m := by
  obtain ⟨-, h1, h2⟩ := vec_ref hr h hl
  have h3 := slice_of_heapBuf h1
  have hv : evalVecDeref m .mut I r = .ok (.slicePtr p n) := by
    unfold evalVecDeref readVecFromRef
    dsimp only
    rw [ite_eq_right (by decide)]
    rw [show refValidInMem m (if (Mutability.mut.beq .mut) = true then .mut else .shared) (.vec I) (.ptr r) = .ok () from h]
    dsimp only
    rw [hr]
    dsimp only
    rw [hl]
    dsimp only
    unfold vecValidInMem
    dsimp only
    rw [ite_eq_right (by decide), ite_eq_right (by simpa using Nat.ble_eq.mpr h2)]
    rw [show ownedHeapBufValidInMem m (Mutability.mut.beq .mut) I p cap n = .ok () from h1]
    dsimp only
    rw [h3]
  unfold execCoreCallOpWithMemOutcome execAllocCoreCallOutcome
  dsimp only
  unfold execAllocCoreCallInfallible
  dsimp only
  rw [ite_eq_right (by decide), hv]
  rfl

/-- A valid `&mut [i32]` reborrows as a valid `&[i32]`. -/
theorem SliceOk.shared {m : MemoryState} {p : PtrVal} {n : UInt64} (h : SliceOk m p n) :
    refValidInMem m .shared (.slice I) (.slicePtr p n) = .ok () := by
  obtain ⟨v, hv⟩ := sliceOk_iff.1 h
  have e := V2Memory.Internal.refValidInMem_slice_int_eq m .shared .i32 true p n
  rw [e]
  change (match sliceFromRawPartsCheck m false 4 2 p n with
    | .error k => Except.error k | .ok _ => .ok ()) = .ok ()
  have : sliceFromRawPartsCheck m false 4 2 p n = .ok v := by
    unfold sliceFromRawPartsCheck at hv ⊢
    dsimp only at hv ⊢
    cases hr : sliceRefRawCheck m true 4 2 p n with
    | error k => rw [hr] at hv; cases hv
    | ok o => rw [hr] at hv; rw [sliceRefRawCheck_shared_of_mut hr]; exact hv
  rw [this]

theorem width_of_heapBuf {m : MemoryState} {p : PtrVal} {cap n : UInt64}
    (h : ownedHeapBufValidInMem m true I p cap n = .ok ()) : p.width = .isize := by
  unfold ownedHeapBufValidInMem heapBufValidInMem at h
  obtain ⟨a, o, w⟩ := p
  cases w <;> first | rfl | cases h

theorem check_slice {μ : Mutability} {p : PtrVal} {n : UInt64} (h : p.width = .isize) :
    checkValV2 (.slicePtr p n) (.ref μ (.slice I)) = true := by
  obtain ⟨a, o, w⟩ := p; cases h; rfl

theorem check_raw {μ : Mutability} {p : PtrVal} {n : UInt64} (h : p.width = .isize) :
    checkValV2 (.slicePtr p n) (.rawPtr μ (.slice I)) = true := by
  obtain ⟨a, o, w⟩ := p; cases h; rfl

/-- The length read from the place `fake_rv` borrows. -/
theorem metadata_raw_rv {ls : List MirTy} {l : List LocalSlot} {m : MemoryState} {k : LocalId} {p : PtrVal} {n : UInt64} {vt}
    {l' : List LocalSlot}
    (hT : evalOperandToSlotV2 ls l m (.move ⟨k, []⟩) = .ok (.rawPtr .shared (.slice I), some (.slicePtr p n), l', m)) :
    evalRvalueV2 ls l m (.int .isize false) (.unaryOp .ptrMetadata (.move ⟨k, []⟩)) vt = .ok (lenVal n, l', m) := by
  unfold evalRvalueV2
  dsimp only
  rw [hT]
  rfl

end

end SortProg.Proofs
