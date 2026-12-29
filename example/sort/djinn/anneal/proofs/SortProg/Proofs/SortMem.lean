/-  SortMem.lean — the memory invariant of `sort`, and what a swap does to the list. -/
import SortProg.Spec
import SortProg.MirProof
import SortProg.Proofs.SpecFacts
import SortProg.Proofs.VecBorrow

open Aeneas Std Result
open SortProg.Spec
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Djinn.Mir

set_option maxHeartbeats 1000000

namespace SortProg.Proofs

/-- In memory `m` the borrowed slice `(p, n)` holds `l`; only its buffer differs from the caller's memory. -/
structure Inv (cm : CallerMemory) (p : PtrVal) (n : UInt64) (m : MemoryState) (l : List I32) : Prop where
  within : Within (fun a _ => p.allocId = some a) cm m
  ok : SliceOk m p n
  len : n.toNat = l.length
  el : ∀ i (h : i < l.length), StoredAt m (.int .i32 true) p (i * Djinn.Mir.sizeOf (.int .i32 true)) (sval .i32 l[i])
  other : ∀ t q v, p.allocId ≠ some q.allocId → loadIndirectV2 (entryMemoryWithCaller cm) t q = .ok (some v) →
    loadIndirectV2 m t q = .ok (some v)

/-- Writing element `i`. -/
theorem Inv.set {cm p n m l} (h : Inv cm p n m l) {ba : AllocId} (hp : p.allocId = some ba) (hw : Writable cm ba)
    {i : Nat} (hi : i < l.length) (x : I32) :
    ∃ m', storeIndirectV2 m (.int .i32 true) ⟨ba, p.offsetBytes.toNat + i * Djinn.Mir.sizeOf (.int .i32 true)⟩ (sval .i32 x) = .ok m' ∧
      Inv cm p n m' (l.set i x) := by
  obtain ⟨ba', hp', h0⟩ := h.el i hi
  cases hp.symm.trans hp'
  obtain ⟨m', hst, hwi, hsame, hdis⟩ := store_int (sv := ⟨.i32, true, x.bv.setWidth 128⟩) h.within hw h0 (check_i32 x) (fun _ _ _ => hp)
  refine ⟨m', hst, hwi, h.ok.store hst, by rw [List.length_set]; exact h.len, ?_, ?_⟩
  · intro j hj
    rw [List.length_set] at hj
    rw [List.getElem_set]
    split
    · rename_i e; subst e; exact ⟨ba, hp, hsame⟩
    · rename_i e
      obtain ⟨ba', hp', h1⟩ := h.el j hj
      cases hp.symm.trans hp'
      refine ⟨ba, hp, hdis _ _ _ h1 (.inr ?_)⟩
      change p.offsetBytes.toNat + i * 4 + 4 ≤ p.offsetBytes.toNat + j * 4 ∨ p.offsetBytes.toNat + j * 4 + 4 ≤ p.offsetBytes.toNat + i * 4
      omega
  · intro t q v hq hl
    exact hdis _ _ _ (h.other t q v hq hl) (.inl fun e => hq (by rw [hp]; exact congrArg some e))

theorem frame_owned {w W : AllocId → Nat → Prop} {O : AllocId → Prop} {cm : CallerMemory} {m : MemoryState} (h : Within w cm m)
    (ho : ∀ a i, w a i → O a) (l : List LocalSlot) : Frame O W cm (extractReturnMemoryV2 cm m l) := by
  intro a ha hn
  obtain ⟨a', h1, h2, h3, h4, h5, h6, h7⟩ := h.frame (o := fun _ => False) l a ha id
  exact ⟨a', h1, h2, h3, h4, h5, h6, fun i hi hi' _ => h7 i hi hi' fun hw => hn (ho _ _ hw)⟩

/-- The first `i` elements are in their final place. -/
def Placed (l : List I32) (i : Nat) : Prop := ∀ a b (_ : a < b) (hb : b < l.length), a < i → l[a].val ≤ l[b].val

/-- Swapping the smallest of the rest into place. -/
theorem Placed.swap {l : List I32} {i k : Nat} (h : Placed l i) (hi : i < l.length) (hk : k < l.length) (hik : i ≤ k)
    (hmin : ∀ j (hj : j < l.length), i ≤ j → l[k].val ≤ l[j].val) :
    Placed ((l.set i l[k]).set k l[i]) (i + 1) := by
  intro a b hab hb ha
  have hb' : b < l.length := by simpa using hb
  simp only [List.getElem_set]
  by_cases hai : a = i
  · subst hai
    have h1 := hmin b hb' (by omega)
    have h2 := hmin a hi (by omega)
    split_ifs <;> first | omega | (subst_vars; omega)
  · have h1 := h a b hab hb' (by omega)
    have h2 := h a i (by omega) hi (by omega)
    have h3 := h a k (by omega) hk (by omega)
    split_ifs <;> first | omega | (subst_vars; omega)

end SortProg.Proofs
