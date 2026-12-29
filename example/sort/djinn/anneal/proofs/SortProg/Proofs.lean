/-  Proofs.lean — the implementer's file. Written once by `cargo djinn
    translate`, never overwritten. Replace every `sorry`; add any helper
    lemmas you need (loop invariants, bridging lemmas) in this file. -/
import Aeneas
import SortProg.Spec
import SortProg.Vocab
import SortProg.MirProof
import SortProg.Code.Funs
import SortProg.Views
import SortProg.Proofs.SpecFacts
import SortProg.Proofs.MaxMir
import SortProg.Proofs.SortMir

open Aeneas Std Result
open SortProg.Spec
open Djinn.Vocab
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Djinn.Mir
-- as in Spec: `decide P` on a relation takes the classical instance
open scoped Classical

set_option maxHeartbeats 1000000

namespace SortProg.Proofs

/-! ## perm -/

theorem perm.exists :
    ∀ (list : List I32), perm_pre list → ∃ t, perm_spec list t := by
  intro l _; exact ⟨l, trivial, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-! ## permsuperset -/

theorem permsuperset.exists :
    ∀ (list : List I32), permsuperset_pre list → ∃ t, permsuperset_spec list t := by
  intro l _; exact ⟨l, trivial, _root_.le_refl _, fun _ _ => rfl⟩

/-! ## sort -/

theorem sort.unambiguous :
    ∀ (v_old : List I32) («o₁» : List I32) («o₂» : List I32),
      sort_spec v_old «o₁» → sort_spec v_old «o₂» → o₁ = o₂ := by
  rintro l a b ⟨-, ha, sa⟩ ⟨-, hb, sb⟩
  exact ((perm_of_spec ha).trans (perm_of_spec hb).symm).eq_of_pairwise
    (fun x y _ _ h1 h2 => by have h1 : x.val ≤ y.val := h1; have h2 : y.val ≤ x.val := h2; scalar_tac)
    (pairwise_of_spec sa) (pairwise_of_spec sb)

theorem sort.wf :
    ∀ (v_old : List I32) (v : List I32), sort_spec v_old v →
      ∀ i : ℤ, 0 ≤ i → i < ((v.length : ℤ) - 1) → (0 ≤ i ∧ i < (v.length : ℤ)) ∧ (0 ≤ (i + 1) ∧ (i + 1) < (v.length : ℤ)) := by
  intro l v _ i h0 h1; omega

theorem sort.impl_correct :
    ∀ (v : alloc.vec.Vec I32), sort_pre v.val →
      Djinn.Mir.Meets Captured.program 0 [(Djinn.Mir.Rep.ref .mut (Djinn.Mir.Rep.vec (Djinn.Mir.Rep.sint (s := .I32) .i32))).arg v]
        (fun e_ => ∃ (v' : alloc.vec.Vec I32), e_.leaves 0 (Djinn.Mir.Rep.ref .mut (Djinn.Mir.Rep.vec (Djinn.Mir.Rep.sint (s := .I32) .i32))) v' ∧ sort_spec v.val v'.val) := sort_meets

theorem sort.exists :
    ∀ (v : alloc.vec.Vec I32), sort_pre v.val → ∃ v', sort_spec v.val v' := by
  intro v _
  have : IsTrans I32 (fun a b => a.val ≤ b.val) := ⟨fun _ _ _ h1 h2 => _root_.le_trans h1 h2⟩
  have : Std.Total (fun a b : I32 => a.val ≤ b.val) := ⟨fun a b => _root_.le_total a.val b.val⟩
  exact ⟨_, spec_of_sorted (List.perm_insertionSort (fun a b : I32 => a.val ≤ b.val) v.val)
    (List.pairwise_insertionSort _ _)⟩

/-! ## max -/

theorem max.unambiguous :
    ∀ (list : List I32) («o₁» : I32) («o₂» : I32),
      max_spec list «o₁» → max_spec list «o₂» → o₁ = o₂ := by
  rintro l a b ⟨-, ha, sa⟩ ⟨-, hb, sb⟩
  have h1 := sa b hb
  have h2 := sb a ha
  scalar_tac

theorem max.ens_0 :
    ∀ (list : List I32) (r : I32),
      max_spec list r → r ∈ list := by
  exact fun _ _ h => h.2.1

theorem max.impl_correct :
    ∀ (list : Aeneas.Std.Slice I32), max_pre list.val →
      Djinn.Mir.Meets Captured.program 1 [(Djinn.Mir.Rep.slice .shared (Djinn.Mir.Rep.sint (s := .I32) .i32)).arg list]
        (fun e_ => ∃ (r : I32), e_.returns (Djinn.Mir.Rep.sint (s := .I32) .i32) r ∧ max_spec list.val r) := max_meets

theorem max.exists :
    ∀ (list : Aeneas.Std.Slice I32), max_pre list.val → ∃ r, max_spec list.val r := by
  intro l h
  have hpos : (l.val.length : ℤ) ≥ 1 := h
  obtain ⟨r, h1, h2⟩ := exists_max l.val (by intro h0; rw [h0] at hpos; simp at hpos)
  exact ⟨r, h, h1, h2⟩

end SortProg.Proofs
