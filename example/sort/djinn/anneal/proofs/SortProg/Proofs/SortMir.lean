/-  SortMir.lean — the captured MIR of `sort` meets its relation. -/
import Aeneas
import SortProg.Spec
import SortProg.Vocab
import SortProg.MirProof
import SortProg.Code.Funs
import SortProg.Views
import SortProg.Proofs.SpecFacts
import SortProg.Proofs.VecBorrow
import SortProg.Proofs.SortOuter

open Aeneas Std Result
open SortProg.Spec
open Djinn.Vocab
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Djinn.Mir
open scoped Classical

set_option maxHeartbeats 1000000

namespace SortProg.Proofs

theorem sort_meets :
    ∀ (v : alloc.vec.Vec I32), sort_pre v.val →
      Djinn.Mir.Meets Captured.program 0 [(Djinn.Mir.Rep.ref .mut (Djinn.Mir.Rep.vec (Djinn.Mir.Rep.sint (s := .I32) .i32))).arg v]
        (fun e_ => ∃ (v' : alloc.vec.Vec I32), e_.leaves 0 (Djinn.Mir.Rep.ref .mut (Djinn.Mir.Rep.vec (Djinn.Mir.Rep.sint (s := .I32) .i32))) v' ∧ sort_spec v.val v'.val) := by
  intro v _
  refine Meets.of_runs Captured.body_0 rfl (by rfl) (by rfl) ?_
  intro vs cm hcm hv ha
  match vs, ha with
  | [.ptr r], ⟨⟨w, ⟨aid, hp, hl⟩, hw⟩, _⟩ =>
  match w, hw with
  | .vec p cap n, ⟨hn, hcap, he⟩ =>
  have hr := arg_valid hv rfl rfl
  have hc := arg_typed hv rfl rfl
  obtain ⟨hne, hbuf, -⟩ := vec_ref hp hr hl
  have hs := slice_of_heapBuf hbuf
  have hpw := width_of_heapBuf hbuf
  mir_run
  mir_reborrow hr hc
  refine runsV2_step (evalStepV2_coreCall_ok (callers := []) rfl rfl rfl rfl rfl rfl rfl rfl (derefMut_ok hp hr hl) (write_local (check_slice hpw) rfl rfl)) ?_
  change RunsV2 _ _ (stateV2 (frameV2 _ _ _ _) _ _)
  mir_tidy
  mir_run
  mir_reborrow hs (check_slice hpw)
  mir_run
  mir_reborrow hs.shared (check_slice hpw)
  mir_len hs.shared
  mir_run
  rw [const0]
  have h0 : Inv cm p n (entryMemoryWithCaller cm) v.val :=
    ⟨Within.entry hcm, hs, hn, fun i h => by obtain ⟨_, h1, rfl⟩ := he i h; exact h1, fun _ _ _ _ h => h⟩
  refine outer_loop (l0 := v.val) (by scalar_tac) hpw ?_ ?_ _ _ v.val 0#usize _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h0 (.refl _) ?_ rfl (Nat.zero_le _)
  · intro hpos
    obtain ⟨_, ⟨ba, hba, _⟩, _⟩ := he 0 hpos
    exact ⟨ba, hba, writable_slice hba (by omega) hs⟩
  · intro m l sl h hperm hsorted
    have hlen := hperm.length_eq
    obtain ⟨v1, rfl⟩ : ∃ v1 : alloc.vec.Vec I32, v1.val = l :=
      ⟨alloc.vec.Vec.from l (by rw [hlen]; scalar_tac), alloc.vec.Vec.from_val _ _⟩
    refine ⟨_, _, rfl, frame_owned h.within ?_ sl, ?_⟩
    · intro a _ hpa
      exact .inl ⟨_, ⟨aid, hp, hl⟩, .inl hpa⟩
    · refine ⟨v1, ⟨_, _, rfl, rfl, .vec p cap n, ?_, h.len, hcap, ?_⟩, spec_of_sorted hperm hsorted⟩
      · exact StoredAt.returned h.within sl ⟨aid, hp, h.other _ _ _ hne hl⟩
      · exact fun i hi => ⟨_, StoredAt.returned h.within sl (h.el i hi), rfl⟩
  · intro a b _ _ ha
    exact absurd ha (Nat.not_lt_zero _)

end SortProg.Proofs
