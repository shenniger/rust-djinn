/-  MaxMir.lean — the captured MIR of `max` meets its relation. -/
import Aeneas
import SortProg.Spec
import SortProg.Vocab
import SortProg.MirProof
import SortProg.Code.Funs
import SortProg.Views
import SortProg.Proofs.SpecFacts

open Aeneas Std Result
open SortProg.Spec
open Djinn.Vocab
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Djinn.Mir
open scoped Classical

set_option maxHeartbeats 1000000

namespace SortProg.Proofs

/-- The loop of `max`: `r` is the largest of the first `i` elements. -/
theorem max_loop {l : List I32} {cm : CallerMemory} {p : PtrVal} {n : UInt64} {O : AllocId → Prop} {W : AllocId → Nat → Prop}
    {Q : Val → CallerMemory → Prop} (hcm : validCallerMemory cm = true) (hn : n.toNat = l.length) (hu : l.length ≤ Usize.max)
    (he : Rep.Elems (Rep.sint (s := .I32) .i32) (.int .i32 true) (entryMemoryWithCaller cm) p l)
    (hr : refValidInMem (entryMemoryWithCaller cm) .shared (.slice (.int .i32 true)) (.slicePtr p n) = .ok ())
    (hQ : ∀ (r : I32) after, r ∈ l → (∀ x ∈ l, x.val ≤ r.val) → Q (sval .i32 r) after) (d : Nat) :
    ∀ (i : Usize) (r : I32) (o6 o7 o11 o16 o17 o23 o24 o26 : Option Val), n.toNat - i.val = d → i.val ≤ n.toNat → r ∈ l →
      (∀ j (h : j < l.length), j < i.val → l[j].val ≤ r.val) →
      RunsV2 (entryProgForBody Captured.program 1)
        (fun o => ∃ ret after, o = .returned ⟨ret, after⟩ ∧ Frame O W cm after ∧ Q ret after)
        (stateV2 (frameV2 1 3 5
          [.immediate none, .immediate (some (.slicePtr p n)), .immediate (some (lenVal n)), .dead,
           .immediate (some (sval .i32 r)), .dead, .immediate o6, .immediate o7, .immediate (some (uval .isize i)),
           .immediate (some .unit), .immediate (some .unit), .immediate o11, .immediate (some (uval .isize i)),
           .immediate (some (lenVal n)), .dead, .dead, .immediate o16, .immediate o17, .dead, .dead, .dead, .dead, .dead,
           .immediate o23, .immediate o24, .dead, .immediate o26]) cm (entryMemoryWithCaller cm)) := by
  induction d with
  | zero =>
    intro i r o6 o7 o11 o16 o17 o23 o24 o26 hd hi hm hle
    mir_false (show ¬ i.val < n.toNat by omega)
    mir_branch
    mir_return hcm
    refine hQ r _ hm fun x hx => ?_
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    exact hle j hj (by omega)
  | succ d ih =>
    intro i r o6 o7 o11 o16 o17 o23 o24 o26 hd hi hm hle
    have hlt : i.val < n.toNat := by omega
    have hil : i.val < l.length := by omega
    mir_true hlt
    mir_branch
    mir_metadata hr
    mir_true hlt
    mir_branch
    obtain ⟨_, hs, rfl⟩ := he i.val hil
    mir_index hlt hs
    mir_run
    obtain ⟨z, hz⟩ := usize_succ i (by omega)
    by_cases hc : l[i.val].val > r.val
    · mir_true hc
      mir_branch
      mir_add z hz
      mir_branch
      refine ih z l[i.val] _ _ _ _ _ _ _ _ (by omega) (by omega) (List.getElem_mem _) fun j h hj => ?_
      by_cases hji : j = i.val
      · subst hji; exact _root_.le_refl _
      · have := hle j h (by omega); omega
    · mir_false hc
      mir_branch
      mir_add z hz
      mir_branch
      refine ih z r _ _ _ _ _ _ _ _ (by omega) (by omega) hm fun j h hj => ?_
      by_cases hji : j = i.val
      · subst hji; omega
      · exact hle j h (by omega)

theorem max_meets :
    ∀ (list : Aeneas.Std.Slice I32), max_pre list.val →
      Djinn.Mir.Meets Captured.program 1 [(Djinn.Mir.Rep.slice .shared (Djinn.Mir.Rep.sint (s := .I32) .i32)).arg list]
        (fun e_ => ∃ (r : I32), e_.returns (Djinn.Mir.Rep.sint (s := .I32) .i32) r ∧ max_spec list.val r) := by
  intro list hpre
  have hpos : 0 < list.val.length := by have : (list.val.length : ℤ) ≥ 1 := hpre; omega
  refine Meets.of_runs Captured.body_1 rfl (by rfl) (by rfl) ?_
  intro vs cm hcm hv ha
  match vs, ha with
  | [.slicePtr p n], ⟨⟨hn, he⟩, _⟩ =>
  have hr := arg_valid hv rfl rfl
  have hc := arg_typed hv rfl rfl
  mir_run
  mir_reborrow hr hc
  mir_len hr
  mir_run
  rw [const0]
  mir_metadata hr
  mir_true (show (0#usize).val < n.toNat by rw [hn]; exact hpos)
  mir_branch
  obtain ⟨_, hs, rfl⟩ := he 0 hpos
  mir_index (show (0#usize).val < n.toNat by rw [hn]; exact hpos) hs
  mir_run
  rw [const1]
  refine max_loop hcm hn (by scalar_tac) he hr (fun r after h1 h2 => ⟨r, ⟨_, _, rfl, rfl⟩, hpre, h1, h2⟩) _ 1#usize _ _ _ _ _ _ _ _ _ rfl
    (by rw [hn]; exact hpos) (List.getElem_mem hpos) fun j h hj => ?_
  have : j = 0 := by have : j < 1 := hj; omega
  subst this
  exact _root_.le_refl _

end SortProg.Proofs
