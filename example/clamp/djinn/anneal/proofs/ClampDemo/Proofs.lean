/-  Proofs.lean — the implementer's file. Written once by `cargo djinn
    translate`, never overwritten. Replace every `sorry`; add any helper
    lemmas you need (loop invariants, bridging lemmas) in this file. -/
import Aeneas
import ClampDemo.Spec
import ClampDemo.Vocab
import ClampDemo.Code.Funs
import ClampDemo.Views
import ClampDemo.MirProof

open Aeneas Std Result
open ClampDemo.Spec
open Djinn.Vocab
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Djinn.Mir
-- as in Spec: `decide P` on a relation takes the classical instance
open scoped Classical

set_option maxHeartbeats 1000000

namespace ClampDemo.Proofs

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

theorem clamp.impl_correct :
    ∀ (x : I32) (lo : I32) (hi : I32), clamp_pre x lo hi →
      Djinn.Mir.Meets Captured.program 0 [(Djinn.Mir.Rep.sint (s := .I32) .i32).arg x, (Djinn.Mir.Rep.sint (s := .I32) .i32).arg lo, (Djinn.Mir.Rep.sint (s := .I32) .i32).arg hi]
        (fun e_ => ∃ (r : I32), e_.returns (Djinn.Mir.Rep.sint (s := .I32) .i32) r ∧ clamp_spec x lo hi r) := by
  intro x lo hi h
  refine Meets.of_runs Captured.body_0 rfl (by rfl) (by rfl) ?_
  intro vs cm hcm hv ha
  match vs, ha with
  | [_, _, _], ⟨rfl, rfl, rfl, _⟩ =>
  have h' : lo.val ≤ hi.val := h
  mir_run
  by_cases h1 : x.val < lo.val
  · mir_true h1; mir_branch; mir_return hcm
    exact ⟨lo, ⟨_, _, rfl, rfl⟩, h, ⟨Int.le_refl _, h'⟩, fun _ => rfl, fun _ => by omega, fun _ => by omega⟩
  · mir_false h1; mir_branch
    by_cases h2 : x.val > hi.val
    · mir_true h2; mir_branch; mir_return hcm
      exact ⟨hi, ⟨_, _, rfl, rfl⟩, h, ⟨h', Int.le_refl _⟩, fun _ => by omega, fun _ => rfl, fun _ => by omega⟩
    · mir_false h2; mir_branch; mir_return hcm
      exact ⟨x, ⟨_, _, rfl, rfl⟩, h, ⟨by omega, by omega⟩, fun _ => by omega, fun _ => by omega, fun _ => rfl⟩

/-! ## count_negative -/

theorem count_negative.unambiguous :
    ∀ (v : List I32) («o₁» : Usize) («o₂» : Usize),
      count_negative_spec v «o₁» → count_negative_spec v «o₂» → o₁ = o₂ := by
  intro v o₁ o₂ h₁ h₂
  apply UScalar.eq_of_val_eq
  have h₁ := h₁.2
  have h₂ := h₂.2
  omega

/-- The loop, from its head: `k` elements are left. -/
theorem count_loop {post : TerminalOut → Prop} {cm : CallerMemory} {p : PtrVal} {n : UInt64} (v : Aeneas.Std.Slice I32)
    (hcm : validCallerMemory cm = true) (hn : n.toNat = v.val.length)
    (hr : refValidInMem (entryMemoryWithCaller cm) .shared (.slice (.int .i32 true)) (.slicePtr p n) = .ok ())
    (hw : checkValV2 (.slicePtr p n) (.ref .shared (.slice (.int .i32 true))) = true)
    (he : Rep.Elems (Rep.sint (s := .I32) .i32) (.int .i32 true) (entryMemoryWithCaller cm) p v.val)
    (hpost : ∀ r : Usize, r.val = v.val.countP (fun y => decide (y.val < 0)) → post (.returned ⟨uval .isize r, cm⟩)) :
    ∀ (k : Nat) (c i : Usize) (o5 o14 o15 o16 o17 : Option Val), i.val + k = v.val.length →
      c.val = (v.val.take i.val).countP (fun y => decide (y.val < 0)) →
      RunsV2 (entryProgForBody Captured.program 1) post (At 1 cm (entryMemoryWithCaller cm) 1 5
        [.immediate none, .immediate (some (.slicePtr p n)), .immediate (some (uval .isize c)), .immediate (some (uval .isize i)),
         .immediate (some .unit), .immediate o5, .immediate none, .immediate (some (uval .isize i)), .immediate none, .immediate none,
         .dead, .dead, .dead, .dead, .immediate o14, .immediate o15, .immediate o16, .immediate o17, .immediate none, .dead, .immediate none]) := by
  intro k
  induction k with
  | zero =>
    intro c i o5 o14 o15 o16 o17 hk hc
    mir_reborrow hr hw; mir_len hr; mir_run
    have h1 : ¬ i.val < n.toNat := by omega
    mir_false h1; mir_branch; refine runsV2_done (evalStepV2_return_entry_ok hcm rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) ?_
    exact hpost c (by rw [hc, List.take_of_length_le (by omega)])
  | succ k ih =>
    intro c i o5 o14 o15 o16 o17 hk hc
    have hi : i.val < v.val.length := by omega
    have hin : i.val < n.toNat := by omega
    have hvl := v.property
    mir_reborrow hr hw; mir_len hr; mir_run
    mir_true hin; mir_branch
    mir_metadata hr
    mir_true hin; mir_branch
    obtain ⟨w, hs, rfl⟩ := he i.val hi
    mir_index hin hs
    have hc' : c.val ≤ i.val := by
      have := List.countP_le_length (p := fun y : I32 => decide (y.val < 0)) (l := v.val.take i.val)
      simp only [List.length_take] at this; omega
    have hi' : ∃ i' : Usize, i'.val = i.val + 1 := ⟨Usize.ofNatCore (i.val + 1) (by scalar_tac), by simp⟩
    obtain ⟨i', hi'⟩ := hi'
    have hcount : (v.val.take i'.val).countP (fun y => decide (y.val < 0)) = c.val + if v.val[i.val].val < 0 then 1 else 0 := by
      rw [hi', List.take_add_one, List.countP_append]
      simp [List.getElem?_eq_getElem hi, ← hc]
    by_cases h0 : v.val[i.val].val < 0
    · obtain ⟨c', h1⟩ : ∃ c' : Usize, c'.val = c.val + 1 := ⟨Usize.ofNatCore (c.val + 1) (by scalar_tac), by simp⟩
      mir_true h0; mir_branch
      mir_add c' h1; mir_branch
      mir_add i' hi'; mir_branch
      exact ih c' i' _ _ _ _ _ (by omega) (by rw [hcount, ite_eq_left h0, h1])
    · mir_false h0; mir_branch
      mir_add i' hi'; mir_branch
      exact ih c i' _ _ _ _ _ (by omega) (by rw [hcount, ite_eq_right h0]; rfl)

theorem count_negative.impl_correct :
    ∀ (v : Aeneas.Std.Slice I32), count_negative_pre v.val →
      Djinn.Mir.Meets Captured.program 1 [(Djinn.Mir.Rep.slice .shared (Djinn.Mir.Rep.sint (s := .I32) .i32)).arg v]
        (fun e_ => ∃ (r : Usize), e_.returns (Djinn.Mir.Rep.uint (s := .Usize) .isize) r ∧ count_negative_spec v.val r) := by
  intro v _
  refine Meets.of_runs Captured.body_1 rfl (by rfl) (by rfl) ?_
  intro vs cm hcm hv ha
  match vs, ha with
  | [.slicePtr p n], ⟨⟨hn, he⟩, _⟩ =>
  mir_run
  have h0 := usize_const (k := 0) 0#usize (by simp)
  rw [show truncateBits .isize 0#128 = (0#usize).bv.setWidth 128 from h0]
  refine count_loop v hcm hn (arg_valid hv rfl rfl) (arg_typed hv rfl rfl) he ?_ v.val.length 0#usize 0#usize _ _ _ _ _ (by simp) (by simp)
  intro r hr
  exact ⟨_, _, rfl, Frame.refl _, r, ⟨_, _, rfl, rfl⟩, trivial, by simpa using hr⟩

theorem count_negative.exists :
    ∀ (v : Aeneas.Std.Slice I32), count_negative_pre v.val → ∃ r, count_negative_spec v.val r := by
  intro v _
  have hl : v.val.countP (fun y => decide (y.val < 0)) ≤ v.val.length := List.countP_le_length
  have hv := v.property
  exact ⟨Usize.ofNatCore (v.val.countP (fun y => decide (y.val < 0))) (by scalar_tac), trivial, by simp⟩

/-! ## min -/

theorem min.unambiguous :
    ∀ (a : I32) (b : I32) («o₁» : I32) («o₂» : I32),
      min_spec a b «o₁» → min_spec a b «o₂» → o₁ = o₂ := by
  intro a b o₁ o₂ h₁ h₂
  obtain ⟨_, ha₁, hb₁, rfl | rfl⟩ := h₁
  all_goals obtain ⟨_, ha₂, hb₂, rfl | rfl⟩ := h₂
  all_goals apply IScalar.eq_of_val_eq; omega

theorem min.impl_correct :
    ∀ (a : I32) (b : I32), min_pre a b →
      Djinn.Mir.Meets Captured.program 2 [(Djinn.Mir.Rep.sint (s := .I32) .i32).arg a, (Djinn.Mir.Rep.sint (s := .I32) .i32).arg b]
        (fun e_ => ∃ (r : I32), e_.returns (Djinn.Mir.Rep.sint (s := .I32) .i32) r ∧ min_spec a b r) := by
  intro a b h
  refine Meets.of_runs Captured.body_2 rfl (by rfl) (by rfl) ?_
  intro vs cm hcm hv ha
  match vs, ha with
  | [_, _], ⟨rfl, rfl, _⟩ =>
  mir_run
  by_cases h1 : a.val ≤ b.val
  · mir_true h1; mir_branch; mir_return hcm
    exact ⟨a, ⟨_, _, rfl, rfl⟩, h, by omega, by omega, Or.inl rfl⟩
  · mir_false h1; mir_branch; mir_return hcm
    exact ⟨b, ⟨_, _, rfl, rfl⟩, h, by omega, by omega, Or.inr rfl⟩

/-! ## max -/

theorem max.unambiguous :
    ∀ (a : I32) (b : I32) («o₁» : I32) («o₂» : I32),
      max_spec a b «o₁» → max_spec a b «o₂» → o₁ = o₂ := by
  intro a b o₁ o₂ h₁ h₂
  obtain ⟨_, ha₁, hb₁, rfl | rfl⟩ := h₁
  all_goals obtain ⟨_, ha₂, hb₂, rfl | rfl⟩ := h₂
  all_goals apply IScalar.eq_of_val_eq; omega

theorem max.impl_correct :
    ∀ (a : I32) (b : I32), max_pre a b →
      Djinn.Mir.Meets Captured.program 3 [(Djinn.Mir.Rep.sint (s := .I32) .i32).arg a, (Djinn.Mir.Rep.sint (s := .I32) .i32).arg b]
        (fun e_ => ∃ (r : I32), e_.returns (Djinn.Mir.Rep.sint (s := .I32) .i32) r ∧ max_spec a b r) := by
  intro a b h
  refine Meets.of_runs Captured.body_3 rfl (by rfl) (by rfl) ?_
  intro vs cm hcm hv ha
  match vs, ha with
  | [_, _], ⟨rfl, rfl, _⟩ =>
  mir_run
  by_cases h1 : a.val ≥ b.val
  · mir_true h1; mir_branch; mir_return hcm
    exact ⟨a, ⟨_, _, rfl, rfl⟩, h, by omega, by omega, Or.inl rfl⟩
  · mir_false h1; mir_branch; mir_return hcm
    exact ⟨b, ⟨_, _, rfl, rfl⟩, h, by omega, by omega, Or.inr rfl⟩

/-! ## min_commutes -/

theorem min_commutes.holds :
    min_commutes_spec := by
  refine ⟨trivial, ?_⟩
  intro a b m n h
  obtain ⟨hm, _, hnb, hna, hn⟩ := h
  exact min.unambiguous a b m n hm ⟨trivial, hna, hnb, hn.symm⟩

/-! ## clamp_is_an_endpoint_or_x -/

theorem clamp_is_an_endpoint_or_x.holds :
    clamp_is_an_endpoint_or_x_spec := by
  refine ⟨trivial, ?_⟩
  intro x lo hi r h
  obtain ⟨_, _, _, hl, hh, hm⟩ := h
  by_cases hlow : x.val < lo.val
  · exact Or.inl (Or.inl (hl hlow))
  by_cases hhigh : x.val > hi.val
  · exact Or.inl (Or.inr (hh hhigh))
  exact Or.inr (hm (by omega))

theorem clamp_is_an_endpoint_or_x.wf :
    clamp_is_an_endpoint_or_x_spec  →
      ∀ x : I32, ∀ lo : I32, ∀ hi : I32, ∀ r : I32, lo.val ≤ hi.val → (clamp_pre x lo hi) := by
  intro _ x lo hi _ h
  exact h

end ClampDemo.Proofs
