/-  Proofs.lean — the implementer's file. Written once by `cargo djinn
    translate`, never overwritten. Replace every `sorry`; add any helper
    lemmas you need (loop invariants, bridging lemmas) in this file. -/
import Aeneas
import AnyDemo.Spec
import AnyDemo.Vocab
import AnyDemo.Code.Funs

open Aeneas Std Result
open AnyDemo.Spec
open Djinn.Vocab

namespace AnyDemo.Proofs

/-! ## Helpers -/

theorem deref_val {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]

/-! ## checked_div: bridge -/

/-- The relation of `checked_div`, as a plain proposition. -/
theorem checked_div_body_iff (a b : U32) (msg : U32 → U32 → String) (out : core.result.Result U32 String) :
    checked_div_body a b msg out ↔
      (b.val = 0 → 10 ≤ (msg a b).utf8ByteSize ∧ out = .Err (msg a b)) ∧
      (b.val ≠ 0 → ∃ q : U32, q.val = a.val / b.val ∧ out = .Ok q) := by
  by_cases hb : b.val = 0
  · cases out <;> simp [checked_div_body, checked_div_pre, djinn_leaves, hb]
  · cases out with
    | Ok q =>
      simp [checked_div_body, checked_div_pre, djinn_leaves, hb]
      constructor
      · rintro ⟨q', hq, hqq⟩
        have hqq' : q.val = q'.val := by exact_mod_cast hqq
        rw [hqq']
        exact_mod_cast hq
      · intro h
        exact ⟨q, by exact_mod_cast h, rfl⟩
    | Err s => simp [checked_div_body, checked_div_pre, djinn_leaves, hb]

/-! ## checked_div -/

theorem checked_div.unambiguous :
    ∀ (a : U32) (b : U32) (msg : U32 → U32 → String) («o₁» : core.result.Result U32 String) («o₂» : core.result.Result U32 String),
      checked_div_body a b msg «o₁» → checked_div_body a b msg «o₂» → o₁ = o₂ := by
  intro a b msg o₁ o₂ h₁ h₂
  rw [checked_div_body_iff] at h₁ h₂
  by_cases hb : b.val = 0
  · rw [(h₁.1 hb).2, (h₂.1 hb).2]
  · obtain ⟨q₁, hq₁, rfl⟩ := h₁.2 hb
    obtain ⟨q₂, hq₂, rfl⟩ := h₂.2 hb
    have : q₁ = q₂ := (UScalar.eq_equiv _ _).mpr (by rw [hq₁, hq₂])
    rw [this]

theorem checked_div.wf :
    ∀ (a : U32) (b : U32) (msg : U32 → U32 → String) (out : core.result.Result U32 String),
      checked_div_body a b msg out →
      (∀ b_0 : Bool, (AnyDemo.spec.djinn_leaf_checked_div_0 a b out) = ok b_0 → b_0 = true → (AnyDemo.spec.djinn_leaf_checked_div_1 a b out (msg a b)) = ok true → ∃ r_, (AnyDemo.spec.djinn_leaf_checked_div_2 a b out (msg a b)) = ok r_) ∧
      (∀ b_0 : Bool, (AnyDemo.spec.djinn_leaf_checked_div_0 a b out) = ok b_0 → b_0 = false → ∀ q : U32, ((AnyDemo.spec.djinn_leaf_checked_div_3 a b out q) = ok true ∧ (AnyDemo.spec.djinn_leaf_checked_div_4 a b out q) = ok true) → ∃ r_, (AnyDemo.spec.djinn_leaf_checked_div_3 a b out q) = ok r_) ∧
      (∀ b_0 : Bool, (AnyDemo.spec.djinn_leaf_checked_div_0 a b out) = ok b_0 → b_0 = false → ∀ q : U32, ((AnyDemo.spec.djinn_leaf_checked_div_3 a b out q) = ok true ∧ (AnyDemo.spec.djinn_leaf_checked_div_4 a b out q) = ok true) → (AnyDemo.spec.djinn_leaf_checked_div_3 a b out q) = ok true → ∃ r_, (AnyDemo.spec.djinn_leaf_checked_div_4 a b out q) = ok r_) := by
  intro a b msg out _
  refine ⟨?_, ?_, ?_⟩
  · intro _ _ _ _
    cases out <;> simp [djinn_leaves]
  · intro _ _ _ q h
    exact ⟨true, h.1⟩
  · intro _ _ _ q _ _
    cases out <;> simp [djinn_leaves]

/-! ## safe_div: bridge -/

/-- The call leaf `checked_div(a, b) == Err(m)`, read through a selection function. -/
theorem leaf_safe_div_1_iff (sel : U32 × U32 → Result (core.result.Result U32 String)) (a b out : U32) (m : String) :
    AnyDemo.spec.djinn_leaf_safe_div_1 ⟨fun _ a0 a1 => sel (a0, a1)⟩ () a b out m = ok true ↔
      sel (a, b) = ok (.Err m) := by
  simp only [AnyDemo.spec.djinn_leaf_safe_div_1]
  constructor
  · intro h
    cases hs : sel (a, b) with
    | ret r =>
      simp only [hs, bind_ok] at h
      cases r with
      | Ok q => simp [djinn_leaves] at h
      | Err s => simp [djinn_leaves] at h; subst h; rfl
    | vis e k => simp [hs] at h
    | div => simp [hs] at h
  · intro h
    simp [h, djinn_leaves]

/-- The same leaf is total wherever the selection function answers. -/
theorem leaf_safe_div_1_total (sel : U32 × U32 → Result (core.result.Result U32 String)) (a b out : U32) (m : String)
    (r : core.result.Result U32 String) (h : sel (a, b) = ok r) :
    ∃ r_, AnyDemo.spec.djinn_leaf_safe_div_1 ⟨fun _ a0 a1 => sel (a0, a1)⟩ () a b out m = ok r_ := by
  simp only [AnyDemo.spec.djinn_leaf_safe_div_1]
  simp only [h, bind_ok]
  cases r <;> simp [djinn_leaves]

/-- The call leaf `checked_div(a, b) == Ok(out)`, read through a selection function. -/
theorem leaf_safe_div_3_iff (sel : U32 × U32 → Result (core.result.Result U32 String)) (a b out : U32) :
    AnyDemo.spec.djinn_leaf_safe_div_3 ⟨fun _ a0 a1 => sel (a0, a1)⟩ () a b out = ok true ↔
      sel (a, b) = ok (.Ok out) := by
  simp only [AnyDemo.spec.djinn_leaf_safe_div_3]
  constructor
  · intro h
    cases hs : sel (a, b) with
    | ret r =>
      simp only [hs, bind_ok] at h
      cases r with
      | Ok q =>
        simp [djinn_leaves] at h
        have : q = out := (UScalar.eq_equiv _ _).mpr (by exact_mod_cast h)
        subst this
        rfl
      | Err s => simp [djinn_leaves] at h
    | vis e k => simp [hs] at h
    | div => simp [hs] at h
  · intro h
    simp [h, djinn_leaves]

theorem leaf_safe_div_3_total (sel : U32 × U32 → Result (core.result.Result U32 String)) (a b out : U32)
    (r : core.result.Result U32 String) (h : sel (a, b) = ok r) :
    ∃ r_, AnyDemo.spec.djinn_leaf_safe_div_3 ⟨fun _ a0 a1 => sel (a0, a1)⟩ () a b out = ok r_ := by
  simp only [AnyDemo.spec.djinn_leaf_safe_div_3]
  simp only [h, bind_ok]
  cases r <;> simp [djinn_leaves]

/-- The relation of `safe_div`, as a plain proposition over `checked_div_body`. -/
theorem safe_div_body_iff (a b : U32) (m m1 : U32 → U32 → U32 → U32 → String) (out : U32) :
    safe_div_body a b m m1 out ↔
      (b.val = 0 → (∃ s : String, checked_div_body a b (m a b) (.Err s)) ∧ out.val = 0) ∧
      (b.val ≠ 0 → checked_div_body a b (m1 a b) (.Ok out)) := by
  simp only [safe_div_body, safe_div_pre, true_and, leaf_safe_div_1_iff, leaf_safe_div_3_iff, exists_sel_iff]
  by_cases hb : b.val = 0 <;> simp [djinn_leaves, hb]

/-! ## safe_div -/

theorem safe_div.unambiguous :
    ∀ (a : U32) (b : U32) (checked_div_msg : U32 → U32 → U32 → U32 → String) (checked_div_msg_1 : U32 → U32 → U32 → U32 → String) («o₁» : U32) («o₂» : U32),
      safe_div_body a b checked_div_msg checked_div_msg_1 «o₁» → safe_div_body a b checked_div_msg checked_div_msg_1 «o₂» → o₁ = o₂ := by
  intro a b m m1 o₁ o₂ h₁ h₂
  rw [safe_div_body_iff] at h₁ h₂
  by_cases hb : b.val = 0
  · exact (UScalar.eq_equiv _ _).mpr (by rw [(h₁.1 hb).2, (h₂.1 hb).2])
  · exact core.result.Result.Ok.inj (checked_div.unambiguous a b (m1 a b) _ _ (h₁.2 hb) (h₂.2 hb))

theorem safe_div.ens_0 :
    ∀ (a : U32) (b : U32) (out : U32),
      safe_div_spec a b out → (AnyDemo.spec.djinn_leaf_safe_div_4 a b out) = ok true := by
  intro a b out ⟨m, m1, h⟩
  rw [safe_div_body_iff] at h
  by_cases hb : b.val = 0
  · simp [djinn_leaves, hb]
  · have hc := h.2 hb
    rw [checked_div_body_iff] at hc
    obtain ⟨q, hq, hqq⟩ := hc.2 hb
    cases hqq
    simp [djinn_leaves, hb]
    exact_mod_cast hq

theorem safe_div.wf :
    ∀ (a : U32) (b : U32) (checked_div_msg : U32 → U32 → U32 → U32 → String) (checked_div_msg_1 : U32 → U32 → U32 → U32 → String) (out : U32),
      safe_div_body a b checked_div_msg checked_div_msg_1 out →
      (∀ b_0 : Bool, (AnyDemo.spec.djinn_leaf_safe_div_0 a b out) = ok b_0 → b_0 = true → ∀ m : String, (∃ (sel_checked_div : U32 × U32 → Result (core.result.Result U32 String)), Djinn.Vocab.Selects (fun a_ v_ => checked_div_body a_.1 a_.2 (checked_div_msg a b) v_) sel_checked_div ∧ (AnyDemo.spec.djinn_leaf_safe_div_1 ⟨fun _ a0 a1 => sel_checked_div (a0, a1)⟩ () a b out m) = ok true) → ∀ sel_checked_div : U32 × U32 → Result (core.result.Result U32 String), Djinn.Vocab.Selects (fun a_ v_ => checked_div_body a_.1 a_.2 (checked_div_msg a b) v_) sel_checked_div → ∃ r_, (AnyDemo.spec.djinn_leaf_safe_div_1 ⟨fun _ a0 a1 => sel_checked_div (a0, a1)⟩ () a b out m) = ok r_) ∧
      (∀ b_0 : Bool, (AnyDemo.spec.djinn_leaf_safe_div_0 a b out) = ok b_0 → b_0 = false → ∀ sel_checked_div : U32 × U32 → Result (core.result.Result U32 String), Djinn.Vocab.Selects (fun a_ v_ => checked_div_body a_.1 a_.2 (checked_div_msg_1 a b) v_) sel_checked_div → ∃ r_, (AnyDemo.spec.djinn_leaf_safe_div_3 ⟨fun _ a0 a1 => sel_checked_div (a0, a1)⟩ () a b out) = ok r_) ∧
      (∃ r_, (AnyDemo.spec.djinn_leaf_safe_div_4 a b out) = ok r_) := by
  intro a b m m1 out h
  rw [safe_div_body_iff] at h
  refine ⟨?_, ?_, ?_⟩
  · intro _ _ _ s hex sel hsel
    simp only [leaf_safe_div_1_iff, exists_sel_iff] at hex
    obtain ⟨r, hr⟩ := hsel.2 (a, b) ⟨_, hex⟩
    exact leaf_safe_div_1_total sel a b out s r hr
  · intro b_0 h0 hb0 sel hsel
    subst hb0
    simp [djinn_leaves] at h0
    obtain ⟨r, hr⟩ := hsel.2 (a, b) ⟨_, h.2 h0⟩
    exact leaf_safe_div_3_total sel a b out r hr
  · by_cases hb : b.val = 0 <;> simp [djinn_leaves, hb]

/-! ## shrink: bridge -/

/-- The relation of `shrink`, as a plain proposition. -/
theorem shrink_body_iff (v : Aeneas.Std.Slice U8) (w : Aeneas.Std.Slice U8 → ℤ → U8) (out : alloc.vec.Vec U8) :
    shrink_body v w out ↔
      out.val.length = v.val.length ∧
      ∀ i : ℕ, i < v.val.length → (w v i).val ≤ (v.val[i]!).val ∧ out.val[i]! = w v i := by
  simp only [shrink_body, shrink_pre, true_and, djinn_leaves, deref_val]
  simp only [bind_ok, ok.injEq, exists_eq_left', decide_eq_true_eq, Nat.cast_inj]
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨h0, fun i hi => ?_⟩
    have hi' : i < out.val.length := by omega
    have := h1 i (by omega) (by omega)
    simp [hi, hi', getElem!_pos, UScalar.eq_equiv] at this ⊢
    exact this
  · rintro ⟨h0, h1⟩
    refine ⟨h0, fun i hi0 hi1 => ?_⟩
    have hi : i.toNat < v.val.length := by omega
    have hi' : i.toNat < out.val.length := by omega
    have := h1 i.toNat hi
    have hcast : (i.toNat : ℤ) = i := by omega
    rw [hcast] at this
    simp [hi0, hi, hi', getElem!_pos, UScalar.eq_equiv] at this ⊢
    exact this

/-! ## shrink -/

theorem shrink.unambiguous :
    ∀ (v : Aeneas.Std.Slice U8) (w : (Aeneas.Std.Slice U8) → ℤ → U8) («o₁» : alloc.vec.Vec U8) («o₂» : alloc.vec.Vec U8),
      shrink_body v w «o₁» → shrink_body v w «o₂» → o₁ = o₂ := by
  intro v w o₁ o₂ h₁ h₂
  rw [shrink_body_iff] at h₁ h₂
  apply alloc.vec.Vec.ext
  apply List.ext_getElem (by omega)
  intro i hi₁ hi₂
  have e₁ := (h₁.2 i (by omega)).2
  have e₂ := (h₂.2 i (by omega)).2
  rw [val_getElem! _ _ hi₁] at e₁
  rw [val_getElem! _ _ hi₂] at e₂
  rw [e₁, e₂]

theorem shrink.wf :
    ∀ (v : Aeneas.Std.Slice U8) (w : (Aeneas.Std.Slice U8) → ℤ → U8) (out : alloc.vec.Vec U8),
      shrink_body v w out →
      ((AnyDemo.spec.djinn_leaf_shrink_0 v (alloc.vec.Vec.deref out)) = ok true → ∀ v_0 : ℤ, (AnyDemo.spec.djinn_leaf_shrink_1 v (alloc.vec.Vec.deref out)) = ok v_0 → ∀ i : ℤ, (0 : ℤ) ≤ i → i < v_0 → ∃ r_, (AnyDemo.spec.djinn_leaf_shrink_2 v (alloc.vec.Vec.deref out) i (w v i)) = ok r_) ∧
      ((AnyDemo.spec.djinn_leaf_shrink_0 v (alloc.vec.Vec.deref out)) = ok true → ∀ v_0 : ℤ, (AnyDemo.spec.djinn_leaf_shrink_1 v (alloc.vec.Vec.deref out)) = ok v_0 → ∀ i : ℤ, (0 : ℤ) ≤ i → i < v_0 → (AnyDemo.spec.djinn_leaf_shrink_2 v (alloc.vec.Vec.deref out) i (w v i)) = ok true → ∃ r_, (AnyDemo.spec.djinn_leaf_shrink_3 v (alloc.vec.Vec.deref out) i (w v i)) = ok r_) := by
  intro v w out _
  constructor
  · intro _ v_0 h1 i hi0 hi1
    simp [djinn_leaves] at h1
    subst h1
    have hi : i.toNat < v.val.length := by omega
    simp [djinn_leaves, hi0, hi]
  · intro h0 v_0 h1 i hi0 hi1 _
    simp [djinn_leaves, deref_val] at h0 h1
    subst h1
    have hi : i.toNat < out.val.length := by omega
    simp [djinn_leaves, deref_val, hi0, hi]

/-! ## pick: bridge -/

theorem pick_pre_iff (lo hi : I32) : pick_pre lo hi ↔ lo.val ≤ hi.val := by
  simp [pick_pre, djinn_leaves]

theorem pick_twice_pre_iff (lo hi : I32) : pick_twice_pre lo hi ↔ lo.val ≤ hi.val := by
  simp [pick_twice_pre, djinn_leaves]

/-- The relation of `pick`, as a plain proposition. -/
theorem pick_body_iff (lo hi : I32) (k : I32 → I32 → I32) (out : I32) :
    pick_body lo hi k out ↔
      lo.val ≤ hi.val ∧ lo.val ≤ (k lo hi).val ∧ (k lo hi).val ≤ hi.val ∧ out = k lo hi := by
  by_cases h : lo.val ≤ (k lo hi).val
  · simp [pick_body, pick_pre, djinn_leaves, h, IScalar.eq_equiv]
  · simp [pick_body, pick_pre, djinn_leaves, h]

/-! ## pick -/

theorem pick.unambiguous :
    ∀ (lo : I32) (hi : I32) (k : I32 → I32 → I32) («o₁» : I32) («o₂» : I32),
      pick_body lo hi k «o₁» → pick_body lo hi k «o₂» → o₁ = o₂ := by
  intro lo hi k o₁ o₂ h₁ h₂
  rw [pick_body_iff] at h₁ h₂
  rw [h₁.2.2.2, h₂.2.2.2]

/-! ## pick_twice: bridge -/

/-- The call leaf `pick(lo, hi) == p`, read through a selection function. -/
theorem leaf_pick_twice_1_iff (sel : I32 × I32 → Result I32) (lo hi out p q : I32) :
    AnyDemo.spec.djinn_leaf_pick_twice_1 ⟨fun _ a0 a1 => sel (a0, a1)⟩ () lo hi out p q = ok true ↔
      sel (lo, hi) = ok p := by
  simp only [AnyDemo.spec.djinn_leaf_pick_twice_1]
  constructor
  · intro h
    cases hs : sel (lo, hi) with
    | ret r =>
      simp only [hs, bind_ok] at h
      simp [djinn_leaves] at h
      have : r = p := (IScalar.eq_equiv _ _).mpr h
      rw [this]
    | vis e k => simp [hs] at h
    | div => simp [hs] at h
  · intro h
    simp [h, djinn_leaves]

theorem leaf_pick_twice_1_total (sel : I32 × I32 → Result I32) (lo hi out p q : I32)
    (r : I32) (h : sel (lo, hi) = ok r) :
    ∃ r_, AnyDemo.spec.djinn_leaf_pick_twice_1 ⟨fun _ a0 a1 => sel (a0, a1)⟩ () lo hi out p q = ok r_ := by
  simp only [AnyDemo.spec.djinn_leaf_pick_twice_1]
  simp [h, djinn_leaves]

/-- The call leaf `pick(lo, hi) == q`, read through a selection function. -/
theorem leaf_pick_twice_2_iff (sel : I32 × I32 → Result I32) (lo hi out p q : I32) :
    AnyDemo.spec.djinn_leaf_pick_twice_2 ⟨fun _ a0 a1 => sel (a0, a1)⟩ () lo hi out p q = ok true ↔
      sel (lo, hi) = ok q := by
  simp only [AnyDemo.spec.djinn_leaf_pick_twice_2]
  constructor
  · intro h
    cases hs : sel (lo, hi) with
    | ret r =>
      simp only [hs, bind_ok] at h
      simp [djinn_leaves] at h
      have : r = q := (IScalar.eq_equiv _ _).mpr h
      rw [this]
    | vis e k => simp [hs] at h
    | div => simp [hs] at h
  · intro h
    simp [h, djinn_leaves]

theorem leaf_pick_twice_2_total (sel : I32 × I32 → Result I32) (lo hi out p q : I32)
    (r : I32) (h : sel (lo, hi) = ok r) :
    ∃ r_, AnyDemo.spec.djinn_leaf_pick_twice_2 ⟨fun _ a0 a1 => sel (a0, a1)⟩ () lo hi out p q = ok r_ := by
  simp only [AnyDemo.spec.djinn_leaf_pick_twice_2]
  simp [h, djinn_leaves]

/-- The relation of `pick_twice`, as a plain proposition over `pick_body`. -/
theorem pick_twice_body_iff (lo hi : I32) (pk pk1 : I32 → I32 → I32 → I32 → I32) (out : I32) :
    pick_twice_body lo hi pk pk1 out ↔
      lo.val ≤ hi.val ∧
      ∃ p q : I32, pick_body lo hi (pk lo hi) p ∧ pick_body lo hi (pk1 lo hi) q ∧ out.val = q.val := by
  simp only [pick_twice_body, pick_twice_pre, leaf_pick_twice_1_iff, leaf_pick_twice_2_iff, exists_sel_iff]
  simp [djinn_leaves]

/-! ## pick_twice -/

theorem pick_twice.unambiguous :
    ∀ (lo : I32) (hi : I32) (pick_k : I32 → I32 → I32 → I32 → I32) (pick_k_1 : I32 → I32 → I32 → I32 → I32) («o₁» : I32) («o₂» : I32),
      pick_twice_body lo hi pick_k pick_k_1 «o₁» → pick_twice_body lo hi pick_k pick_k_1 «o₂» → o₁ = o₂ := by
  intro lo hi pk pk1 o₁ o₂ h₁ h₂
  rw [pick_twice_body_iff] at h₁ h₂
  obtain ⟨_, p₁, q₁, _, hq₁, he₁⟩ := h₁
  obtain ⟨_, p₂, q₂, _, hq₂, he₂⟩ := h₂
  have hq := pick.unambiguous lo hi (pk1 lo hi) q₁ q₂ hq₁ hq₂
  subst hq
  exact (IScalar.eq_equiv _ _).mpr (by rw [he₁, he₂])

theorem pick_twice.ens_0 :
    ∀ (lo : I32) (hi : I32) (out : I32),
      pick_twice_spec lo hi out → (AnyDemo.spec.djinn_leaf_pick_twice_4 lo hi out) = ok true := by
  intro lo hi out ⟨pk, pk1, h⟩
  rw [pick_twice_body_iff] at h
  obtain ⟨_, p, q, _, hq, he⟩ := h
  rw [pick_body_iff] at hq
  obtain ⟨_, hlo, _, hqk⟩ := hq
  subst hqk
  simp [djinn_leaves]
  show (lo.val : ℤ) ≤ (out.val : ℤ)
  omega

theorem pick_twice.wf :
    ∀ (lo : I32) (hi : I32) (pick_k : I32 → I32 → I32 → I32 → I32) (pick_k_1 : I32 → I32 → I32 → I32 → I32) (out : I32),
      pick_twice_body lo hi pick_k pick_k_1 out →
      (∀ p : I32, ∀ q : I32, ((∃ (sel_pick : I32 × I32 → Result I32), Djinn.Vocab.Selects (fun a_ v_ => pick_body a_.1 a_.2 (pick_k lo hi) v_) sel_pick ∧ (AnyDemo.spec.djinn_leaf_pick_twice_1 ⟨fun _ a0 a1 => sel_pick (a0, a1)⟩ () lo hi out p q) = ok true) ∧ (∃ (sel_pick : I32 × I32 → Result I32), Djinn.Vocab.Selects (fun a_ v_ => pick_body a_.1 a_.2 (pick_k_1 lo hi) v_) sel_pick ∧ (AnyDemo.spec.djinn_leaf_pick_twice_2 ⟨fun _ a0 a1 => sel_pick (a0, a1)⟩ () lo hi out p q) = ok true) ∧ (AnyDemo.spec.djinn_leaf_pick_twice_3 lo hi out p q) = ok true) → ∀ sel_pick : I32 × I32 → Result I32, Djinn.Vocab.Selects (fun a_ v_ => pick_body a_.1 a_.2 (pick_k lo hi) v_) sel_pick → ∃ r_, (AnyDemo.spec.djinn_leaf_pick_twice_1 ⟨fun _ a0 a1 => sel_pick (a0, a1)⟩ () lo hi out p q) = ok r_) ∧
      (∀ p : I32, ∀ q : I32, ((∃ (sel_pick : I32 × I32 → Result I32), Djinn.Vocab.Selects (fun a_ v_ => pick_body a_.1 a_.2 (pick_k lo hi) v_) sel_pick ∧ (AnyDemo.spec.djinn_leaf_pick_twice_1 ⟨fun _ a0 a1 => sel_pick (a0, a1)⟩ () lo hi out p q) = ok true) ∧ (∃ (sel_pick : I32 × I32 → Result I32), Djinn.Vocab.Selects (fun a_ v_ => pick_body a_.1 a_.2 (pick_k_1 lo hi) v_) sel_pick ∧ (AnyDemo.spec.djinn_leaf_pick_twice_2 ⟨fun _ a0 a1 => sel_pick (a0, a1)⟩ () lo hi out p q) = ok true) ∧ (AnyDemo.spec.djinn_leaf_pick_twice_3 lo hi out p q) = ok true) → (∃ (sel_pick : I32 × I32 → Result I32), Djinn.Vocab.Selects (fun a_ v_ => pick_body a_.1 a_.2 (pick_k lo hi) v_) sel_pick ∧ (AnyDemo.spec.djinn_leaf_pick_twice_1 ⟨fun _ a0 a1 => sel_pick (a0, a1)⟩ () lo hi out p q) = ok true) → ∀ sel_pick : I32 × I32 → Result I32, Djinn.Vocab.Selects (fun a_ v_ => pick_body a_.1 a_.2 (pick_k_1 lo hi) v_) sel_pick → ∃ r_, (AnyDemo.spec.djinn_leaf_pick_twice_2 ⟨fun _ a0 a1 => sel_pick (a0, a1)⟩ () lo hi out p q) = ok r_) := by
  intro lo hi pk pk1 out _
  constructor
  · intro p q ⟨h1, _, _⟩ sel hsel
    simp only [leaf_pick_twice_1_iff, exists_sel_iff] at h1
    obtain ⟨r, hr⟩ := hsel.2 (lo, hi) ⟨_, h1⟩
    exact leaf_pick_twice_1_total sel lo hi out p q r hr
  · intro p q ⟨_, h2, _⟩ _ sel hsel
    simp only [leaf_pick_twice_2_iff, exists_sel_iff] at h2
    obtain ⟨r, hr⟩ := hsel.2 (lo, hi) ⟨_, h2⟩
    exact leaf_pick_twice_2_total sel lo hi out p q r hr

/-! ## checked_div: implementation -/

/-- The choice `msg`: the error message on division by zero (16 bytes ≥ 10). -/
def checked_div.msg (_a _b : U32) : String := "division by zero"

/-- The implementation realizes the relation with the choice `checked_div.msg`. -/
theorem checked_div.impl_body (a b : U32) :
    AnyDemo.spec.checked_div a b ⦃ out => checked_div_body a b checked_div.msg out ⦄ := by
  unfold AnyDemo.spec.checked_div AnyDemo.solution.checked_div
  split
  · rename_i hb
    subst hb
    have hs : alloc.string.String.Insts.CoreConvertFromShared0Str.from
        (toStr "division by zero" (by rw [show Aeneas.Std.U32.max = 4294967295 by scalar_tac]; decide +kernel)) = ok "division by zero" := by
      unfold alloc.string.String.Insts.CoreConvertFromShared0Str.from
      have hs : ofBytes (toStr "division by zero" (by rw [show Aeneas.Std.U32.max = 4294967295 by scalar_tac]; decide +kernel)).val = some "division by zero" := by
        decide +kernel
      rw [hs]
    rw [hs]
    simp only [bind_ok, WP.spec_ok]
    rw [checked_div_body_iff]
    refine ⟨fun _ => ⟨?_, rfl⟩, fun h => absurd (by simp) h⟩
    simp only [checked_div.msg]
    decide
  · rename_i hb
    have hbval : b.val ≠ 0 := by scalar_tac
    step as ⟨q, hq⟩
    rw [checked_div_body_iff]
    exact ⟨fun h => absurd h hbval, fun _ => ⟨q, hq, rfl⟩⟩

theorem checked_div.impl_correct :
    ∀ (a : U32) (b : U32), checked_div_pre a b →
      AnyDemo.spec.checked_div a b ⦃ out => checked_div_spec a b out ⦄ := by
  intro a b _
  apply WP.spec_mono (checked_div.impl_body a b)
  intro out h
  exact ⟨checked_div.msg, h⟩

/-! ## safe_div: implementation -/

/-- The inherited choices: both calls of `checked_div` use its message. -/
def safe_div.checked_div_msg (_a _b : U32) : U32 → U32 → String := checked_div.msg
def safe_div.checked_div_msg_1 (_a _b : U32) : U32 → U32 → String := checked_div.msg

theorem safe_div.impl_correct :
    ∀ (a : U32) (b : U32), safe_div_pre a b →
      AnyDemo.spec.safe_div a b ⦃ out => safe_div_spec a b out ⦄ := by
  intro a b _
  have hc := checked_div.impl_body a b
  unfold AnyDemo.spec.checked_div at hc
  unfold AnyDemo.spec.safe_div AnyDemo.solution.safe_div
  rw [WP.spec_equiv_exists] at hc
  obtain ⟨r, hr, hm⟩ := hc
  have hm' := hm
  rw [checked_div_body_iff] at hm'
  rw [hr, bind_ok]
  cases r with
  | Ok q =>
    simp only [WP.spec_ok]
    refine ⟨safe_div.checked_div_msg, safe_div.checked_div_msg_1, ?_⟩
    rw [safe_div_body_iff]
    constructor
    · intro hb
      exact absurd (hm'.1 hb).2 (by simp)
    · intro _
      exact hm
  | Err s =>
    simp only [WP.spec_ok]
    refine ⟨safe_div.checked_div_msg, safe_div.checked_div_msg_1, ?_⟩
    rw [safe_div_body_iff]
    constructor
    · intro _
      exact ⟨⟨s, hm⟩, by simp⟩
    · intro hb
      obtain ⟨_, _, h⟩ := hm'.2 hb
      cases h

/-! ## pick: implementation -/

/-- The choice `k`: the lower bound. -/
def pick.k (lo _hi : I32) : I32 := lo

/-- The implementation realizes the relation with the choice `pick.k`. -/
theorem pick.impl_body (lo hi : I32) (hpre : pick_pre lo hi) :
    AnyDemo.spec.pick lo hi ⦃ out => pick_body lo hi pick.k out ⦄ := by
  unfold AnyDemo.spec.pick AnyDemo.solution.pick
  simp only [WP.spec_ok]
  rw [pick_body_iff]
  rw [pick_pre_iff] at hpre
  exact ⟨hpre, _root_.le_refl _, hpre, rfl⟩

theorem pick.impl_correct :
    ∀ (lo : I32) (hi : I32), pick_pre lo hi →
      AnyDemo.spec.pick lo hi ⦃ out => pick_spec lo hi out ⦄ := by
  intro lo hi hpre
  apply WP.spec_mono (pick.impl_body lo hi hpre)
  intro out h
  exact ⟨pick.k, h⟩

/-! ## pick_twice: implementation -/

/-- The inherited choices: both calls of `pick` use its choice. -/
def pick_twice.pick_k (_lo _hi : I32) : I32 → I32 → I32 := pick.k
def pick_twice.pick_k_1 (_lo _hi : I32) : I32 → I32 → I32 := pick.k

theorem pick_twice.impl_correct :
    ∀ (lo : I32) (hi : I32), pick_twice_pre lo hi →
      AnyDemo.spec.pick_twice lo hi ⦃ out => pick_twice_spec lo hi out ⦄ := by
  intro lo hi hpre
  rw [pick_twice_pre_iff] at hpre
  have hpre' : pick_pre lo hi := (pick_pre_iff lo hi).mpr hpre
  have hp := pick.impl_body lo hi hpre'
  unfold AnyDemo.spec.pick at hp
  unfold AnyDemo.spec.pick_twice AnyDemo.solution.pick_twice
  apply WP.spec_mono hp
  intro out hout
  refine ⟨pick_twice.pick_k, pick_twice.pick_k_1, ?_⟩
  rw [pick_twice_body_iff]
  exact ⟨hpre, out, out, hout, hout, rfl⟩

/-! ## shrink: implementation -/

/-- The choice `w`: every element becomes `0`, which is `≤ v[i]`. -/
def shrink.w (_v : Aeneas.Std.Slice U8) (_i : ℤ) : U8 := 0#u8

def shrink.Inv (v : Aeneas.Std.Slice U8) (out : alloc.vec.Vec U8) (i : Usize) : Prop :=
  i.val ≤ v.val.length ∧ out.val = List.replicate i.val 0#u8

theorem shrink.loop_body (v : Aeneas.Std.Slice U8) (out : alloc.vec.Vec U8)
    (i : Usize) (hinv : shrink.Inv v out i) :
    AnyDemo.solution.shrink_loop.body v out i ⦃ r =>
      match r with
      | .done out' => out'.val = List.replicate v.val.length 0#u8
      | .cont x => shrink.Inv v x.1 x.2 ∧ v.val.length - x.2.val < v.val.length - i.val ⦄ := by
  obtain ⟨hi, hout⟩ := hinv
  unfold AnyDemo.solution.shrink_loop.body
  step*
  all_goals simp_all [shrink.Inv, List.replicate_succ']
  all_goals scalar_tac

@[step]
theorem shrink.loop_spec (v : Aeneas.Std.Slice U8) (out : alloc.vec.Vec U8)
    (i : Usize) (hinv : shrink.Inv v out i) :
    AnyDemo.solution.shrink_loop v out i ⦃ out' => out'.val = List.replicate v.val.length 0#u8 ⦄ := by
  unfold AnyDemo.solution.shrink_loop
  apply loop.spec_decr_nat (fun (_, i) => v.val.length - i.val)
    (fun (out, i) => shrink.Inv v out i)
  · rintro ⟨out', i'⟩ hinv'
    apply WP.spec_mono (shrink.loop_body v out' i' hinv')
    intro r hr
    cases r <;> exact hr
  · exact hinv

theorem shrink.impl_correct :
    ∀ (v : Aeneas.Std.Slice U8), shrink_pre v →
      AnyDemo.spec.shrink v ⦃ out => shrink_spec v out ⦄ := by
  intro v _
  unfold AnyDemo.spec.shrink AnyDemo.solution.shrink
  have hinv : shrink.Inv v (alloc.vec.Vec.new U8) 0#usize := by
    simp [shrink.Inv, alloc.vec.Vec.new]
  apply WP.spec_mono (shrink.loop_spec v _ _ hinv)
  intro out hout
  refine ⟨shrink.w, ?_⟩
  rw [shrink_body_iff]
  refine ⟨by simp [hout], fun i hi => ⟨by simp [shrink.w], ?_⟩⟩
  rw [hout, getElem!_pos _ _ (by simp; omega)]
  simp [shrink.w]

end AnyDemo.Proofs
