/- Specification obligations and refinement proofs for the optimal LZ77 encoder.
   The bridge lemmas (each relation as a plain proposition) live in `Lz77.Proofs.Leaves`. -/
import Aeneas
import Lz77.Spec
import Lz77.Vocab
import Lz77.Code.Funs
import Lz77.Proofs.Leaves

open Aeneas Std Result
open Lz77.Spec
open Djinn.Vocab

namespace Lz77.Proofs

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false

/-! ## Helpers for well-formedness goals -/

@[simp] theorem ite_ok_exists {α : Type} {c : Prop} [Decidable c] (a b : α) :
    ∃ r, (if c then ok a else ok b) = ok r := by
  split <;> exact ⟨_, rfl⟩

theorem mincost_exists' (n : ℤ) (s : Aeneas.Std.Slice U8) (h : 0 ≤ n ∧ n ≤ s.val.length) :
    ∃ k, mincost_spec n s k := mincost_exists n s h.1 h.2

/-! ## copies -/

theorem copies.wf :
    ∀ (l : ℤ) (s : Aeneas.Std.Slice U8) (j : ℤ) (d : ℤ) (b : Bool),
      copies_spec l s j d b →
      ∀ sel_copies : ℤ × (Aeneas.Std.Slice U8) × ℤ × ℤ → Result Bool, Djinn.Vocab.Selects (fun a_ v_ => ∃ _ : Djinn.Vocab.measure (Lz77.spec.djinn_leaf_copies_0 a_.1 a_.2.1 a_.2.2.1 a_.2.2.2) < Djinn.Vocab.measure (Lz77.spec.djinn_leaf_copies_0 l s j d), copies_spec a_.1 a_.2.1 a_.2.2.1 a_.2.2.2 v_) sel_copies → ∃ r_, (Lz77.spec.djinn_leaf_copies_2 ⟨fun _ a0 a1 a2 a3 => sel_copies (a0, a1, a2, a3)⟩ () l s j d b) = ok r_ := by
  intro l s j d b h sel hsel
  rw [copies_spec_iff] at h
  obtain ⟨hpre, -⟩ := h
  by_cases hl : l = 0
  · simp [djinn_leaves, hl]
  · have h0 : 0 ≤ j ∧ j.toNat < s.val.length := by omega
    have h1 : 0 ≤ j - d ∧ (j - d).toNat < s.val.length := by omega
    simp only [Lz77.spec.djinn_leaf_copies_2, ghost_at_eq]
    simp [djinn_leaves, bind_ok_iff', hl, h0, h1, h0.1, h0.2, h1.1, h1.2, -Bool.exists_bool]
    split_ifs
    · obtain ⟨v, hv⟩ := copies_exists (l - 1) s (j + 1) d (by omega)
      exact ⟨by omega, hsel.2 (l - 1, s, j + 1, d) ⟨v, by show (l - 1).toNat < l.toNat; omega, hv⟩⟩
    · exact ⟨by omega, false, rfl⟩

/-! ## ismatch -/

theorem ismatch.wf :
    ∀ (s : Aeneas.Std.Slice U8) (j : ℤ) (d : ℤ) (l : ℤ) (b : Bool),
      ismatch_spec s j d l b →
      ∀ sel_copies : ℤ × (Aeneas.Std.Slice U8) × ℤ × ℤ → Result Bool, Djinn.Vocab.Selects (fun a_ v_ => copies_spec a_.1 a_.2.1 a_.2.2.1 a_.2.2.2 v_) sel_copies → ∃ r_, (Lz77.spec.djinn_leaf_ismatch_1 ⟨fun _ a0 a1 a2 a3 => sel_copies (a0, a1, a2, a3)⟩ () s j d l b) = ok r_ := by
  intro s j d l b h sel hsel
  simp [djinn_leaves, bind_ok_iff', global_simps, spec.djinn_ghost_copies.Z, -Bool.exists_bool]
  split_ifs with h1 h2 h3 h4 h5 h6
  · exact hsel.2 (l, s, j, d) (copies_exists l s j d ⟨by omega, h1, h3, h6⟩)
  all_goals exact ⟨_, rfl⟩

/-! ## toklen -/

theorem toklen.unambiguous :
    ∀ (t : Lz77.spec.Token) («o₁» : U32) («o₂» : U32),
      toklen_spec t «o₁» → toklen_spec t «o₂» → o₁ = o₂ := by
  intro t a b ha hb
  rw [toklen_iff] at ha hb
  exact ha.trans hb.symm

/-! ## encoded -/

theorem encoded.wf :
    ∀ (ts : Aeneas.Std.Slice Lz77.spec.Token) (m : ℤ),
      encoded_spec ts m →
      ∀ b_0 : Bool, (Lz77.spec.djinn_leaf_encoded_1 ts m) = ok b_0 → b_0 = false → ∀ sel_encoded : (Aeneas.Std.Slice Lz77.spec.Token) → Result ℤ, Djinn.Vocab.Selects (fun a_ v_ => ∃ _ : Djinn.Vocab.measure (Lz77.spec.djinn_leaf_encoded_0 a_) < Djinn.Vocab.measure (Lz77.spec.djinn_leaf_encoded_0 ts), encoded_spec a_ v_) sel_encoded → ∀ sel_toklen : Lz77.spec.Token → Result U32, Djinn.Vocab.Selects (fun a_ v_ => toklen_spec a_ v_) sel_toklen → ∃ r_, (Lz77.spec.djinn_leaf_encoded_3 ⟨fun _ a0 => sel_encoded (a0)⟩ ⟨fun _ a0 => sel_toklen (a0)⟩ () () ts m) = ok r_ := by
  intro ts m h b0 hb0 hf sel_e hsel_e sel_t hsel_t
  subst hf
  simp [djinn_leaves, -List.length_eq_zero_iff] at hb0
  have h1 : 1 ≤ ts.val.length := by omega
  have hlt : ts.val.length - 1 < ts.val.length := by omega
  have hm : Djinn.Vocab.measure (Lz77.spec.djinn_leaf_encoded_0 (Slice.prefix ts (ts.val.length - 1))) <
      Djinn.Vocab.measure (Lz77.spec.djinn_leaf_encoded_0 ts) := by
    rw [measure_encoded_0, measure_encoded_0, Slice.prefix_val, List.length_take]; omega
  obtain ⟨y, hy⟩ := hsel_e.2 (Slice.prefix ts (ts.val.length - 1))
    ⟨byteCount (Slice.prefix ts (ts.val.length - 1)).val, hm, (encoded_iff _ _).2 rfl⟩
  obtain ⟨y2, hy2⟩ := hsel_t.2 (ts.val[ts.val.length - 1]'hlt) ⟨_, (toklen_iff _ _).2 rfl⟩
  simp only [Lz77.spec.djinn_leaf_encoded_3, ghost_at_eq]
  simp [djinn_leaves, bind_ok_iff', h1, hlt, Slice.from_take_eq_prefix, hy, -Bool.exists_bool]
  exact ⟨y2, hy2⟩

/-! ## decode -/

theorem decode.wf :
    ∀ (ts : Aeneas.Std.Slice Lz77.spec.Token) (s : alloc.vec.Vec U8),
      decode_spec ts s →
      (∀ b_0 : Bool, (Lz77.spec.djinn_leaf_decode_1 ts (alloc.vec.Vec.deref s)) = ok b_0 → b_0 = false → ∀ p : (Aeneas.Std.Slice U8), ((∃ (sel_decode : (Aeneas.Std.Slice Lz77.spec.Token) → Result (alloc.vec.Vec U8)), Djinn.Vocab.Selects (fun a_ v_ => ∃ _ : Djinn.Vocab.measure (Lz77.spec.djinn_leaf_decode_0 a_) < Djinn.Vocab.measure (Lz77.spec.djinn_leaf_decode_0 ts), decode_spec a_ v_) sel_decode ∧ (Lz77.spec.djinn_leaf_decode_3 ⟨fun _ a0 => sel_decode (a0)⟩ () ts (alloc.vec.Vec.deref s) p) = ok true) ∧ (∃ (v_1 : Lz77.spec.Token), (Lz77.spec.djinn_leaf_decode_4 ts (alloc.vec.Vec.deref s) p) = ok v_1 ∧ (match v_1 with | .Lit ch_0 => ((Lz77.spec.djinn_leaf_decode_5 ts (alloc.vec.Vec.deref s) p ch_0) = ok true ∧ (Lz77.spec.djinn_leaf_decode_6 ts (alloc.vec.Vec.deref s) p ch_0) = ok true ∧ (Lz77.spec.djinn_leaf_decode_7 ts (alloc.vec.Vec.deref s) p ch_0) = ok true) | .Match dist_0 len_1 => ((Lz77.spec.djinn_leaf_decode_8 ts (alloc.vec.Vec.deref s) p dist_0 len_1) = ok true ∧ (Lz77.spec.djinn_leaf_decode_9 ts (alloc.vec.Vec.deref s) p dist_0 len_1) = ok true ∧ (Lz77.spec.djinn_leaf_decode_10 ts (alloc.vec.Vec.deref s) p dist_0 len_1) = ok true ∧ (Lz77.spec.djinn_leaf_decode_11 ts (alloc.vec.Vec.deref s) p dist_0 len_1) = ok true ∧ (∃ (v_2 : ℤ), (Lz77.spec.djinn_leaf_decode_12 ts (alloc.vec.Vec.deref s) p dist_0 len_1) = ok v_2 ∧ (∃ (v_3 : ℤ), (Lz77.spec.djinn_leaf_decode_13 ts (alloc.vec.Vec.deref s) p dist_0 len_1) = ok v_3 ∧ (∀ k : ℤ, v_2 ≤ k → k < v_3 → (Lz77.spec.djinn_leaf_decode_14 ts (alloc.vec.Vec.deref s) p dist_0 len_1 k) = ok true))))))) → ∀ sel_decode : (Aeneas.Std.Slice Lz77.spec.Token) → Result (alloc.vec.Vec U8), Djinn.Vocab.Selects (fun a_ v_ => ∃ _ : Djinn.Vocab.measure (Lz77.spec.djinn_leaf_decode_0 a_) < Djinn.Vocab.measure (Lz77.spec.djinn_leaf_decode_0 ts), decode_spec a_ v_) sel_decode → ∃ r_, (Lz77.spec.djinn_leaf_decode_3 ⟨fun _ a0 => sel_decode (a0)⟩ () ts (alloc.vec.Vec.deref s) p) = ok r_) ∧
      (∀ b_0 : Bool, (Lz77.spec.djinn_leaf_decode_1 ts (alloc.vec.Vec.deref s)) = ok b_0 → b_0 = false → ∀ p : (Aeneas.Std.Slice U8), ((∃ (sel_decode : (Aeneas.Std.Slice Lz77.spec.Token) → Result (alloc.vec.Vec U8)), Djinn.Vocab.Selects (fun a_ v_ => ∃ _ : Djinn.Vocab.measure (Lz77.spec.djinn_leaf_decode_0 a_) < Djinn.Vocab.measure (Lz77.spec.djinn_leaf_decode_0 ts), decode_spec a_ v_) sel_decode ∧ (Lz77.spec.djinn_leaf_decode_3 ⟨fun _ a0 => sel_decode (a0)⟩ () ts (alloc.vec.Vec.deref s) p) = ok true) ∧ (∃ (v_1 : Lz77.spec.Token), (Lz77.spec.djinn_leaf_decode_4 ts (alloc.vec.Vec.deref s) p) = ok v_1 ∧ (match v_1 with | .Lit ch_0 => ((Lz77.spec.djinn_leaf_decode_5 ts (alloc.vec.Vec.deref s) p ch_0) = ok true ∧ (Lz77.spec.djinn_leaf_decode_6 ts (alloc.vec.Vec.deref s) p ch_0) = ok true ∧ (Lz77.spec.djinn_leaf_decode_7 ts (alloc.vec.Vec.deref s) p ch_0) = ok true) | .Match dist_0 len_1 => ((Lz77.spec.djinn_leaf_decode_8 ts (alloc.vec.Vec.deref s) p dist_0 len_1) = ok true ∧ (Lz77.spec.djinn_leaf_decode_9 ts (alloc.vec.Vec.deref s) p dist_0 len_1) = ok true ∧ (Lz77.spec.djinn_leaf_decode_10 ts (alloc.vec.Vec.deref s) p dist_0 len_1) = ok true ∧ (Lz77.spec.djinn_leaf_decode_11 ts (alloc.vec.Vec.deref s) p dist_0 len_1) = ok true ∧ (∃ (v_2 : ℤ), (Lz77.spec.djinn_leaf_decode_12 ts (alloc.vec.Vec.deref s) p dist_0 len_1) = ok v_2 ∧ (∃ (v_3 : ℤ), (Lz77.spec.djinn_leaf_decode_13 ts (alloc.vec.Vec.deref s) p dist_0 len_1) = ok v_3 ∧ (∀ k : ℤ, v_2 ≤ k → k < v_3 → (Lz77.spec.djinn_leaf_decode_14 ts (alloc.vec.Vec.deref s) p dist_0 len_1 k) = ok true))))))) → (∃ (sel_decode : (Aeneas.Std.Slice Lz77.spec.Token) → Result (alloc.vec.Vec U8)), Djinn.Vocab.Selects (fun a_ v_ => ∃ _ : Djinn.Vocab.measure (Lz77.spec.djinn_leaf_decode_0 a_) < Djinn.Vocab.measure (Lz77.spec.djinn_leaf_decode_0 ts), decode_spec a_ v_) sel_decode ∧ (Lz77.spec.djinn_leaf_decode_3 ⟨fun _ a0 => sel_decode (a0)⟩ () ts (alloc.vec.Vec.deref s) p) = ok true) → ∃ r_, (Lz77.spec.djinn_leaf_decode_4 ts (alloc.vec.Vec.deref s) p) = ok r_) ∧
      (∀ b_0 : Bool, (Lz77.spec.djinn_leaf_decode_1 ts (alloc.vec.Vec.deref s)) = ok b_0 → b_0 = false → ∀ p : (Aeneas.Std.Slice U8), ((∃ (sel_decode : (Aeneas.Std.Slice Lz77.spec.Token) → Result (alloc.vec.Vec U8)), Djinn.Vocab.Selects (fun a_ v_ => ∃ _ : Djinn.Vocab.measure (Lz77.spec.djinn_leaf_decode_0 a_) < Djinn.Vocab.measure (Lz77.spec.djinn_leaf_decode_0 ts), decode_spec a_ v_) sel_decode ∧ (Lz77.spec.djinn_leaf_decode_3 ⟨fun _ a0 => sel_decode (a0)⟩ () ts (alloc.vec.Vec.deref s) p) = ok true) ∧ (∃ (v_1 : Lz77.spec.Token), (Lz77.spec.djinn_leaf_decode_4 ts (alloc.vec.Vec.deref s) p) = ok v_1 ∧ (match v_1 with | .Lit ch_0 => ((Lz77.spec.djinn_leaf_decode_5 ts (alloc.vec.Vec.deref s) p ch_0) = ok true ∧ (Lz77.spec.djinn_leaf_decode_6 ts (alloc.vec.Vec.deref s) p ch_0) = ok true ∧ (Lz77.spec.djinn_leaf_decode_7 ts (alloc.vec.Vec.deref s) p ch_0) = ok true) | .Match dist_0 len_1 => ((Lz77.spec.djinn_leaf_decode_8 ts (alloc.vec.Vec.deref s) p dist_0 len_1) = ok true ∧ (Lz77.spec.djinn_leaf_decode_9 ts (alloc.vec.Vec.deref s) p dist_0 len_1) = ok true ∧ (Lz77.spec.djinn_leaf_decode_10 ts (alloc.vec.Vec.deref s) p dist_0 len_1) = ok true ∧ (Lz77.spec.djinn_leaf_decode_11 ts (alloc.vec.Vec.deref s) p dist_0 len_1) = ok true ∧ (∃ (v_2 : ℤ), (Lz77.spec.djinn_leaf_decode_12 ts (alloc.vec.Vec.deref s) p dist_0 len_1) = ok v_2 ∧ (∃ (v_3 : ℤ), (Lz77.spec.djinn_leaf_decode_13 ts (alloc.vec.Vec.deref s) p dist_0 len_1) = ok v_3 ∧ (∀ k : ℤ, v_2 ≤ k → k < v_3 → (Lz77.spec.djinn_leaf_decode_14 ts (alloc.vec.Vec.deref s) p dist_0 len_1 k) = ok true))))))) → (∃ (sel_decode : (Aeneas.Std.Slice Lz77.spec.Token) → Result (alloc.vec.Vec U8)), Djinn.Vocab.Selects (fun a_ v_ => ∃ _ : Djinn.Vocab.measure (Lz77.spec.djinn_leaf_decode_0 a_) < Djinn.Vocab.measure (Lz77.spec.djinn_leaf_decode_0 ts), decode_spec a_ v_) sel_decode ∧ (Lz77.spec.djinn_leaf_decode_3 ⟨fun _ a0 => sel_decode (a0)⟩ () ts (alloc.vec.Vec.deref s) p) = ok true) → ∀ v_1 : Lz77.spec.Token, (Lz77.spec.djinn_leaf_decode_4 ts (alloc.vec.Vec.deref s) p) = ok v_1 → (match v_1 with | .Lit ch_0 => (Lz77.spec.djinn_leaf_decode_5 ts (alloc.vec.Vec.deref s) p ch_0) = ok true → ∃ r_, (Lz77.spec.djinn_leaf_decode_6 ts (alloc.vec.Vec.deref s) p ch_0) = ok r_ | _ => True)) ∧
      (∀ b_0 : Bool, (Lz77.spec.djinn_leaf_decode_1 ts (alloc.vec.Vec.deref s)) = ok b_0 → b_0 = false → ∀ p : (Aeneas.Std.Slice U8), ((∃ (sel_decode : (Aeneas.Std.Slice Lz77.spec.Token) → Result (alloc.vec.Vec U8)), Djinn.Vocab.Selects (fun a_ v_ => ∃ _ : Djinn.Vocab.measure (Lz77.spec.djinn_leaf_decode_0 a_) < Djinn.Vocab.measure (Lz77.spec.djinn_leaf_decode_0 ts), decode_spec a_ v_) sel_decode ∧ (Lz77.spec.djinn_leaf_decode_3 ⟨fun _ a0 => sel_decode (a0)⟩ () ts (alloc.vec.Vec.deref s) p) = ok true) ∧ (∃ (v_1 : Lz77.spec.Token), (Lz77.spec.djinn_leaf_decode_4 ts (alloc.vec.Vec.deref s) p) = ok v_1 ∧ (match v_1 with | .Lit ch_0 => ((Lz77.spec.djinn_leaf_decode_5 ts (alloc.vec.Vec.deref s) p ch_0) = ok true ∧ (Lz77.spec.djinn_leaf_decode_6 ts (alloc.vec.Vec.deref s) p ch_0) = ok true ∧ (Lz77.spec.djinn_leaf_decode_7 ts (alloc.vec.Vec.deref s) p ch_0) = ok true) | .Match dist_0 len_1 => ((Lz77.spec.djinn_leaf_decode_8 ts (alloc.vec.Vec.deref s) p dist_0 len_1) = ok true ∧ (Lz77.spec.djinn_leaf_decode_9 ts (alloc.vec.Vec.deref s) p dist_0 len_1) = ok true ∧ (Lz77.spec.djinn_leaf_decode_10 ts (alloc.vec.Vec.deref s) p dist_0 len_1) = ok true ∧ (Lz77.spec.djinn_leaf_decode_11 ts (alloc.vec.Vec.deref s) p dist_0 len_1) = ok true ∧ (∃ (v_2 : ℤ), (Lz77.spec.djinn_leaf_decode_12 ts (alloc.vec.Vec.deref s) p dist_0 len_1) = ok v_2 ∧ (∃ (v_3 : ℤ), (Lz77.spec.djinn_leaf_decode_13 ts (alloc.vec.Vec.deref s) p dist_0 len_1) = ok v_3 ∧ (∀ k : ℤ, v_2 ≤ k → k < v_3 → (Lz77.spec.djinn_leaf_decode_14 ts (alloc.vec.Vec.deref s) p dist_0 len_1 k) = ok true))))))) → (∃ (sel_decode : (Aeneas.Std.Slice Lz77.spec.Token) → Result (alloc.vec.Vec U8)), Djinn.Vocab.Selects (fun a_ v_ => ∃ _ : Djinn.Vocab.measure (Lz77.spec.djinn_leaf_decode_0 a_) < Djinn.Vocab.measure (Lz77.spec.djinn_leaf_decode_0 ts), decode_spec a_ v_) sel_decode ∧ (Lz77.spec.djinn_leaf_decode_3 ⟨fun _ a0 => sel_decode (a0)⟩ () ts (alloc.vec.Vec.deref s) p) = ok true) → ∀ v_1 : Lz77.spec.Token, (Lz77.spec.djinn_leaf_decode_4 ts (alloc.vec.Vec.deref s) p) = ok v_1 → (match v_1 with | .Lit ch_0 => (Lz77.spec.djinn_leaf_decode_5 ts (alloc.vec.Vec.deref s) p ch_0) = ok true → (Lz77.spec.djinn_leaf_decode_6 ts (alloc.vec.Vec.deref s) p ch_0) = ok true → ∃ r_, (Lz77.spec.djinn_leaf_decode_7 ts (alloc.vec.Vec.deref s) p ch_0) = ok r_ | _ => True)) ∧
      (∀ b_0 : Bool, (Lz77.spec.djinn_leaf_decode_1 ts (alloc.vec.Vec.deref s)) = ok b_0 → b_0 = false → ∀ p : (Aeneas.Std.Slice U8), ((∃ (sel_decode : (Aeneas.Std.Slice Lz77.spec.Token) → Result (alloc.vec.Vec U8)), Djinn.Vocab.Selects (fun a_ v_ => ∃ _ : Djinn.Vocab.measure (Lz77.spec.djinn_leaf_decode_0 a_) < Djinn.Vocab.measure (Lz77.spec.djinn_leaf_decode_0 ts), decode_spec a_ v_) sel_decode ∧ (Lz77.spec.djinn_leaf_decode_3 ⟨fun _ a0 => sel_decode (a0)⟩ () ts (alloc.vec.Vec.deref s) p) = ok true) ∧ (∃ (v_1 : Lz77.spec.Token), (Lz77.spec.djinn_leaf_decode_4 ts (alloc.vec.Vec.deref s) p) = ok v_1 ∧ (match v_1 with | .Lit ch_0 => ((Lz77.spec.djinn_leaf_decode_5 ts (alloc.vec.Vec.deref s) p ch_0) = ok true ∧ (Lz77.spec.djinn_leaf_decode_6 ts (alloc.vec.Vec.deref s) p ch_0) = ok true ∧ (Lz77.spec.djinn_leaf_decode_7 ts (alloc.vec.Vec.deref s) p ch_0) = ok true) | .Match dist_0 len_1 => ((Lz77.spec.djinn_leaf_decode_8 ts (alloc.vec.Vec.deref s) p dist_0 len_1) = ok true ∧ (Lz77.spec.djinn_leaf_decode_9 ts (alloc.vec.Vec.deref s) p dist_0 len_1) = ok true ∧ (Lz77.spec.djinn_leaf_decode_10 ts (alloc.vec.Vec.deref s) p dist_0 len_1) = ok true ∧ (Lz77.spec.djinn_leaf_decode_11 ts (alloc.vec.Vec.deref s) p dist_0 len_1) = ok true ∧ (∃ (v_2 : ℤ), (Lz77.spec.djinn_leaf_decode_12 ts (alloc.vec.Vec.deref s) p dist_0 len_1) = ok v_2 ∧ (∃ (v_3 : ℤ), (Lz77.spec.djinn_leaf_decode_13 ts (alloc.vec.Vec.deref s) p dist_0 len_1) = ok v_3 ∧ (∀ k : ℤ, v_2 ≤ k → k < v_3 → (Lz77.spec.djinn_leaf_decode_14 ts (alloc.vec.Vec.deref s) p dist_0 len_1 k) = ok true))))))) → (∃ (sel_decode : (Aeneas.Std.Slice Lz77.spec.Token) → Result (alloc.vec.Vec U8)), Djinn.Vocab.Selects (fun a_ v_ => ∃ _ : Djinn.Vocab.measure (Lz77.spec.djinn_leaf_decode_0 a_) < Djinn.Vocab.measure (Lz77.spec.djinn_leaf_decode_0 ts), decode_spec a_ v_) sel_decode ∧ (Lz77.spec.djinn_leaf_decode_3 ⟨fun _ a0 => sel_decode (a0)⟩ () ts (alloc.vec.Vec.deref s) p) = ok true) → ∀ v_1 : Lz77.spec.Token, (Lz77.spec.djinn_leaf_decode_4 ts (alloc.vec.Vec.deref s) p) = ok v_1 → (match v_1 with | .Lit ch_0 => True | .Match dist_0 len_1 => (Lz77.spec.djinn_leaf_decode_8 ts (alloc.vec.Vec.deref s) p dist_0 len_1) = ok true → (Lz77.spec.djinn_leaf_decode_9 ts (alloc.vec.Vec.deref s) p dist_0 len_1) = ok true → (Lz77.spec.djinn_leaf_decode_10 ts (alloc.vec.Vec.deref s) p dist_0 len_1) = ok true → ∃ r_, (Lz77.spec.djinn_leaf_decode_11 ts (alloc.vec.Vec.deref s) p dist_0 len_1) = ok r_)) ∧
      (∀ b_0 : Bool, (Lz77.spec.djinn_leaf_decode_1 ts (alloc.vec.Vec.deref s)) = ok b_0 → b_0 = false → ∀ p : (Aeneas.Std.Slice U8), ((∃ (sel_decode : (Aeneas.Std.Slice Lz77.spec.Token) → Result (alloc.vec.Vec U8)), Djinn.Vocab.Selects (fun a_ v_ => ∃ _ : Djinn.Vocab.measure (Lz77.spec.djinn_leaf_decode_0 a_) < Djinn.Vocab.measure (Lz77.spec.djinn_leaf_decode_0 ts), decode_spec a_ v_) sel_decode ∧ (Lz77.spec.djinn_leaf_decode_3 ⟨fun _ a0 => sel_decode (a0)⟩ () ts (alloc.vec.Vec.deref s) p) = ok true) ∧ (∃ (v_1 : Lz77.spec.Token), (Lz77.spec.djinn_leaf_decode_4 ts (alloc.vec.Vec.deref s) p) = ok v_1 ∧ (match v_1 with | .Lit ch_0 => ((Lz77.spec.djinn_leaf_decode_5 ts (alloc.vec.Vec.deref s) p ch_0) = ok true ∧ (Lz77.spec.djinn_leaf_decode_6 ts (alloc.vec.Vec.deref s) p ch_0) = ok true ∧ (Lz77.spec.djinn_leaf_decode_7 ts (alloc.vec.Vec.deref s) p ch_0) = ok true) | .Match dist_0 len_1 => ((Lz77.spec.djinn_leaf_decode_8 ts (alloc.vec.Vec.deref s) p dist_0 len_1) = ok true ∧ (Lz77.spec.djinn_leaf_decode_9 ts (alloc.vec.Vec.deref s) p dist_0 len_1) = ok true ∧ (Lz77.spec.djinn_leaf_decode_10 ts (alloc.vec.Vec.deref s) p dist_0 len_1) = ok true ∧ (Lz77.spec.djinn_leaf_decode_11 ts (alloc.vec.Vec.deref s) p dist_0 len_1) = ok true ∧ (∃ (v_2 : ℤ), (Lz77.spec.djinn_leaf_decode_12 ts (alloc.vec.Vec.deref s) p dist_0 len_1) = ok v_2 ∧ (∃ (v_3 : ℤ), (Lz77.spec.djinn_leaf_decode_13 ts (alloc.vec.Vec.deref s) p dist_0 len_1) = ok v_3 ∧ (∀ k : ℤ, v_2 ≤ k → k < v_3 → (Lz77.spec.djinn_leaf_decode_14 ts (alloc.vec.Vec.deref s) p dist_0 len_1 k) = ok true))))))) → (∃ (sel_decode : (Aeneas.Std.Slice Lz77.spec.Token) → Result (alloc.vec.Vec U8)), Djinn.Vocab.Selects (fun a_ v_ => ∃ _ : Djinn.Vocab.measure (Lz77.spec.djinn_leaf_decode_0 a_) < Djinn.Vocab.measure (Lz77.spec.djinn_leaf_decode_0 ts), decode_spec a_ v_) sel_decode ∧ (Lz77.spec.djinn_leaf_decode_3 ⟨fun _ a0 => sel_decode (a0)⟩ () ts (alloc.vec.Vec.deref s) p) = ok true) → ∀ v_1 : Lz77.spec.Token, (Lz77.spec.djinn_leaf_decode_4 ts (alloc.vec.Vec.deref s) p) = ok v_1 → (match v_1 with | .Lit ch_0 => True | .Match dist_0 len_1 => (Lz77.spec.djinn_leaf_decode_8 ts (alloc.vec.Vec.deref s) p dist_0 len_1) = ok true → (Lz77.spec.djinn_leaf_decode_9 ts (alloc.vec.Vec.deref s) p dist_0 len_1) = ok true → (Lz77.spec.djinn_leaf_decode_10 ts (alloc.vec.Vec.deref s) p dist_0 len_1) = ok true → (Lz77.spec.djinn_leaf_decode_11 ts (alloc.vec.Vec.deref s) p dist_0 len_1) = ok true → ∀ v_2 : ℤ, (Lz77.spec.djinn_leaf_decode_12 ts (alloc.vec.Vec.deref s) p dist_0 len_1) = ok v_2 → ∀ v_3 : ℤ, (Lz77.spec.djinn_leaf_decode_13 ts (alloc.vec.Vec.deref s) p dist_0 len_1) = ok v_3 → ∀ k : ℤ, v_2 ≤ k → k < v_3 → ∃ r_, (Lz77.spec.djinn_leaf_decode_14 ts (alloc.vec.Vec.deref s) p dist_0 len_1 k) = ok r_)) := by
  intro ts s h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b0 hb0 hf p hp sel hsel
    subst hf
    simp [djinn_leaves, -List.length_eq_zero_iff] at hb0
    rw [decode_3_iff] at hp
    obtain ⟨⟨h1, y, hy, -⟩, -⟩ := hp
    obtain ⟨z, hz⟩ := hsel.2 (Slice.prefix ts (ts.val.length - 1)) ⟨y, hy⟩
    simp [djinn_leaves, bind_ok_iff', h1, Slice.from_take_eq_prefix, hz, -Bool.exists_bool]
  · intro b0 hb0 hf p hp h3
    subst hf
    simp [djinn_leaves, -List.length_eq_zero_iff] at hb0
    have h1 : 0 < ts.val.length := by omega
    have h1' : 1 ≤ ts.val.length := by omega
    simp [djinn_leaves, bind_ok_iff', h1, h1', -Bool.exists_bool]
  · intro b0 hb0 hf p hp h3 v1 hv1
    cases v1 with
    | Lit ch =>
      intro h5
      simp [djinn_leaves, spec.djinn_ghost_copies.Z, Vec.deref_val] at h5
      have hc : p.val.length ≤ s.val.length := by omega
      have hc' : (p.val.length : ℤ) ≤ s.val.length := by omega
      simp [djinn_leaves, bind_ok_iff', spec.djinn_ghost_copies.Z, Vec.deref_val, hc, hc', -Bool.exists_bool]
    | Match dist len => trivial
  · intro b0 hb0 hf p hp h3 v1 hv1
    cases v1 with
    | Lit ch =>
      intro h5 h6
      simp [djinn_leaves, spec.djinn_ghost_copies.Z, Vec.deref_val] at h5
      have hc : p.val.length < s.val.length := by omega
      have hc' : (p.val.length : ℤ) < s.val.length := by omega
      simp only [Lz77.spec.djinn_leaf_decode_7, ghost_at_eq]
      simp [djinn_leaves, bind_ok_iff', spec.djinn_ghost_copies.Z, Vec.deref_val, hc, hc', -Bool.exists_bool]
    | Match dist len => trivial
  · intro b0 hb0 hf p hp h3 v1 hv1
    cases v1 with
    | Lit ch => trivial
    | Match dist len =>
      intro h8 h9 h10
      simp [djinn_leaves, spec.djinn_ghost_copies.Z, Vec.deref_val] at h8 h9 h10
      have hc : p.val.length ≤ s.val.length := by omega
      have hc' : (p.val.length : ℤ) ≤ s.val.length := by omega
      simp [djinn_leaves, bind_ok_iff', spec.djinn_ghost_copies.Z, Vec.deref_val, hc, hc', -Bool.exists_bool]
  · intro b0 hb0 hf p hp h3 v1 hv1
    cases v1 with
    | Lit ch => trivial
    | Match dist len =>
      intro h8 h9 h10 h11 v2 hv2 v3 hv3 k hk1 hk2
      simp [djinn_leaves, spec.djinn_ghost_copies.Z, Vec.deref_val] at h8 h9 h10 hv2 hv3
      subst hv2 hv3
      have hc1 : 0 ≤ k ∧ k.toNat < s.val.length := by omega
      have hc2 : 0 ≤ k - (dist.val : ℤ) ∧ (k - (dist.val : ℤ)).toNat < s.val.length := by omega
      simp only [Lz77.spec.djinn_leaf_decode_14, ghost_at_eq]
      simp [djinn_leaves, bind_ok_iff', spec.djinn_ghost_copies.Z, Vec.deref_val, hc1, hc2, hc1.1, hc1.2,
        hc2.1, hc2.2, -Bool.exists_bool]
      omega

/-! ## mincost -/

theorem mincost.ens_0 :
    ∀ (n : ℤ) (s : Aeneas.Std.Slice U8) (k : ℤ),
      mincost_spec n s k → (Lz77.spec.djinn_leaf_mincost_13 n s k) = ok true := by
  intro n s k h
  have := mincost_bounds n s k h
  simp [djinn_leaves, spec.djinn_ghost_copies.Z]
  omega

theorem mincost.wf :
    ∀ (n : ℤ) (s : Aeneas.Std.Slice U8) (k : ℤ),
      mincost_spec n s k →
      (∀ b_0 : Bool, (Lz77.spec.djinn_leaf_mincost_2 n s k) = ok b_0 → b_0 = false → ∀ sel_mincost : ℤ × (Aeneas.Std.Slice U8) → Result ℤ, Djinn.Vocab.Selects (fun a_ v_ => ∃ _ : Djinn.Vocab.measure (Lz77.spec.djinn_leaf_mincost_0 a_.1 a_.2) < Djinn.Vocab.measure (Lz77.spec.djinn_leaf_mincost_0 n s), mincost_spec a_.1 a_.2 v_) sel_mincost → ∃ r_, (Lz77.spec.djinn_leaf_mincost_4 ⟨fun _ a0 a1 => sel_mincost (a0, a1)⟩ () n s k) = ok r_) ∧
      (∀ b_0 : Bool, (Lz77.spec.djinn_leaf_mincost_2 n s k) = ok b_0 → b_0 = false → (∃ (sel_mincost : ℤ × (Aeneas.Std.Slice U8) → Result ℤ), Djinn.Vocab.Selects (fun a_ v_ => ∃ _ : Djinn.Vocab.measure (Lz77.spec.djinn_leaf_mincost_0 a_.1 a_.2) < Djinn.Vocab.measure (Lz77.spec.djinn_leaf_mincost_0 n s), mincost_spec a_.1 a_.2 v_) sel_mincost ∧ (Lz77.spec.djinn_leaf_mincost_4 ⟨fun _ a0 a1 => sel_mincost (a0, a1)⟩ () n s k) = ok true) → ∀ v_1 : ℤ, (Lz77.spec.djinn_leaf_mincost_5 n s k) = ok v_1 → ∀ v_2 : ℤ, (Lz77.spec.djinn_leaf_mincost_6 n s k) = ok v_2 → ∀ l : ℤ, v_1 ≤ l → l < v_2 → ∀ v_3 : ℤ, (Lz77.spec.djinn_leaf_mincost_7 n s k l) = ok v_3 → ∀ d : ℤ, (1 : ℤ) ≤ d → d < v_3 → ∀ sel_ismatch : (Aeneas.Std.Slice U8) × ℤ × ℤ × ℤ → Result Bool, Djinn.Vocab.Selects (fun a_ v_ => ismatch_spec a_.1 a_.2.1 a_.2.2.1 a_.2.2.2 v_) sel_ismatch → ∃ r_, (Lz77.spec.djinn_leaf_mincost_8 ⟨fun _ a0 a1 a2 a3 => sel_ismatch (a0, a1, a2, a3)⟩ () n s k l d) = ok r_) ∧
      (∀ b_0 : Bool, (Lz77.spec.djinn_leaf_mincost_2 n s k) = ok b_0 → b_0 = false → (∃ (sel_mincost : ℤ × (Aeneas.Std.Slice U8) → Result ℤ), Djinn.Vocab.Selects (fun a_ v_ => ∃ _ : Djinn.Vocab.measure (Lz77.spec.djinn_leaf_mincost_0 a_.1 a_.2) < Djinn.Vocab.measure (Lz77.spec.djinn_leaf_mincost_0 n s), mincost_spec a_.1 a_.2 v_) sel_mincost ∧ (Lz77.spec.djinn_leaf_mincost_4 ⟨fun _ a0 a1 => sel_mincost (a0, a1)⟩ () n s k) = ok true) → ∀ v_1 : ℤ, (Lz77.spec.djinn_leaf_mincost_5 n s k) = ok v_1 → ∀ v_2 : ℤ, (Lz77.spec.djinn_leaf_mincost_6 n s k) = ok v_2 → ∀ l : ℤ, v_1 ≤ l → l < v_2 → ∀ v_3 : ℤ, (Lz77.spec.djinn_leaf_mincost_7 n s k l) = ok v_3 → ∀ d : ℤ, (1 : ℤ) ≤ d → d < v_3 → ∀ sel_ismatch : (Aeneas.Std.Slice U8) × ℤ × ℤ × ℤ → Result Bool, Djinn.Vocab.Selects (fun a_ v_ => ismatch_spec a_.1 a_.2.1 a_.2.2.1 a_.2.2.2 v_) sel_ismatch → ∀ b_4 : Bool, (Lz77.spec.djinn_leaf_mincost_8 ⟨fun _ a0 a1 a2 a3 => sel_ismatch (a0, a1, a2, a3)⟩ () n s k l d) = ok b_4 → b_4 = true → ∀ sel_mincost : ℤ × (Aeneas.Std.Slice U8) → Result ℤ, Djinn.Vocab.Selects (fun a_ v_ => ∃ _ : Djinn.Vocab.measure (Lz77.spec.djinn_leaf_mincost_0 a_.1 a_.2) < Djinn.Vocab.measure (Lz77.spec.djinn_leaf_mincost_0 n s), mincost_spec a_.1 a_.2 v_) sel_mincost → ∃ r_, (Lz77.spec.djinn_leaf_mincost_9 ⟨fun _ a0 a1 => sel_mincost (a0, a1)⟩ () n s k l d) = ok r_) ∧
      (∀ b_0 : Bool, (Lz77.spec.djinn_leaf_mincost_2 n s k) = ok b_0 → b_0 = false → (∃ (sel_mincost : ℤ × (Aeneas.Std.Slice U8) → Result ℤ), Djinn.Vocab.Selects (fun a_ v_ => ∃ _ : Djinn.Vocab.measure (Lz77.spec.djinn_leaf_mincost_0 a_.1 a_.2) < Djinn.Vocab.measure (Lz77.spec.djinn_leaf_mincost_0 n s), mincost_spec a_.1 a_.2 v_) sel_mincost ∧ (Lz77.spec.djinn_leaf_mincost_4 ⟨fun _ a0 a1 => sel_mincost (a0, a1)⟩ () n s k) = ok true) → (∃ (v_1 : ℤ), (Lz77.spec.djinn_leaf_mincost_5 n s k) = ok v_1 ∧ (∃ (v_2 : ℤ), (Lz77.spec.djinn_leaf_mincost_6 n s k) = ok v_2 ∧ (∀ l : ℤ, v_1 ≤ l → l < v_2 → (∃ (v_3 : ℤ), (Lz77.spec.djinn_leaf_mincost_7 n s k l) = ok v_3 ∧ (∀ d : ℤ, (1 : ℤ) ≤ d → d < v_3 → (∃ (sel_ismatch : (Aeneas.Std.Slice U8) × ℤ × ℤ × ℤ → Result Bool), Djinn.Vocab.Selects (fun a_ v_ => ismatch_spec a_.1 a_.2.1 a_.2.2.1 a_.2.2.2 v_) sel_ismatch ∧ (∃ (b_4 : Bool), (Lz77.spec.djinn_leaf_mincost_8 ⟨fun _ a0 a1 a2 a3 => sel_ismatch (a0, a1, a2, a3)⟩ () n s k l d) = ok b_4 ∧ (b_4 = true → (∃ (sel_mincost : ℤ × (Aeneas.Std.Slice U8) → Result ℤ), Djinn.Vocab.Selects (fun a_ v_ => ∃ _ : Djinn.Vocab.measure (Lz77.spec.djinn_leaf_mincost_0 a_.1 a_.2) < Djinn.Vocab.measure (Lz77.spec.djinn_leaf_mincost_0 n s), mincost_spec a_.1 a_.2 v_) sel_mincost ∧ (Lz77.spec.djinn_leaf_mincost_9 ⟨fun _ a0 a1 => sel_mincost (a0, a1)⟩ () n s k l d) = ok true))))))))) → ∀ sel_mincost : ℤ × (Aeneas.Std.Slice U8) → Result ℤ, Djinn.Vocab.Selects (fun a_ v_ => ∃ _ : Djinn.Vocab.measure (Lz77.spec.djinn_leaf_mincost_0 a_.1 a_.2) < Djinn.Vocab.measure (Lz77.spec.djinn_leaf_mincost_0 n s), mincost_spec a_.1 a_.2 v_) sel_mincost → ∃ r_, (Lz77.spec.djinn_leaf_mincost_10 ⟨fun _ a0 a1 => sel_mincost (a0, a1)⟩ () n s k) = ok r_) ∧
      (∀ b_0 : Bool, (Lz77.spec.djinn_leaf_mincost_2 n s k) = ok b_0 → b_0 = false → (∃ (sel_mincost : ℤ × (Aeneas.Std.Slice U8) → Result ℤ), Djinn.Vocab.Selects (fun a_ v_ => ∃ _ : Djinn.Vocab.measure (Lz77.spec.djinn_leaf_mincost_0 a_.1 a_.2) < Djinn.Vocab.measure (Lz77.spec.djinn_leaf_mincost_0 n s), mincost_spec a_.1 a_.2 v_) sel_mincost ∧ (Lz77.spec.djinn_leaf_mincost_4 ⟨fun _ a0 a1 => sel_mincost (a0, a1)⟩ () n s k) = ok true) → (∃ (v_1 : ℤ), (Lz77.spec.djinn_leaf_mincost_5 n s k) = ok v_1 ∧ (∃ (v_2 : ℤ), (Lz77.spec.djinn_leaf_mincost_6 n s k) = ok v_2 ∧ (∀ l : ℤ, v_1 ≤ l → l < v_2 → (∃ (v_3 : ℤ), (Lz77.spec.djinn_leaf_mincost_7 n s k l) = ok v_3 ∧ (∀ d : ℤ, (1 : ℤ) ≤ d → d < v_3 → (∃ (sel_ismatch : (Aeneas.Std.Slice U8) × ℤ × ℤ × ℤ → Result Bool), Djinn.Vocab.Selects (fun a_ v_ => ismatch_spec a_.1 a_.2.1 a_.2.2.1 a_.2.2.2 v_) sel_ismatch ∧ (∃ (b_4 : Bool), (Lz77.spec.djinn_leaf_mincost_8 ⟨fun _ a0 a1 a2 a3 => sel_ismatch (a0, a1, a2, a3)⟩ () n s k l d) = ok b_4 ∧ (b_4 = true → (∃ (sel_mincost : ℤ × (Aeneas.Std.Slice U8) → Result ℤ), Djinn.Vocab.Selects (fun a_ v_ => ∃ _ : Djinn.Vocab.measure (Lz77.spec.djinn_leaf_mincost_0 a_.1 a_.2) < Djinn.Vocab.measure (Lz77.spec.djinn_leaf_mincost_0 n s), mincost_spec a_.1 a_.2 v_) sel_mincost ∧ (Lz77.spec.djinn_leaf_mincost_9 ⟨fun _ a0 a1 => sel_mincost (a0, a1)⟩ () n s k l d) = ok true))))))))) → ∀ l : ℤ, ∀ d : ℤ, ((∃ (sel_ismatch : (Aeneas.Std.Slice U8) × ℤ × ℤ × ℤ → Result Bool), Djinn.Vocab.Selects (fun a_ v_ => ismatch_spec a_.1 a_.2.1 a_.2.2.1 a_.2.2.2 v_) sel_ismatch ∧ (Lz77.spec.djinn_leaf_mincost_11 ⟨fun _ a0 a1 a2 a3 => sel_ismatch (a0, a1, a2, a3)⟩ () n s k l d) = ok true) ∧ (∃ (sel_mincost : ℤ × (Aeneas.Std.Slice U8) → Result ℤ), Djinn.Vocab.Selects (fun a_ v_ => ∃ _ : Djinn.Vocab.measure (Lz77.spec.djinn_leaf_mincost_0 a_.1 a_.2) < Djinn.Vocab.measure (Lz77.spec.djinn_leaf_mincost_0 n s), mincost_spec a_.1 a_.2 v_) sel_mincost ∧ (Lz77.spec.djinn_leaf_mincost_12 ⟨fun _ a0 a1 => sel_mincost (a0, a1)⟩ () n s k l d) = ok true)) → ∀ sel_ismatch : (Aeneas.Std.Slice U8) × ℤ × ℤ × ℤ → Result Bool, Djinn.Vocab.Selects (fun a_ v_ => ismatch_spec a_.1 a_.2.1 a_.2.2.1 a_.2.2.2 v_) sel_ismatch → ∃ r_, (Lz77.spec.djinn_leaf_mincost_11 ⟨fun _ a0 a1 a2 a3 => sel_ismatch (a0, a1, a2, a3)⟩ () n s k l d) = ok r_) ∧
      (∀ b_0 : Bool, (Lz77.spec.djinn_leaf_mincost_2 n s k) = ok b_0 → b_0 = false → (∃ (sel_mincost : ℤ × (Aeneas.Std.Slice U8) → Result ℤ), Djinn.Vocab.Selects (fun a_ v_ => ∃ _ : Djinn.Vocab.measure (Lz77.spec.djinn_leaf_mincost_0 a_.1 a_.2) < Djinn.Vocab.measure (Lz77.spec.djinn_leaf_mincost_0 n s), mincost_spec a_.1 a_.2 v_) sel_mincost ∧ (Lz77.spec.djinn_leaf_mincost_4 ⟨fun _ a0 a1 => sel_mincost (a0, a1)⟩ () n s k) = ok true) → (∃ (v_1 : ℤ), (Lz77.spec.djinn_leaf_mincost_5 n s k) = ok v_1 ∧ (∃ (v_2 : ℤ), (Lz77.spec.djinn_leaf_mincost_6 n s k) = ok v_2 ∧ (∀ l : ℤ, v_1 ≤ l → l < v_2 → (∃ (v_3 : ℤ), (Lz77.spec.djinn_leaf_mincost_7 n s k l) = ok v_3 ∧ (∀ d : ℤ, (1 : ℤ) ≤ d → d < v_3 → (∃ (sel_ismatch : (Aeneas.Std.Slice U8) × ℤ × ℤ × ℤ → Result Bool), Djinn.Vocab.Selects (fun a_ v_ => ismatch_spec a_.1 a_.2.1 a_.2.2.1 a_.2.2.2 v_) sel_ismatch ∧ (∃ (b_4 : Bool), (Lz77.spec.djinn_leaf_mincost_8 ⟨fun _ a0 a1 a2 a3 => sel_ismatch (a0, a1, a2, a3)⟩ () n s k l d) = ok b_4 ∧ (b_4 = true → (∃ (sel_mincost : ℤ × (Aeneas.Std.Slice U8) → Result ℤ), Djinn.Vocab.Selects (fun a_ v_ => ∃ _ : Djinn.Vocab.measure (Lz77.spec.djinn_leaf_mincost_0 a_.1 a_.2) < Djinn.Vocab.measure (Lz77.spec.djinn_leaf_mincost_0 n s), mincost_spec a_.1 a_.2 v_) sel_mincost ∧ (Lz77.spec.djinn_leaf_mincost_9 ⟨fun _ a0 a1 => sel_mincost (a0, a1)⟩ () n s k l d) = ok true))))))))) → ∀ l : ℤ, ∀ d : ℤ, ((∃ (sel_ismatch : (Aeneas.Std.Slice U8) × ℤ × ℤ × ℤ → Result Bool), Djinn.Vocab.Selects (fun a_ v_ => ismatch_spec a_.1 a_.2.1 a_.2.2.1 a_.2.2.2 v_) sel_ismatch ∧ (Lz77.spec.djinn_leaf_mincost_11 ⟨fun _ a0 a1 a2 a3 => sel_ismatch (a0, a1, a2, a3)⟩ () n s k l d) = ok true) ∧ (∃ (sel_mincost : ℤ × (Aeneas.Std.Slice U8) → Result ℤ), Djinn.Vocab.Selects (fun a_ v_ => ∃ _ : Djinn.Vocab.measure (Lz77.spec.djinn_leaf_mincost_0 a_.1 a_.2) < Djinn.Vocab.measure (Lz77.spec.djinn_leaf_mincost_0 n s), mincost_spec a_.1 a_.2 v_) sel_mincost ∧ (Lz77.spec.djinn_leaf_mincost_12 ⟨fun _ a0 a1 => sel_mincost (a0, a1)⟩ () n s k l d) = ok true)) → (∃ (sel_ismatch : (Aeneas.Std.Slice U8) × ℤ × ℤ × ℤ → Result Bool), Djinn.Vocab.Selects (fun a_ v_ => ismatch_spec a_.1 a_.2.1 a_.2.2.1 a_.2.2.2 v_) sel_ismatch ∧ (Lz77.spec.djinn_leaf_mincost_11 ⟨fun _ a0 a1 a2 a3 => sel_ismatch (a0, a1, a2, a3)⟩ () n s k l d) = ok true) → ∀ sel_mincost : ℤ × (Aeneas.Std.Slice U8) → Result ℤ, Djinn.Vocab.Selects (fun a_ v_ => ∃ _ : Djinn.Vocab.measure (Lz77.spec.djinn_leaf_mincost_0 a_.1 a_.2) < Djinn.Vocab.measure (Lz77.spec.djinn_leaf_mincost_0 n s), mincost_spec a_.1 a_.2 v_) sel_mincost → ∃ r_, (Lz77.spec.djinn_leaf_mincost_12 ⟨fun _ a0 a1 => sel_mincost (a0, a1)⟩ () n s k l d) = ok r_) := by
  intro n s k h
  have hpre := ((mincost_spec_iff n s k).1 h).1
  have hn : 0 ≤ n ∧ n ≤ s.val.length := hpre
  -- the recursive call at `n - l` for a usable match
  have hcall : ∀ (l d : ℤ), ismatchP s.val (s.val.length - n) d l → n ≠ 0 →
      ∀ sel : ℤ × (Aeneas.Std.Slice U8) → Result ℤ,
      Selects (fun a_ v_ => ∃ _ : Djinn.Vocab.measure (Lz77.spec.djinn_leaf_mincost_0 a_.1 a_.2) < Djinn.Vocab.measure (Lz77.spec.djinn_leaf_mincost_0 n s), mincost_spec a_.1 a_.2 v_) sel →
      ∃ y, sel (n - l, s) = ok y := by
    intro l d hm hz sel hsel
    have hb := ismatchP_bounds hm
    obtain ⟨c, hc⟩ := mincost_exists' (n - l) s ⟨by omega, by omega⟩
    exact hsel.2 _ ⟨c, by show (n - l).toNat < n.toNat; omega, hc⟩
  have hcall1 : n ≠ 0 → ∀ sel : ℤ × (Aeneas.Std.Slice U8) → Result ℤ,
      Selects (fun a_ v_ => ∃ _ : Djinn.Vocab.measure (Lz77.spec.djinn_leaf_mincost_0 a_.1 a_.2) < Djinn.Vocab.measure (Lz77.spec.djinn_leaf_mincost_0 n s), mincost_spec a_.1 a_.2 v_) sel →
      ∃ y, sel (n - 1, s) = ok y := by
    intro hz sel hsel
    obtain ⟨c, hc⟩ := mincost_exists' (n - 1) s ⟨by omega, by omega⟩
    exact hsel.2 _ ⟨c, by show (n - 1).toNat < n.toNat; omega, hc⟩
  have hism : ∀ (l d : ℤ) (sel : (Aeneas.Std.Slice U8) × ℤ × ℤ × ℤ → Result Bool),
      Selects (fun a_ v_ => ismatch_spec a_.1 a_.2.1 a_.2.2.1 a_.2.2.2 v_) sel →
      ∃ y, sel (s, s.val.length - n, d, l) = ok y := by
    intro l d sel hsel
    exact hsel.2 (s, s.val.length - n, d, l) (ismatch_exists s (s.val.length - n) d l ⟨by omega, by omega⟩)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b0 hb0 hf sel hsel
    subst hf
    simp [djinn_leaves] at hb0
    obtain ⟨y, hy⟩ := hcall1 hb0 sel hsel
    simp [djinn_leaves, bind_ok_iff', hy, -Bool.exists_bool]
  · intro b0 hb0 hf _ v1 _ v2 _ l _ _ v3 _ d _ _ sel hsel
    obtain ⟨y, hy⟩ := hism l d sel hsel
    simp [djinn_leaves, bind_ok_iff', hy, -Bool.exists_bool]
  · intro b0 hb0 hf _ v1 _ v2 _ l _ _ v3 _ d _ _ seli hseli b4 hb4 hb4t sel hsel
    subst hf hb4t
    simp [djinn_leaves] at hb0
    simp [djinn_leaves, bind_ok_iff'] at hb4
    have hm : ismatch_spec s (s.val.length - n) d l true := hseli.1 _ _ hb4
    rw [ismatch_spec_iff] at hm
    obtain ⟨y, hy⟩ := hcall l d (hm.2.1 rfl) hb0 sel hsel
    simp [djinn_leaves, bind_ok_iff', hy, -Bool.exists_bool]
  · intro b0 hb0 hf _ _ sel hsel
    subst hf
    simp [djinn_leaves] at hb0
    obtain ⟨y, hy⟩ := hcall1 hb0 sel hsel
    simp [djinn_leaves, bind_ok_iff', hy, -Bool.exists_bool]
  · intro b0 hb0 hf _ _ l d _ sel hsel
    obtain ⟨y, hy⟩ := hism l d sel hsel
    simp [djinn_leaves, bind_ok_iff', hy, -Bool.exists_bool]
  · intro b0 hb0 hf _ _ l d _ h11 sel hsel
    subst hf
    simp [djinn_leaves] at hb0
    rw [mincost_11_iff _ _ _ _ _ hn] at h11
    obtain ⟨y, hy⟩ := hcall l d h11 hb0 sel hsel
    simp [djinn_leaves, bind_ok_iff', hy, -Bool.exists_bool]

/-! ## besttoken -/

theorem bestP_len {n : ℤ} {s : Aeneas.Std.Slice U8} {t : Lz77.spec.Token} (h : BestP n s t) :
    1 ≤ ((tokenLength t).val : ℤ) ∧ ((tokenLength t).val : ℤ) ≤ n := by
  obtain ⟨hpre, hm⟩ := h
  cases t with
  | Lit ch => simp [tokenLength]; omega
  | Match d l =>
    have hb := ismatchP_bounds hm.1
    simp only [tokenLength]
    omega

theorem bestP_cost {n : ℤ} {s : Aeneas.Std.Slice U8} {t : Lz77.spec.Token} (h : BestP n s t) :
    ∃ a, mincost_spec (n - (tokenLength t).val) s a ∧ mincost_spec n s (1 + a) := by
  obtain ⟨hpre, hm⟩ := h
  cases t with
  | Lit ch => simpa [tokenLength] using hm.2.1
  | Match d l => exact hm.2.1

theorem besttoken.ens_0 :
    ∀ (n : ℤ) (s : Aeneas.Std.Slice U8) (t : Lz77.spec.Token),
      besttoken_spec n s t → (∃ (sel_toklen : Lz77.spec.Token → Result U32), Djinn.Vocab.Selects (fun a_ v_ => toklen_spec a_ v_) sel_toklen ∧ (Lz77.spec.djinn_leaf_besttoken_17 ⟨fun _ a0 => sel_toklen (a0)⟩ () n s t) = ok true) := by
  intro n s t h
  rw [besttoken_17_iff]
  exact bestP_len ((besttoken_spec_iff n s t).1 h)

theorem besttoken.ens_1 :
    ∀ (n : ℤ) (s : Aeneas.Std.Slice U8) (t : Lz77.spec.Token),
      besttoken_spec n s t → (∃ (sel_mincost : ℤ × (Aeneas.Std.Slice U8) → Result ℤ), Djinn.Vocab.Selects (fun a_ v_ => mincost_spec a_.1 a_.2 v_) sel_mincost ∧ (∃ (sel_toklen : Lz77.spec.Token → Result U32), Djinn.Vocab.Selects (fun a_ v_ => toklen_spec a_ v_) sel_toklen ∧ (Lz77.spec.djinn_leaf_besttoken_18 ⟨fun _ a0 a1 => sel_mincost (a0, a1)⟩ ⟨fun _ a0 => sel_toklen (a0)⟩ () () n s t) = ok true)) := by
  intro n s t h
  rw [besttoken_18_iff]
  exact bestP_cost ((besttoken_spec_iff n s t).1 h)

theorem besttoken.wf :
    ∀ (n : ℤ) (s : Aeneas.Std.Slice U8) (t : Lz77.spec.Token),
      besttoken_spec n s t →
      ((match t with | .Lit ch_0 => ∃ r_, (Lz77.spec.djinn_leaf_besttoken_1 n s t ch_0) = ok r_ | _ => True)) ∧
      ((match t with | .Lit ch_0 => (Lz77.spec.djinn_leaf_besttoken_1 n s t ch_0) = ok true → ∀ sel_mincost : ℤ × (Aeneas.Std.Slice U8) → Result ℤ, Djinn.Vocab.Selects (fun a_ v_ => mincost_spec a_.1 a_.2 v_) sel_mincost → ∃ r_, (Lz77.spec.djinn_leaf_besttoken_2 ⟨fun _ a0 a1 => sel_mincost (a0, a1)⟩ () n s t ch_0) = ok r_ | _ => True)) ∧
      ((match t with | .Lit ch_0 => (Lz77.spec.djinn_leaf_besttoken_1 n s t ch_0) = ok true → (∃ (sel_mincost : ℤ × (Aeneas.Std.Slice U8) → Result ℤ), Djinn.Vocab.Selects (fun a_ v_ => mincost_spec a_.1 a_.2 v_) sel_mincost ∧ (Lz77.spec.djinn_leaf_besttoken_2 ⟨fun _ a0 a1 => sel_mincost (a0, a1)⟩ () n s t ch_0) = ok true) → ∀ v_0 : ℤ, (Lz77.spec.djinn_leaf_besttoken_3 n s t ch_0) = ok v_0 → ∀ v_1 : ℤ, (Lz77.spec.djinn_leaf_besttoken_4 n s t ch_0) = ok v_1 → ∀ l : ℤ, v_0 ≤ l → l < v_1 → ∀ v_2 : ℤ, (Lz77.spec.djinn_leaf_besttoken_5 n s t ch_0 l) = ok v_2 → ∀ d : ℤ, (1 : ℤ) ≤ d → d < v_2 → ∀ sel_ismatch : (Aeneas.Std.Slice U8) × ℤ × ℤ × ℤ → Result Bool, Djinn.Vocab.Selects (fun a_ v_ => ismatch_spec a_.1 a_.2.1 a_.2.2.1 a_.2.2.2 v_) sel_ismatch → ∃ r_, (Lz77.spec.djinn_leaf_besttoken_6 ⟨fun _ a0 a1 a2 a3 => sel_ismatch (a0, a1, a2, a3)⟩ () n s t ch_0 l d) = ok r_ | _ => True)) ∧
      ((match t with | .Lit ch_0 => (Lz77.spec.djinn_leaf_besttoken_1 n s t ch_0) = ok true → (∃ (sel_mincost : ℤ × (Aeneas.Std.Slice U8) → Result ℤ), Djinn.Vocab.Selects (fun a_ v_ => mincost_spec a_.1 a_.2 v_) sel_mincost ∧ (Lz77.spec.djinn_leaf_besttoken_2 ⟨fun _ a0 a1 => sel_mincost (a0, a1)⟩ () n s t ch_0) = ok true) → ∀ v_0 : ℤ, (Lz77.spec.djinn_leaf_besttoken_3 n s t ch_0) = ok v_0 → ∀ v_1 : ℤ, (Lz77.spec.djinn_leaf_besttoken_4 n s t ch_0) = ok v_1 → ∀ l : ℤ, v_0 ≤ l → l < v_1 → ∀ v_2 : ℤ, (Lz77.spec.djinn_leaf_besttoken_5 n s t ch_0 l) = ok v_2 → ∀ d : ℤ, (1 : ℤ) ≤ d → d < v_2 → ∀ sel_ismatch : (Aeneas.Std.Slice U8) × ℤ × ℤ × ℤ → Result Bool, Djinn.Vocab.Selects (fun a_ v_ => ismatch_spec a_.1 a_.2.1 a_.2.2.1 a_.2.2.2 v_) sel_ismatch → ∀ b_3 : Bool, (Lz77.spec.djinn_leaf_besttoken_6 ⟨fun _ a0 a1 a2 a3 => sel_ismatch (a0, a1, a2, a3)⟩ () n s t ch_0 l d) = ok b_3 → b_3 = true → ∀ sel_mincost : ℤ × (Aeneas.Std.Slice U8) → Result ℤ, Djinn.Vocab.Selects (fun a_ v_ => mincost_spec a_.1 a_.2 v_) sel_mincost → ∃ r_, (Lz77.spec.djinn_leaf_besttoken_7 ⟨fun _ a0 a1 => sel_mincost (a0, a1)⟩ () n s t ch_0 l d) = ok r_ | _ => True)) ∧
      ((match t with | .Lit ch_0 => True | .Match dist_0 len_1 => ∀ sel_ismatch : (Aeneas.Std.Slice U8) × ℤ × ℤ × ℤ → Result Bool, Djinn.Vocab.Selects (fun a_ v_ => ismatch_spec a_.1 a_.2.1 a_.2.2.1 a_.2.2.2 v_) sel_ismatch → ∃ r_, (Lz77.spec.djinn_leaf_besttoken_8 ⟨fun _ a0 a1 a2 a3 => sel_ismatch (a0, a1, a2, a3)⟩ () n s t dist_0 len_1) = ok r_)) ∧
      ((match t with | .Lit ch_0 => True | .Match dist_0 len_1 => (∃ (sel_ismatch : (Aeneas.Std.Slice U8) × ℤ × ℤ × ℤ → Result Bool), Djinn.Vocab.Selects (fun a_ v_ => ismatch_spec a_.1 a_.2.1 a_.2.2.1 a_.2.2.2 v_) sel_ismatch ∧ (Lz77.spec.djinn_leaf_besttoken_8 ⟨fun _ a0 a1 a2 a3 => sel_ismatch (a0, a1, a2, a3)⟩ () n s t dist_0 len_1) = ok true) → ∀ sel_mincost : ℤ × (Aeneas.Std.Slice U8) → Result ℤ, Djinn.Vocab.Selects (fun a_ v_ => mincost_spec a_.1 a_.2 v_) sel_mincost → ∃ r_, (Lz77.spec.djinn_leaf_besttoken_9 ⟨fun _ a0 a1 => sel_mincost (a0, a1)⟩ () n s t dist_0 len_1) = ok r_)) ∧
      ((match t with | .Lit ch_0 => True | .Match dist_0 len_1 => (∃ (sel_ismatch : (Aeneas.Std.Slice U8) × ℤ × ℤ × ℤ → Result Bool), Djinn.Vocab.Selects (fun a_ v_ => ismatch_spec a_.1 a_.2.1 a_.2.2.1 a_.2.2.2 v_) sel_ismatch ∧ (Lz77.spec.djinn_leaf_besttoken_8 ⟨fun _ a0 a1 a2 a3 => sel_ismatch (a0, a1, a2, a3)⟩ () n s t dist_0 len_1) = ok true) → (∃ (sel_mincost : ℤ × (Aeneas.Std.Slice U8) → Result ℤ), Djinn.Vocab.Selects (fun a_ v_ => mincost_spec a_.1 a_.2 v_) sel_mincost ∧ (Lz77.spec.djinn_leaf_besttoken_9 ⟨fun _ a0 a1 => sel_mincost (a0, a1)⟩ () n s t dist_0 len_1) = ok true) → ∀ v_4 : ℤ, (Lz77.spec.djinn_leaf_besttoken_10 n s t dist_0 len_1) = ok v_4 → ∀ v_5 : ℤ, (Lz77.spec.djinn_leaf_besttoken_11 n s t dist_0 len_1) = ok v_5 → ∀ l : ℤ, v_4 ≤ l → l < v_5 → ∀ v_6 : ℤ, (Lz77.spec.djinn_leaf_besttoken_12 n s t dist_0 len_1 l) = ok v_6 → ∀ d : ℤ, (1 : ℤ) ≤ d → d < v_6 → ∀ sel_ismatch : (Aeneas.Std.Slice U8) × ℤ × ℤ × ℤ → Result Bool, Djinn.Vocab.Selects (fun a_ v_ => ismatch_spec a_.1 a_.2.1 a_.2.2.1 a_.2.2.2 v_) sel_ismatch → ∃ r_, (Lz77.spec.djinn_leaf_besttoken_13 ⟨fun _ a0 a1 a2 a3 => sel_ismatch (a0, a1, a2, a3)⟩ () n s t dist_0 len_1 l d) = ok r_)) ∧
      ((match t with | .Lit ch_0 => True | .Match dist_0 len_1 => (∃ (sel_ismatch : (Aeneas.Std.Slice U8) × ℤ × ℤ × ℤ → Result Bool), Djinn.Vocab.Selects (fun a_ v_ => ismatch_spec a_.1 a_.2.1 a_.2.2.1 a_.2.2.2 v_) sel_ismatch ∧ (Lz77.spec.djinn_leaf_besttoken_8 ⟨fun _ a0 a1 a2 a3 => sel_ismatch (a0, a1, a2, a3)⟩ () n s t dist_0 len_1) = ok true) → (∃ (sel_mincost : ℤ × (Aeneas.Std.Slice U8) → Result ℤ), Djinn.Vocab.Selects (fun a_ v_ => mincost_spec a_.1 a_.2 v_) sel_mincost ∧ (Lz77.spec.djinn_leaf_besttoken_9 ⟨fun _ a0 a1 => sel_mincost (a0, a1)⟩ () n s t dist_0 len_1) = ok true) → ∀ v_4 : ℤ, (Lz77.spec.djinn_leaf_besttoken_10 n s t dist_0 len_1) = ok v_4 → ∀ v_5 : ℤ, (Lz77.spec.djinn_leaf_besttoken_11 n s t dist_0 len_1) = ok v_5 → ∀ l : ℤ, v_4 ≤ l → l < v_5 → ∀ v_6 : ℤ, (Lz77.spec.djinn_leaf_besttoken_12 n s t dist_0 len_1 l) = ok v_6 → ∀ d : ℤ, (1 : ℤ) ≤ d → d < v_6 → ∀ sel_ismatch : (Aeneas.Std.Slice U8) × ℤ × ℤ × ℤ → Result Bool, Djinn.Vocab.Selects (fun a_ v_ => ismatch_spec a_.1 a_.2.1 a_.2.2.1 a_.2.2.2 v_) sel_ismatch → ∀ b_7 : Bool, (Lz77.spec.djinn_leaf_besttoken_13 ⟨fun _ a0 a1 a2 a3 => sel_ismatch (a0, a1, a2, a3)⟩ () n s t dist_0 len_1 l d) = ok b_7 → b_7 = true → ∀ sel_mincost : ℤ × (Aeneas.Std.Slice U8) → Result ℤ, Djinn.Vocab.Selects (fun a_ v_ => mincost_spec a_.1 a_.2 v_) sel_mincost → ∃ r_, (Lz77.spec.djinn_leaf_besttoken_14 ⟨fun _ a0 a1 => sel_mincost (a0, a1)⟩ () n s t dist_0 len_1 l d) = ok r_)) ∧
      ((match t with | .Lit ch_0 => True | .Match dist_0 len_1 => (∃ (sel_ismatch : (Aeneas.Std.Slice U8) × ℤ × ℤ × ℤ → Result Bool), Djinn.Vocab.Selects (fun a_ v_ => ismatch_spec a_.1 a_.2.1 a_.2.2.1 a_.2.2.2 v_) sel_ismatch ∧ (Lz77.spec.djinn_leaf_besttoken_8 ⟨fun _ a0 a1 a2 a3 => sel_ismatch (a0, a1, a2, a3)⟩ () n s t dist_0 len_1) = ok true) → (∃ (sel_mincost : ℤ × (Aeneas.Std.Slice U8) → Result ℤ), Djinn.Vocab.Selects (fun a_ v_ => mincost_spec a_.1 a_.2 v_) sel_mincost ∧ (Lz77.spec.djinn_leaf_besttoken_9 ⟨fun _ a0 a1 => sel_mincost (a0, a1)⟩ () n s t dist_0 len_1) = ok true) → (∃ (v_4 : ℤ), (Lz77.spec.djinn_leaf_besttoken_10 n s t dist_0 len_1) = ok v_4 ∧ (∃ (v_5 : ℤ), (Lz77.spec.djinn_leaf_besttoken_11 n s t dist_0 len_1) = ok v_5 ∧ (∀ l : ℤ, v_4 ≤ l → l < v_5 → (∃ (v_6 : ℤ), (Lz77.spec.djinn_leaf_besttoken_12 n s t dist_0 len_1 l) = ok v_6 ∧ (∀ d : ℤ, (1 : ℤ) ≤ d → d < v_6 → (∃ (sel_ismatch : (Aeneas.Std.Slice U8) × ℤ × ℤ × ℤ → Result Bool), Djinn.Vocab.Selects (fun a_ v_ => ismatch_spec a_.1 a_.2.1 a_.2.2.1 a_.2.2.2 v_) sel_ismatch ∧ (∃ (b_7 : Bool), (Lz77.spec.djinn_leaf_besttoken_13 ⟨fun _ a0 a1 a2 a3 => sel_ismatch (a0, a1, a2, a3)⟩ () n s t dist_0 len_1 l d) = ok b_7 ∧ (b_7 = true → (∃ (sel_mincost : ℤ × (Aeneas.Std.Slice U8) → Result ℤ), Djinn.Vocab.Selects (fun a_ v_ => mincost_spec a_.1 a_.2 v_) sel_mincost ∧ (Lz77.spec.djinn_leaf_besttoken_14 ⟨fun _ a0 a1 => sel_mincost (a0, a1)⟩ () n s t dist_0 len_1 l d) = ok true))))))))) → ∀ d : ℤ, (1 : ℤ) ≤ d → d < (dist_0.val : ℤ) → ∀ sel_ismatch : (Aeneas.Std.Slice U8) × ℤ × ℤ × ℤ → Result Bool, Djinn.Vocab.Selects (fun a_ v_ => ismatch_spec a_.1 a_.2.1 a_.2.2.1 a_.2.2.2 v_) sel_ismatch → ∃ r_, (Lz77.spec.djinn_leaf_besttoken_15 ⟨fun _ a0 a1 a2 a3 => sel_ismatch (a0, a1, a2, a3)⟩ () n s t dist_0 len_1 d) = ok r_)) ∧
      ((match t with | .Lit ch_0 => True | .Match dist_0 len_1 => (∃ (sel_ismatch : (Aeneas.Std.Slice U8) × ℤ × ℤ × ℤ → Result Bool), Djinn.Vocab.Selects (fun a_ v_ => ismatch_spec a_.1 a_.2.1 a_.2.2.1 a_.2.2.2 v_) sel_ismatch ∧ (Lz77.spec.djinn_leaf_besttoken_8 ⟨fun _ a0 a1 a2 a3 => sel_ismatch (a0, a1, a2, a3)⟩ () n s t dist_0 len_1) = ok true) → (∃ (sel_mincost : ℤ × (Aeneas.Std.Slice U8) → Result ℤ), Djinn.Vocab.Selects (fun a_ v_ => mincost_spec a_.1 a_.2 v_) sel_mincost ∧ (Lz77.spec.djinn_leaf_besttoken_9 ⟨fun _ a0 a1 => sel_mincost (a0, a1)⟩ () n s t dist_0 len_1) = ok true) → (∃ (v_4 : ℤ), (Lz77.spec.djinn_leaf_besttoken_10 n s t dist_0 len_1) = ok v_4 ∧ (∃ (v_5 : ℤ), (Lz77.spec.djinn_leaf_besttoken_11 n s t dist_0 len_1) = ok v_5 ∧ (∀ l : ℤ, v_4 ≤ l → l < v_5 → (∃ (v_6 : ℤ), (Lz77.spec.djinn_leaf_besttoken_12 n s t dist_0 len_1 l) = ok v_6 ∧ (∀ d : ℤ, (1 : ℤ) ≤ d → d < v_6 → (∃ (sel_ismatch : (Aeneas.Std.Slice U8) × ℤ × ℤ × ℤ → Result Bool), Djinn.Vocab.Selects (fun a_ v_ => ismatch_spec a_.1 a_.2.1 a_.2.2.1 a_.2.2.2 v_) sel_ismatch ∧ (∃ (b_7 : Bool), (Lz77.spec.djinn_leaf_besttoken_13 ⟨fun _ a0 a1 a2 a3 => sel_ismatch (a0, a1, a2, a3)⟩ () n s t dist_0 len_1 l d) = ok b_7 ∧ (b_7 = true → (∃ (sel_mincost : ℤ × (Aeneas.Std.Slice U8) → Result ℤ), Djinn.Vocab.Selects (fun a_ v_ => mincost_spec a_.1 a_.2 v_) sel_mincost ∧ (Lz77.spec.djinn_leaf_besttoken_14 ⟨fun _ a0 a1 => sel_mincost (a0, a1)⟩ () n s t dist_0 len_1 l d) = ok true))))))))) → ∀ d : ℤ, (1 : ℤ) ≤ d → d < (dist_0.val : ℤ) → ∀ sel_ismatch : (Aeneas.Std.Slice U8) × ℤ × ℤ × ℤ → Result Bool, Djinn.Vocab.Selects (fun a_ v_ => ismatch_spec a_.1 a_.2.1 a_.2.2.1 a_.2.2.2 v_) sel_ismatch → ∀ b_8 : Bool, (Lz77.spec.djinn_leaf_besttoken_15 ⟨fun _ a0 a1 a2 a3 => sel_ismatch (a0, a1, a2, a3)⟩ () n s t dist_0 len_1 d) = ok b_8 → b_8 = true → ∀ sel_mincost : ℤ × (Aeneas.Std.Slice U8) → Result ℤ, Djinn.Vocab.Selects (fun a_ v_ => mincost_spec a_.1 a_.2 v_) sel_mincost → ∃ r_, (Lz77.spec.djinn_leaf_besttoken_16 ⟨fun _ a0 a1 => sel_mincost (a0, a1)⟩ () n s t dist_0 len_1 d) = ok r_)) ∧
      (∀ sel_toklen : Lz77.spec.Token → Result U32, Djinn.Vocab.Selects (fun a_ v_ => toklen_spec a_ v_) sel_toklen → ∃ r_, (Lz77.spec.djinn_leaf_besttoken_17 ⟨fun _ a0 => sel_toklen (a0)⟩ () n s t) = ok r_) ∧
      (∀ sel_mincost : ℤ × (Aeneas.Std.Slice U8) → Result ℤ, Djinn.Vocab.Selects (fun a_ v_ => mincost_spec a_.1 a_.2 v_) sel_mincost → ∀ sel_toklen : Lz77.spec.Token → Result U32, Djinn.Vocab.Selects (fun a_ v_ => toklen_spec a_ v_) sel_toklen → ∃ r_, (Lz77.spec.djinn_leaf_besttoken_18 ⟨fun _ a0 a1 => sel_mincost (a0, a1)⟩ ⟨fun _ a0 => sel_toklen (a0)⟩ () () n s t) = ok r_) := by
  intro n s t h
  have hb := (besttoken_spec_iff n s t).1 h
  have hpre := hb.1
  have hn : 0 ≤ n ∧ n ≤ s.val.length := by omega
  have hlen := bestP_len hb
  -- mincost at `n - m` for `0 ≤ m ≤ n`, through any selection function
  have hmc : ∀ (m : ℤ), 0 ≤ m → m ≤ n → ∀ sel : ℤ × (Aeneas.Std.Slice U8) → Result ℤ,
      Selects (fun a_ v_ => mincost_spec a_.1 a_.2 v_) sel → ∃ y, sel (n - m, s) = ok y := by
    intro m hm0 hmn sel hsel
    exact hsel.2 _ (mincost_exists' (n - m) s ⟨by omega, by omega⟩)
  have hmcn : ∀ sel : ℤ × (Aeneas.Std.Slice U8) → Result ℤ,
      Selects (fun a_ v_ => mincost_spec a_.1 a_.2 v_) sel → ∃ y, sel (n, s) = ok y := by
    intro sel hsel
    exact hsel.2 _ (mincost_exists' n s hn)
  have hism : ∀ (l d : ℤ) (sel : (Aeneas.Std.Slice U8) × ℤ × ℤ × ℤ → Result Bool),
      Selects (fun a_ v_ => ismatch_spec a_.1 a_.2.1 a_.2.2.1 a_.2.2.2 v_) sel →
      ∃ y, sel (s, s.val.length - n, d, l) = ok y := by
    intro l d sel hsel
    exact hsel.2 (s, s.val.length - n, d, l) (ismatch_exists s (s.val.length - n) d l ⟨by omega, by omega⟩)
  have htk : ∀ sel : Lz77.spec.Token → Result U32,
      Selects (fun a_ v_ => toklen_spec a_ v_) sel → sel t = ok (tokenLength t) := by
    intro sel hsel
    obtain ⟨y, hy⟩ := hsel.2 t ⟨_, (toklen_iff _ _).2 rfl⟩
    have : toklen_spec t y := hsel.1 _ _ hy
    rw [toklen_iff] at this
    subst this
    exact hy
  -- the two shared conjuncts
  have h17 : ∀ sel_toklen : Lz77.spec.Token → Result U32, Djinn.Vocab.Selects (fun a_ v_ => toklen_spec a_ v_) sel_toklen → ∃ r_, (Lz77.spec.djinn_leaf_besttoken_17 ⟨fun _ a0 => sel_toklen (a0)⟩ () n s t) = ok r_ := by
    intro sel hsel
    simp [djinn_leaves, bind_ok_iff', htk sel hsel, -Bool.exists_bool]
  have h18 : ∀ sel_mincost : ℤ × (Aeneas.Std.Slice U8) → Result ℤ, Djinn.Vocab.Selects (fun a_ v_ => mincost_spec a_.1 a_.2 v_) sel_mincost → ∀ sel_toklen : Lz77.spec.Token → Result U32, Djinn.Vocab.Selects (fun a_ v_ => toklen_spec a_ v_) sel_toklen → ∃ r_, (Lz77.spec.djinn_leaf_besttoken_18 ⟨fun _ a0 a1 => sel_mincost (a0, a1)⟩ ⟨fun _ a0 => sel_toklen (a0)⟩ () () n s t) = ok r_ := by
    intro sel hsel selt hselt
    obtain ⟨y, hy⟩ := hmc (tokenLength t).val (by omega) hlen.2 sel hsel
    obtain ⟨z, hz⟩ := hmcn sel hsel
    simp [djinn_leaves, bind_ok_iff', htk selt hselt, hy, hz, -Bool.exists_bool]
  cases t with
  | Lit ch =>
    obtain ⟨-, hch, hcost, hall⟩ := hb
    refine ⟨?_, ?_, ?_, ?_, trivial, trivial, trivial, trivial, trivial, trivial, h17, h18⟩
    · have h0 : 0 ≤ (s.val.length : ℤ) - n ∧ ((s.val.length : ℤ) - n).toNat < s.val.length := by omega
      simp only [Lz77.spec.djinn_leaf_besttoken_1, ghost_at_eq]
      simp [djinn_leaves, bind_ok_iff', h0, hpre.1, hpre.2, hn.1, hn.2, -Bool.exists_bool]
    · intro _ sel hsel
      obtain ⟨y, hy⟩ := hmc 1 (by omega) (by omega) sel hsel
      obtain ⟨z, hz⟩ := hmcn sel hsel
      simp [djinn_leaves, bind_ok_iff', hy, hz, -Bool.exists_bool]
      try exact ⟨!decide (1 + y = z), (Bool.not_not _).symm⟩
    · intro _ _ v0 _ v1 _ l _ _ v2 _ d _ _ sel hsel
      obtain ⟨y, hy⟩ := hism l d sel hsel
      simp [djinn_leaves, bind_ok_iff', hy, -Bool.exists_bool]
    · intro _ _ v0 _ v1 _ l _ _ v2 _ d _ _ seli hseli b3 hb3 hb3t sel hsel
      subst hb3t
      simp [djinn_leaves, bind_ok_iff'] at hb3
      have hm : ismatch_spec s (s.val.length - n) d l true := hseli.1 _ _ hb3
      rw [ismatch_spec_iff] at hm
      have hbd := ismatchP_bounds (hm.2.1 rfl)
      obtain ⟨y, hy⟩ := hmc l (by omega) (by omega) sel hsel
      obtain ⟨z, hz⟩ := hmcn sel hsel
      simp [djinn_leaves, bind_ok_iff', hy, hz, -Bool.exists_bool]
      try exact ⟨!decide (1 + y = z), (Bool.not_not _).symm⟩
  | Match dist len =>
    obtain ⟨-, hm, hcost, hall, hnear⟩ := hb
    have hbd := ismatchP_bounds hm
    refine ⟨trivial, trivial, trivial, trivial, ?_, ?_, ?_, ?_, ?_, ?_, h17, h18⟩
    · intro sel hsel
      obtain ⟨y, hy⟩ := hism len.val dist.val sel hsel
      simp [djinn_leaves, bind_ok_iff', hy, -Bool.exists_bool]
    · intro _ sel hsel
      obtain ⟨y, hy⟩ := hmc len.val (by omega) (by omega) sel hsel
      obtain ⟨z, hz⟩ := hmcn sel hsel
      simp [djinn_leaves, bind_ok_iff', hy, hz, -Bool.exists_bool]
      try exact ⟨!decide (1 + y = z), (Bool.not_not _).symm⟩
    · intro _ _ v4 _ v5 _ l _ _ v6 _ d _ _ sel hsel
      obtain ⟨y, hy⟩ := hism l d sel hsel
      simp [djinn_leaves, bind_ok_iff', hy, -Bool.exists_bool]
    · intro _ _ v4 _ v5 _ l _ _ v6 _ d _ _ seli hseli b7 hb7 hb7t sel hsel
      subst hb7t
      simp [djinn_leaves, bind_ok_iff'] at hb7
      have hm' : ismatch_spec s (s.val.length - n) d l true := hseli.1 _ _ hb7
      rw [ismatch_spec_iff] at hm'
      have hbd' := ismatchP_bounds (hm'.2.1 rfl)
      obtain ⟨y, hy⟩ := hmc l (by omega) (by omega) sel hsel
      obtain ⟨z, hz⟩ := hmcn sel hsel
      simp [djinn_leaves, bind_ok_iff', hy, hz, -Bool.exists_bool]
      try exact ⟨!decide (1 + y = z), (Bool.not_not _).symm⟩
    · intro _ _ _ d _ _ sel hsel
      obtain ⟨y, hy⟩ := hism len.val d sel hsel
      simp [djinn_leaves, bind_ok_iff', hy, -Bool.exists_bool]
    · intro _ _ _ d _ _ seli hseli b8 hb8 hb8t sel hsel
      obtain ⟨y, hy⟩ := hmc len.val (by omega) (by omega) sel hsel
      obtain ⟨z, hz⟩ := hmcn sel hsel
      simp [djinn_leaves, bind_ok_iff', hy, hz, -Bool.exists_bool]
      try exact ⟨!decide (1 + y = z), (Bool.not_not _).symm⟩

/-! ## compress: the parse structure -/

def Parses (s : Aeneas.Std.Slice U8) (j : ℤ) : List Lz77.spec.Token → Prop
  | [] => j = s.val.length
  | t :: ts => besttoken_spec (s.val.length - j) s t ∧ Parses s (j + (tokenLength t).val) ts

theorem parses_of_tokens (s : Aeneas.Std.Slice U8) (j : ℤ) (ts : List Lz77.spec.Token)
    (hend : j + byteCount ts = s.val.length)
    (hb : ∀ i : ℕ, i < ts.length →
      besttoken_spec (s.val.length - (j + byteCount (ts.take i))) s ts[i]!) :
    Parses s j ts := by
  induction ts generalizing j with
  | nil => simpa [Parses] using hend
  | cons t ts ih =>
    constructor
    · simpa using hb 0 (by simp)
    · apply ih
      · simp only [byteCount_cons] at hend
        omega
      · intro i hi
        have hh := hb (i + 1) (by simp; omega)
        simpa [List.take_succ_cons, byteCount_cons, add_assoc] using hh

theorem compress_parses {s : Aeneas.Std.Slice U8} {ts : List Lz77.spec.Token}
    (h : CompressP s ts) : Parses s 0 ts := by
  apply parses_of_tokens
  · have := h.1
    omega
  · intro i hi
    simpa using h.2 i hi

theorem parses_unique {s : Aeneas.Std.Slice U8} {j : ℤ} {a b : List Lz77.spec.Token}
    (ha : Parses s j a) (hb : Parses s j b) : a = b := by
  induction a generalizing j b with
  | nil =>
    cases b with
    | nil => rfl
    | cons t ts =>
      have hp := ((besttoken_spec_iff _ _ _).1 hb.1).1
      change j = s.val.length at ha
      omega
  | cons t ts ih =>
    cases b with
    | nil =>
      have hp := ((besttoken_spec_iff _ _ _).1 ha.1).1
      change j = s.val.length at hb
      omega
    | cons u us =>
      have ht := besttoken_unique (s.val.length - j, s) t u ha.1 hb.1
      subst u
      exact congrArg (List.cons t) (ih ha.2 hb.2)

theorem parses_cost {s : Aeneas.Std.Slice U8} {j : ℤ} {ts : List Lz77.spec.Token}
    (h : Parses s j ts) : mincost_spec (s.val.length - j) s ts.length := by
  induction ts generalizing j with
  | nil =>
    change j = s.val.length at h
    subst j
    rw [mincost_spec_iff]
    simp
  | cons t ts ih =>
    obtain ⟨cost, hc, hn⟩ := bestP_cost ((besttoken_spec_iff _ _ _).1 h.1)
    have hh := ih h.2
    have har : (s.val.length : ℤ) - (j + (tokenLength t).val) =
        s.val.length - j - (tokenLength t).val := by omega
    rw [har] at hh
    have he := mincost_unique_aux _ _ _ _ hc hh
    subst cost
    simpa [add_comm] using hn

theorem compress.unambiguous :
    ∀ (s : Aeneas.Std.Slice U8) («o₁» : alloc.vec.Vec Lz77.spec.Token) («o₂» : alloc.vec.Vec Lz77.spec.Token),
      compress_spec s «o₁» → compress_spec s «o₂» → o₁ = o₂ := by
  intro s a b ha hb
  rw [compress_spec_iff] at ha hb
  have := parses_unique (compress_parses ha) (compress_parses hb)
  exact (alloc.vec.Vec.eq_iff _ _).mpr this

theorem get_take {α : Type} [Inhabited α] (xs : List α) (n k : ℕ) (h : k < n) :
    (xs.take n)[k]! = xs[k]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_take, h]

/-- `decode` of a token list, last token first. -/
def DecR (ts : List Lz77.spec.Token) (out : List U8) : Prop := decodeR ts.reverse out

theorem decR_nil (out : List U8) : DecR [] out ↔ out = [] := by
  simp [DecR, decodeR]

theorem decR_concat (ts : List Lz77.spec.Token) (t : Lz77.spec.Token) (out : List U8) :
    DecR (ts ++ [t]) out ↔ ∃ p : List U8, p.length ≤ Usize.max ∧ DecR ts p ∧ Step t p out := by
  simp [DecR, decodeR, List.reverse_append]

theorem decode_step {s : Aeneas.Std.Slice U8} {j : ℕ} {ts : List Lz77.spec.Token}
    {t : Lz77.spec.Token} (hp : DecR ts (s.val.take j))
    (hb : besttoken_spec (s.val.length - j) s t) :
    DecR (ts ++ [t]) (s.val.take (j + (tokenLength t).val)) := by
  rw [besttoken_spec_iff] at hb
  have hpre := hb.1
  have hj : j ≤ s.val.length := by omega
  have hle := bestP_len hb
  have hend : j + (tokenLength t).val ≤ s.val.length := by omega
  rw [decR_concat]
  have hsp := s.property
  refine ⟨s.val.take j, by rw [List.length_take]; omega, hp, ?_⟩
  have hpl : (s.val.take j).length = j := List.length_take_of_le hj
  have hsl : (s.val.take (j + (tokenLength t).val)).length = j + (tokenLength t).val :=
    List.length_take_of_le hend
  have he : (s.val.length : ℤ) - (s.val.length - j) = j := by omega
  cases t with
  | Lit ch =>
    have hc := hb.2.1
    rw [he] at hc
    simp only [tokenLength, show (1#u32).val = 1 from rfl] at hsl ⊢
    simp only [Step, hpl, hsl, Int.toNat_natCast] at hc ⊢
    refine ⟨trivial, ?_, ?_⟩
    · simp [List.take_take, Nat.min_eq_left (show j ≤ j + 1 by omega)]
    · rw [get_take s.val _ _ (show j < j + 1 by omega)]
      exact hc.symm
  | Match d l =>
    have hm := hb.2.1
    rw [he] at hm
    have hbd := ismatchP_bounds hm
    have hcopies := hm.2.2.2.2.2.2
    simp only [tokenLength] at hsl ⊢
    simp only [Step, hpl, hsl]
    refine ⟨by omega, by omega, by omega, trivial, ?_, ?_⟩
    · simp [List.take_take, Nat.min_eq_left (show j ≤ j + l.val by omega)]
    · intro k hk hke
      have hk1 : k.toNat < j + l.val := by omega
      have hk2 : (k - (d.val : ℤ)).toNat < j + l.val := by omega
      rw [get_take s.val _ _ hk1, get_take s.val _ _ hk2]
      exact hcopies k hk (by omega)

theorem parses_decode {s : Aeneas.Std.Slice U8} {j : ℕ} {ts : List Lz77.spec.Token}
    (h : Parses s j ts) (prets : List Lz77.spec.Token)
    (hp : DecR prets (s.val.take j)) : DecR (prets ++ ts) s.val := by
  induction ts generalizing j prets with
  | nil =>
    have he : j = s.val.length := by change (j : ℤ) = s.val.length at h; omega
    simpa [he] using hp
  | cons t ts ih =>
    have hn : Parses s (j + (tokenLength t).val : ℕ) ts := by
      simpa [Nat.cast_add] using h.2
    have hh := ih hn (prets ++ [t]) (decode_step hp h.1)
    simpa [List.append_assoc] using hh

theorem compress_decodes {s : Aeneas.Std.Slice U8} {ts : alloc.vec.Vec Lz77.spec.Token}
    (h : compress_spec s ts) : decode_spec (alloc.vec.Vec.deref ts) (alloc.vec.Vec.from s.val s.property) := by
  rw [compress_spec_iff] at h
  rw [decode_spec_iff]
  simp only [Vec.deref_val, alloc.vec.Vec.from_val]
  have hp : DecR [] (s.val.take 0) := by rw [decR_nil]; simp
  simpa [DecR] using parses_decode (compress_parses h) [] hp

theorem compress.ens_0 :
    ∀ (s : Aeneas.Std.Slice U8) (ts : alloc.vec.Vec Lz77.spec.Token),
      compress_spec s ts → (∃ (sel_decode : (Aeneas.Std.Slice Lz77.spec.Token) → Result (alloc.vec.Vec U8)), Djinn.Vocab.Selects (fun a_ v_ => decode_spec a_ v_) sel_decode ∧ (Lz77.spec.djinn_leaf_compress_3 ⟨fun _ a0 => sel_decode (a0)⟩ () s (alloc.vec.Vec.deref ts)) = ok true) := by
  intro s ts h
  rw [compress_3_iff]
  exact ⟨_, compress_decodes h, alloc.vec.Vec.from_val _ _⟩

theorem compress.ens_1 :
    ∀ (s : Aeneas.Std.Slice U8) (ts : alloc.vec.Vec Lz77.spec.Token),
      compress_spec s ts → (∃ (sel_mincost : ℤ × (Aeneas.Std.Slice U8) → Result ℤ), Djinn.Vocab.Selects (fun a_ v_ => mincost_spec a_.1 a_.2 v_) sel_mincost ∧ (Lz77.spec.djinn_leaf_compress_4 ⟨fun _ a0 a1 => sel_mincost (a0, a1)⟩ () s (alloc.vec.Vec.deref ts)) = ok true) := by
  intro s ts h
  rw [compress_4_iff]
  rw [compress_spec_iff] at h
  simpa using parses_cost (compress_parses h)

theorem compress.wf :
    ∀ (s : Aeneas.Std.Slice U8) (ts : alloc.vec.Vec Lz77.spec.Token),
      compress_spec s ts →
      (∀ sel_encoded : (Aeneas.Std.Slice Lz77.spec.Token) → Result ℤ, Djinn.Vocab.Selects (fun a_ v_ => encoded_spec a_ v_) sel_encoded → ∃ r_, (Lz77.spec.djinn_leaf_compress_0 ⟨fun _ a0 => sel_encoded (a0)⟩ () s (alloc.vec.Vec.deref ts)) = ok r_) ∧
      ((∃ (sel_encoded : (Aeneas.Std.Slice Lz77.spec.Token) → Result ℤ), Djinn.Vocab.Selects (fun a_ v_ => encoded_spec a_ v_) sel_encoded ∧ (Lz77.spec.djinn_leaf_compress_0 ⟨fun _ a0 => sel_encoded (a0)⟩ () s (alloc.vec.Vec.deref ts)) = ok true) → ∀ v_0 : ℤ, (Lz77.spec.djinn_leaf_compress_1 s (alloc.vec.Vec.deref ts)) = ok v_0 → ∀ i : ℤ, (0 : ℤ) ≤ i → i < v_0 → ∀ sel_besttoken : ℤ × (Aeneas.Std.Slice U8) → Result Lz77.spec.Token, Djinn.Vocab.Selects (fun a_ v_ => besttoken_spec a_.1 a_.2 v_) sel_besttoken → ∀ sel_encoded : (Aeneas.Std.Slice Lz77.spec.Token) → Result ℤ, Djinn.Vocab.Selects (fun a_ v_ => encoded_spec a_ v_) sel_encoded → ∃ r_, (Lz77.spec.djinn_leaf_compress_2 ⟨fun _ a0 a1 => sel_besttoken (a0, a1)⟩ ⟨fun _ a0 => sel_encoded (a0)⟩ () () s (alloc.vec.Vec.deref ts) i) = ok r_) ∧
      (∀ sel_decode : (Aeneas.Std.Slice Lz77.spec.Token) → Result (alloc.vec.Vec U8), Djinn.Vocab.Selects (fun a_ v_ => decode_spec a_ v_) sel_decode → ∃ r_, (Lz77.spec.djinn_leaf_compress_3 ⟨fun _ a0 => sel_decode (a0)⟩ () s (alloc.vec.Vec.deref ts)) = ok r_) ∧
      (∀ sel_mincost : ℤ × (Aeneas.Std.Slice U8) → Result ℤ, Djinn.Vocab.Selects (fun a_ v_ => mincost_spec a_.1 a_.2 v_) sel_mincost → ∃ r_, (Lz77.spec.djinn_leaf_compress_4 ⟨fun _ a0 a1 => sel_mincost (a0, a1)⟩ () s (alloc.vec.Vec.deref ts)) = ok r_) := by
  intro s ts h
  have hc := (compress_spec_iff s ts).1 h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro sel hsel
    obtain ⟨y, hy⟩ := hsel.2 (alloc.vec.Vec.deref ts) ⟨_, (encoded_iff _ _).2 rfl⟩
    simp [djinn_leaves, bind_ok_iff', hy, -Bool.exists_bool]
  · intro _ v0 hv0 i hi0 hi selb hselb sele hsele
    simp [djinn_leaves] at hv0
    subst hv0
    have hi' : i.toNat < ts.val.length := by omega
    have hpf : (ts.val.take i.toNat).length ≤ Usize.max := by
      have := ts.property; rw [List.length_take]; omega
    obtain ⟨y, hy⟩ := hsele.2 (Slice.from (ts.val.take i.toNat) hpf) ⟨_, (encoded_iff _ _).2 rfl⟩
    have hyv : encoded_spec (Slice.from (ts.val.take i.toNat) hpf) y := hsele.1 _ _ hy
    rw [encoded_iff] at hyv
    simp only [Slice.from_val] at hyv
    obtain ⟨z, hz⟩ := hselb.2 (s.val.length - y, s) ⟨_, by rw [hyv]; exact hc.2 i.toNat hi'⟩
    simp only [Lz77.spec.djinn_leaf_compress_2, ghost_at_eq]
    simp [djinn_leaves, bind_ok_iff', hi0, hi', -Bool.exists_bool]
    have hi'' : i ≤ (ts.val.length : ℤ) := by omega
    exact ⟨hi'', y, hy, z, hz⟩
  · intro sel hsel
    obtain ⟨y, hy⟩ := hsel.2 (alloc.vec.Vec.deref ts) ⟨_, compress_decodes h⟩
    simp [djinn_leaves, bind_ok_iff', hy, -Bool.exists_bool]
  · intro sel hsel
    obtain ⟨y, hy⟩ := hsel.2 (s.val.length, s) (mincost_exists' _ s ⟨by omega, by omega⟩)
    simp [djinn_leaves, bind_ok_iff', hy, -Bool.exists_bool]

/-! ## Implementation: toklen -/

@[step] theorem toklen_model (t : Lz77.spec.Token) :
    Lz77.solution.toklen t ⦃ r => r = tokenLength t ⦄ := by
  cases t <;> unfold Lz77.solution.toklen <;> step* <;> rfl

theorem toklen.impl_correct (t : Lz77.spec.Token) (h : toklen_pre t) :
    Lz77.spec.toklen t ⦃ r => toklen_spec t r ⦄ := by
  unfold Lz77.spec.toklen
  step*
  exact (toklen_iff _ _).2 ‹_›

/-! ## Implementation: match_bytes -/

@[step] theorem match_bytes_model (s : Aeneas.Std.Slice U8) (pos dist len : Usize)
    (hp : 1 ≤ dist.val ∧ dist.val ≤ pos.val ∧ pos.val + len.val ≤ s.val.length) :
    Lz77.solution.match_bytes s pos dist len
      ⦃ b => b = true ↔ copiesP len.val s.val pos.val dist.val ⦄ := by
  induction len using (measure (fun x : Usize => x.val)).wf.induction generalizing pos with
  | h len ih =>
    unfold Lz77.solution.match_bytes
    split
    · step*
      have hz : (len.val : ℤ) = 0 := by simp_all
      simp [hz, copiesP_zero]
    · have hl : 0 < len.val := by scalar_tac
      rw [copiesP_succ (by omega)]
      step*
      · have he1 : s.val[(pos.val : ℤ).toNat]! = i := by
          rw [Int.toNat_natCast, getElem!_pos s.val pos.val (by omega)]; exact i_post.symm
        have he2 : s.val[((pos.val : ℤ) - (dist.val : ℤ)).toNat]! = i2 := by
          have he : ((pos.val : ℤ) - (dist.val : ℤ)).toNat = i1.val := by omega
          rw [he, getElem!_pos s.val i1.val (by omega)]; exact i2_post.symm
        have hne : i ≠ i2 := by simpa using ‹(i != i2) = true›
        rw [he1, he2]
        simp [hne]
      · change i4.val < len.val
        omega
      · omega
      · have he1 : s.val[(pos.val : ℤ).toNat]! = i := by
          rw [Int.toNat_natCast, getElem!_pos s.val pos.val (by omega)]; exact i_post.symm
        have he2 : s.val[((pos.val : ℤ) - (dist.val : ℤ)).toNat]! = i2 := by
          have he : ((pos.val : ℤ) - (dist.val : ℤ)).toNat = i1.val := by omega
          rw [he, getElem!_pos s.val i1.val (by omega)]; exact i2_post.symm
        have heq : i = i2 := by apply UScalar.eq_of_val_eq; simpa using ‹¬(i != i2) = true›
        have he3 : (i3.val : ℤ) = pos.val + 1 := by omega
        have he4 : (i4.val : ℤ) = len.val - 1 := by omega
        rw [he3, he4] at b_post
        rw [he1, he2]
        simp [heq, b_post]

/-! ## Implementation: the cost table and the search -/

def CostTable (s : Aeneas.Std.Slice U8) (costs : List Usize) : Prop :=
  ∀ i : ℕ, i < costs.length → mincost_spec (i + 1) s costs[i]!.val

@[step] theorem suffix_cost_model (s : Aeneas.Std.Slice U8) (costs : Aeneas.Std.Slice Usize)
    (n : Usize) (ht : CostTable s costs.val) (hn : n.val ≤ costs.val.length) :
    Lz77.solution.suffix_cost costs n ⦃ c => mincost_spec n.val s c.val ∧ c.val ≤ n.val ⦄ := by
  unfold Lz77.solution.suffix_cost
  split
  · step*
    have hz : (n.val : ℤ) = 0 := by simp_all
    constructor
    · rw [hz, mincost_spec_iff]
      simp
    · simp_all
  · have hn0 : 0 < n.val := by scalar_tac
    step*
    have hh := ht i.val (by omega)
    have he : (i.val : ℤ) + 1 = n.val := by omega
    rw [he] at hh
    have hv : costs.val[i.val]! = c := by
      rw [getElem!_pos costs.val i.val (by omega)]
      exact c_post.symm
    rw [hv] at hh
    exact ⟨hh, by have := mincost_bounds _ _ _ hh; omega⟩

def tokenDist : Lz77.spec.Token → ℤ
  | .Lit _ => 0
  | .Match d _ => d.val

def Candidate (s : Aeneas.Std.Slice U8) (n c : ℤ) (t : Lz77.spec.Token) : Prop :=
  (match t with
   | .Lit ch => ch = s.val[(s.val.length - n).toNat]!
   | .Match d l => ismatchP s.val (s.val.length - n) d.val l.val) ∧
  ∃ k, mincost_spec (n - (tokenLength t).val) s k ∧ c = 1 + k

def rank (c : ℤ) (t : Lz77.spec.Token) : ℤ :=
  c * (258 * 32769) - (tokenLength t).val * 32769 + tokenDist t

def Visited (len dist : ℤ) (t : Lz77.spec.Token) : Prop :=
  match t with
  | .Lit _ => True
  | .Match d l => (l.val : ℤ) < len ∨ (l.val : ℤ) = len ∧ (d.val : ℤ) < dist

def SearchInv (s : Aeneas.Std.Slice U8) (n len dist c : ℤ) (t : Lz77.spec.Token) : Prop :=
  Candidate s n c t ∧ Visited len dist t ∧
  ∀ c2 t2, Candidate s n c2 t2 → Visited len dist t2 → rank c t ≤ rank c2 t2

theorem candidate_bounds {s : Aeneas.Std.Slice U8} {n c : ℤ} {t : Lz77.spec.Token}
    (hn : 1 ≤ n ∧ n ≤ s.val.length) (h : Candidate s n c t) :
    1 ≤ (tokenLength t).val ∧ (tokenLength t).val ≤ (258 : ℤ) ∧
    (tokenLength t).val ≤ n ∧ 0 ≤ tokenDist t ∧ tokenDist t ≤ 32768 ∧ 1 ≤ c ∧ c ≤ n := by
  obtain ⟨hv, k, hk, he⟩ := h
  have hkc := mincost_bounds _ _ _ hk
  cases t with
  | Lit ch => simp only [tokenLength, tokenDist, show (1#u32).val = 1 from rfl] at *; omega
  | Match d l =>
    have hm := ismatchP_bounds hv
    simp only [tokenLength, tokenDist] at *
    omega

theorem rank_cost_le {s : Aeneas.Std.Slice U8} {n c c2 : ℤ} {t t2 : Lz77.spec.Token}
    (hn : 1 ≤ n ∧ n ≤ s.val.length) (h : Candidate s n c t) (h2 : Candidate s n c2 t2)
    (hr : rank c t ≤ rank c2 t2) : c ≤ c2 := by
  have hb := candidate_bounds hn h
  have hb2 := candidate_bounds hn h2
  unfold rank at hr
  omega

theorem rank_tie {s : Aeneas.Std.Slice U8} {n c : ℤ} {t t2 : Lz77.spec.Token}
    (hn : 1 ≤ n ∧ n ≤ s.val.length) (h : Candidate s n c t) (h2 : Candidate s n c t2)
    (hr : rank c t ≤ rank c t2) :
    (tokenLength t2).val ≤ (tokenLength t).val ∧
    ((tokenLength t).val = (tokenLength t2).val → tokenDist t ≤ tokenDist t2) := by
  have hb := candidate_bounds hn h
  have hb2 := candidate_bounds hn h2
  unfold rank at hr
  omega

theorem candidate_cost_unique {s : Aeneas.Std.Slice U8} {n c c2 : ℤ} {t : Lz77.spec.Token}
    (h : Candidate s n c t) (h2 : Candidate s n c2 t) : c = c2 := by
  obtain ⟨_, k, hk, he⟩ := h
  obtain ⟨_, k2, hk2, he2⟩ := h2
  have := mincost_unique_aux _ _ _ _ hk hk2
  omega

theorem visited_mono {len dist : ℤ} {t : Lz77.spec.Token}
    (h : Visited len dist t) : Visited len (dist + 1) t := by
  cases t <;> simp only [Visited] at * <;> first | trivial | omega

theorem visited_next {len dist : ℤ} {d l : U32} {t : Lz77.spec.Token}
    (hd : (d.val : ℤ) = dist) (hl : (l.val : ℤ) = len)
    (h : Visited len (dist + 1) t) : Visited len dist t ∨ t = .Match d l := by
  by_cases ho : Visited len dist t
  · exact Or.inl ho
  · right
    cases t with
    | Lit ch => exact False.elim (ho trivial)
    | Match d2 l2 =>
      simp only [Visited] at h ho
      have he1 : d2 = d := by apply UScalar.eq_of_val_eq; omega
      have he2 : l2 = l := by apply UScalar.eq_of_val_eq; omega
      subst d2; subst l2; rfl

theorem search_keep {s : Aeneas.Std.Slice U8} {n len dist c c2 : ℤ} {t : Lz77.spec.Token} {d l : U32}
    (hi : SearchInv s n len dist c t)
    (hd : (d.val : ℤ) = dist) (hl : (l.val : ℤ) = len)
    (hc : Candidate s n c2 (.Match d l)) (hr : rank c t ≤ rank c2 (.Match d l)) :
    SearchInv s n len (dist + 1) c t := by
  refine ⟨hi.1, visited_mono hi.2.1, ?_⟩
  intro cx tx hx hv
  rcases visited_next hd hl hv with ho | he
  · exact hi.2.2 cx tx hx ho
  · subst tx
    have he := candidate_cost_unique hc hx
    subst cx
    exact hr

theorem search_replace {s : Aeneas.Std.Slice U8} {n len dist c c2 : ℤ} {t : Lz77.spec.Token} {d l : U32}
    (hi : SearchInv s n len dist c t)
    (hd : (d.val : ℤ) = dist) (hl : (l.val : ℤ) = len)
    (hc : Candidate s n c2 (.Match d l)) (hr : rank c2 (.Match d l) ≤ rank c t) :
    SearchInv s n len (dist + 1) c2 (.Match d l) := by
  refine ⟨hc, ?_, ?_⟩
  · simp only [Visited]; omega
  · intro cx tx hx hv
    rcases visited_next hd hl hv with ho | he
    · exact _root_.le_trans hr (hi.2.2 cx tx hx ho)
    · subst tx
      have he := candidate_cost_unique hc hx
      subst cx
      exact _root_.le_refl _

theorem search_skip {s : Aeneas.Std.Slice U8} {n len dist c : ℤ} {t : Lz77.spec.Token} {d l : U32}
    (hi : SearchInv s n len dist c t)
    (hd : (d.val : ℤ) = dist) (hl : (l.val : ℤ) = len)
    (hc : ∀ cx, ¬Candidate s n cx (.Match d l)) :
    SearchInv s n len (dist + 1) c t := by
  refine ⟨hi.1, visited_mono hi.2.1, ?_⟩
  intro cx tx hx hv
  rcases visited_next hd hl hv with ho | he
  · exact hi.2.2 cx tx hx ho
  · subst tx; exact False.elim (hc cx hx)

theorem search_row {s : Aeneas.Std.Slice U8} {n len dist c : ℤ} {t : Lz77.spec.Token}
    (hi : SearchInv s n len dist c t)
    (hd : 32768 < dist ∨ (s.val.length : ℤ) - n < dist) :
    SearchInv s n (len + 1) 1 c t := by
  refine ⟨hi.1, ?_, ?_⟩
  · have hv := hi.2.1
    cases t <;> simp only [Visited] at * <;> first | trivial | omega
  · intro cx tx hx hv
    apply hi.2.2 cx tx hx
    cases tx with
    | Lit ch => trivial
    | Match d l =>
      have hb := ismatchP_bounds hx.1
      simp only [Visited] at hv ⊢
      omega

def InnerInv (s : Aeneas.Std.Slice U8) (n len : ℤ)
    (x : Usize × Lz77.spec.Token × Usize × Usize) : Prop :=
  1 ≤ x.2.2.2.val ∧ x.2.2.2.val ≤ 32769 ∧
  x.2.2.1.val = (tokenLength x.2.1).val ∧
  SearchInv s n len x.2.2.2.val x.1.val x.2.1

def InnerPost (s : Aeneas.Std.Slice U8) (n len : ℤ)
    (x : Usize × Lz77.spec.Token × Usize) : Prop :=
  x.2.2.val = (tokenLength x.2.1).val ∧ SearchInv s n (len + 1) 1 x.1.val x.2.1

theorem rank_replace {s : Aeneas.Std.Slice U8} {n c c2 : ℤ} {t : Lz77.spec.Token} {d l : U32}
    (hn : 1 ≤ n ∧ n ≤ s.val.length) (hc : Candidate s n c t)
    (hc2 : Candidate s n c2 (.Match d l))
    (h : c2 < c ∨ c2 = c ∧ (tokenLength t).val < l.val) :
    rank c2 (.Match d l) ≤ rank c t := by
  have hb := candidate_bounds hn hc
  have hb2 := candidate_bounds hn hc2
  simp only [rank, tokenLength, tokenDist] at *
  omega

theorem rank_keep {s : Aeneas.Std.Slice U8} {n c c2 : ℤ} {t : Lz77.spec.Token} {d l : U32}
    (hn : 1 ≤ n ∧ n ≤ s.val.length) (hc : Candidate s n c t)
    (hc2 : Candidate s n c2 (.Match d l))
    (hv : Visited l.val d.val t)
    (h : c < c2 ∨ c = c2 ∧ l.val ≤ (tokenLength t).val) :
    rank c t ≤ rank c2 (.Match d l) := by
  have hb := candidate_bounds hn hc
  have hb2 := candidate_bounds hn hc2
  cases t <;> simp only [rank, tokenLength, tokenDist, Visited,
    show (1#u32).val = 1 from rfl] at * <;> omega

theorem inner_body_model (s : Aeneas.Std.Slice U8) (pos : Usize)
    (costs : Aeneas.Std.Slice Usize) (remaining len cost : Usize)
    (best : Lz77.spec.Token) (bestLen dist : Usize)
    (hp : pos.val < s.val.length) (hr : remaining.val = s.val.length - pos.val)
    (ht : CostTable s costs.val) (hcl : remaining.val - 1 ≤ costs.val.length)
    (hl : 3 ≤ len.val ∧ len.val ≤ 258 ∧ len.val ≤ remaining.val)
    (hi : InnerInv s remaining.val len.val (cost, best, bestLen, dist)) :
    Lz77.solution.best_at_loop0_loop0.body s pos costs remaining len cost best bestLen dist
      ⦃ r => match r with
        | .done x => InnerPost s remaining.val len.val x
        | .cont x => InnerInv s remaining.val len.val x ∧
            32769 - x.2.2.2.val < 32769 - dist.val ⦄ := by
  obtain ⟨hd0, hd1, hbl, hinv⟩ := hi
  have hn : 1 ≤ (remaining.val : ℤ) ∧ (remaining.val : ℤ) ≤ s.val.length := by omega
  have hb := candidate_bounds hn hinv.1
  simp only [Prod.fst, Prod.snd] at *
  let dd := UScalar.cast .U32 dist
  let ll := UScalar.cast .U32 len
  have hdv : dd.val = dist.val := by
    simp only [dd, UScalar.cast_val_eq]
    apply Nat.mod_eq_of_lt
    scalar_tac
  have hlv : ll.val = len.val := by
    simp only [ll, UScalar.cast_val_eq]
    apply Nat.mod_eq_of_lt
    scalar_tac
  have hpos : (s.val.length : ℤ) - remaining.val = pos.val := by omega
  unfold Lz77.solution.best_at_loop0_loop0.body
  step*
  · scalar_tac
  · have hdBound : dist.val ≤ 32768 := by scalar_tac
    split
    · rename_i hbtrue
      have hcopy : copiesP len.val s.val pos.val dist.val := b_post.mp hbtrue
      subst b
      step as ⟨rest, hrest, hrestBound⟩
      step as ⟨tailCost, htail, htailBound⟩
      step as ⟨newCost, hnew⟩
      have hc : Candidate s remaining.val newCost.val (.Match dd ll) := by
        refine ⟨?_, tailCost.val, ?_, by omega⟩
        · show ismatchP s.val _ _ _
          rw [hdv, hlv, hpos]
          exact ⟨by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac, hcopy⟩
        · have he : (remaining.val : ℤ) - ll.val = rest.val := by omega
          simpa only [tokenLength, he] using htail
      have hupdate : newCost < cost ∨ newCost = cost ∧ len > bestLen →
          SearchInv s remaining.val len.val (dist.val + 1) newCost.val (.Match dd ll) := by
        intro h
        apply search_replace hinv (by omega) (by omega) hc
        apply rank_replace hn hinv.1 hc
        scalar_tac
      have hkeep : ¬newCost < cost → (newCost ≠ cost ∨ ¬len > bestLen) →
          SearchInv s remaining.val len.val (dist.val + 1) cost.val best := by
        intro h1 h2
        apply search_keep hinv (by omega) (by omega) hc
        apply rank_keep hn hinv.1 hc
        · simpa only [hdv, hlv] using hinv.2.1
        · scalar_tac
      split
      · step as ⟨newDist, hnewDist⟩
        step as ⟨newLen, hnewLen⟩
        step as ⟨dist1, hdist1⟩
        step*
        have he : (dist1.val : ℤ) = dist.val + 1 := by omega
        have hd : newDist = dd := hnewDist
        have hll : newLen = ll := hnewLen
        subst newDist; subst newLen
        simp only [InnerInv, Prod.fst, Prod.snd]
        refine ⟨⟨by omega, by omega, hlv.symm, ?_⟩, by omega⟩
        rw [he]
        exact hupdate (Or.inl ‹newCost < cost›)
      · split
        · split
          · step as ⟨newDist, hnewDist⟩
            step as ⟨newLen, hnewLen⟩
            step as ⟨dist1, hdist1⟩
            step*
            have he : (dist1.val : ℤ) = dist.val + 1 := by omega
            have hd : newDist = dd := hnewDist
            have hll : newLen = ll := hnewLen
            subst newDist; subst newLen
            simp only [InnerInv, Prod.fst, Prod.snd]
            refine ⟨⟨by omega, by omega, hlv.symm, ?_⟩, by omega⟩
            rw [he]
            exact hupdate (Or.inr ⟨‹newCost = cost›, ‹len > bestLen›⟩)
          · step*
            have he : (dist1.val : ℤ) = dist.val + 1 := by omega
            simp only [InnerInv, Prod.fst, Prod.snd]
            refine ⟨⟨by omega, by omega, hbl, ?_⟩, by omega⟩
            rw [he]
            exact hkeep ‹¬newCost < cost› (Or.inr ‹¬len > bestLen›)
        · step*
          have he : (dist1.val : ℤ) = dist.val + 1 := by omega
          simp only [InnerInv, Prod.fst, Prod.snd]
          refine ⟨⟨by omega, by omega, hbl, ?_⟩, by omega⟩
          rw [he]
          exact hkeep ‹¬newCost < cost› (Or.inl ‹newCost ≠ cost›)
    · rename_i hbfalse
      step*
      have he : (dist1.val : ℤ) = dist.val + 1 := by omega
      simp only [InnerInv, Prod.fst, Prod.snd]
      refine ⟨⟨by omega, by omega, hbl, ?_⟩, by omega⟩
      rw [he]
      apply search_skip hinv (by omega : (dd.val : ℤ) = dist.val) (by omega : (ll.val : ℤ) = len.val)
      intro cx hc
      have hcopy := hc.1.2.2.2.2.2.2
      simp only [hdv, hlv, hpos] at hcopy
      exact hbfalse (b_post.mpr hcopy)
  · refine ⟨hbl, search_row hinv (Or.inr ?_)⟩
    scalar_tac
  · refine ⟨hbl, search_row hinv (Or.inl ?_)⟩
    scalar_tac

@[step] theorem inner_model (s : Aeneas.Std.Slice U8) (pos : Usize)
    (costs : Aeneas.Std.Slice Usize) (remaining cost : Usize)
    (best : Lz77.spec.Token) (bestLen len dist : Usize)
    (hp : pos.val < s.val.length) (hr : remaining.val = s.val.length - pos.val)
    (ht : CostTable s costs.val) (hcl : remaining.val - 1 ≤ costs.val.length)
    (hl : 3 ≤ len.val ∧ len.val ≤ 258 ∧ len.val ≤ remaining.val)
    (hi : InnerInv s remaining.val len.val (cost, best, bestLen, dist)) :
    Lz77.solution.best_at_loop0_loop0 s pos costs remaining cost best bestLen len dist
      ⦃ x => InnerPost s remaining.val len.val x ⦄ := by
  unfold Lz77.solution.best_at_loop0_loop0
  apply loop.spec_decr_nat (fun x => 32769 - x.2.2.2.val)
    (InnerInv s remaining.val len.val)
  · rintro ⟨c, t, bl, d⟩ h
    exact Aeneas.Std.WP.spec_mono (inner_body_model s pos costs remaining len c t bl d hp hr ht hcl hl h)
      (by intro r h; cases r <;> exact h)
  · exact hi

def Optimal (s : Aeneas.Std.Slice U8) (n c : ℤ) (t : Lz77.spec.Token) : Prop :=
  Candidate s n c t ∧ ∀ c2 t2, Candidate s n c2 t2 → rank c t ≤ rank c2 t2

theorem search_finish {s : Aeneas.Std.Slice U8} {n len c : ℤ} {t : Lz77.spec.Token}
    (hi : SearchInv s n len 1 c t) (he : 258 < len ∨ n < len) : Optimal s n c t := by
  refine ⟨hi.1, ?_⟩
  intro cx tx hx
  apply hi.2.2 cx tx hx
  cases tx with
  | Lit ch => trivial
  | Match d l =>
    have hb := ismatchP_bounds hx.1
    simp only [Visited]
    omega

def OuterInv (s : Aeneas.Std.Slice U8) (n : ℤ)
    (x : Usize × Lz77.spec.Token × Usize × Usize) : Prop :=
  3 ≤ x.2.2.2.val ∧ x.2.2.2.val ≤ 259 ∧
  x.2.2.1.val = (tokenLength x.2.1).val ∧
  SearchInv s n x.2.2.2.val 1 x.1.val x.2.1

theorem outer_body_model (s : Aeneas.Std.Slice U8) (pos : Usize)
    (costs : Aeneas.Std.Slice Usize) (remaining cost : Usize)
    (best : Lz77.spec.Token) (bestLen len : Usize)
    (hp : pos.val < s.val.length) (hr : remaining.val = s.val.length - pos.val)
    (ht : CostTable s costs.val) (hcl : remaining.val - 1 ≤ costs.val.length)
    (hi : OuterInv s remaining.val (cost, best, bestLen, len)) :
    Lz77.solution.best_at_loop0.body s pos costs remaining cost best bestLen len
      ⦃ r => match r with
        | .done x => Optimal s remaining.val x.1.val x.2
        | .cont x => OuterInv s remaining.val x ∧ 259 - x.2.2.2.val < 259 - len.val ⦄ := by
  obtain ⟨hl0, hl1, hbl, hinv⟩ := hi
  simp only [Prod.fst, Prod.snd] at *
  unfold Lz77.solution.best_at_loop0.body
  step*
  · exact ⟨by simp, by simp, hbl, by simpa using hinv⟩
  · simp only [OuterInv, Prod.fst, Prod.snd]
    refine ⟨⟨by omega, by scalar_tac, best_cost1_post.1, ?_⟩, by scalar_tac⟩
    have he : (len1.val : ℤ) = len.val + 1 := by omega
    rw [he]
    exact best_cost1_post.2
  · exact search_finish hinv (Or.inr (by scalar_tac))
  · exact search_finish hinv (Or.inl (by scalar_tac))

@[step] theorem outer_model (s : Aeneas.Std.Slice U8) (pos : Usize)
    (costs : Aeneas.Std.Slice Usize) (remaining cost : Usize)
    (best : Lz77.spec.Token) (bestLen len : Usize)
    (hp : pos.val < s.val.length) (hr : remaining.val = s.val.length - pos.val)
    (ht : CostTable s costs.val) (hcl : remaining.val - 1 ≤ costs.val.length)
    (hi : OuterInv s remaining.val (cost, best, bestLen, len)) :
    Lz77.solution.best_at_loop0 s pos costs remaining cost best bestLen len
      ⦃ x => Optimal s remaining.val x.1.val x.2 ⦄ := by
  unfold Lz77.solution.best_at_loop0
  apply loop.spec_decr_nat (fun x => 259 - x.2.2.2.val) (OuterInv s remaining.val)
  · rintro ⟨c, t, bl, l⟩ h
    exact Aeneas.Std.WP.spec_mono (outer_body_model s pos costs remaining c t bl l hp hr ht hcl h)
      (by intro r h; cases r <;> exact h)
  · exact hi

theorem search_initial {s : Aeneas.Std.Slice U8} {n c : ℤ} {ch : U8}
    (hc : Candidate s n c (.Lit ch)) : SearchInv s n 3 1 c (.Lit ch) := by
  refine ⟨hc, trivial, ?_⟩
  intro cx tx hx hv
  cases tx with
  | Lit ch2 =>
    have he : ch2 = ch := hx.1.trans hc.1.symm
    subst ch2
    have he := candidate_cost_unique hc hx
    subst cx
    exact _root_.le_refl _
  | Match d l =>
    have hb := ismatchP_bounds hx.1
    simp only [Visited] at hv
    omega

theorem best_at_optimal (s : Aeneas.Std.Slice U8) (pos : Usize)
    (costs : Aeneas.Std.Slice Usize) (hp : pos.val < s.val.length)
    (ht : CostTable s costs.val) (hc : s.val.length - pos.val - 1 ≤ costs.val.length) :
    Lz77.solution.best_at s pos costs
      ⦃ x => Optimal s (s.val.length - pos.val) x.1.val x.2 ⦄ := by
  unfold Lz77.solution.best_at
  step*
  simp only [OuterInv, Prod.fst, Prod.snd]
  refine ⟨by simp, by simp, by simp [tokenLength], ?_⟩
  apply search_initial
  refine ⟨?_, i2.val, ?_, by omega⟩
  · have he : (s.val.length : ℤ) - remaining.val = pos.val := by
      simp only [Slice.len_val, Slice.length] at remaining_post
      omega
    show i3 = _
    rw [he, Int.toNat_natCast, getElem!_pos s.val pos.val hp]
    exact i3_post
  · have he : (remaining.val : ℤ) - 1 = i1.val := by omega
    simpa only [tokenLength, show (1#u32).val = 1 from rfl, Nat.cast_one, he] using i2_post

theorem match_candidate {s : Aeneas.Std.Slice U8} {n d l k : ℤ}
    (hm : ismatchP s.val (s.val.length - n) d l)
    (hk : mincost_spec (n - l) s k) :
    ∃ t, Candidate s n (1 + k) t ∧ (tokenLength t).val = l ∧ tokenDist t = d := by
  have hb := ismatchP_bounds hm
  let dd := U32.ofNatCore d.toNat (by scalar_tac)
  let ll := U32.ofNatCore l.toNat (by scalar_tac)
  have hd : (dd.val : ℤ) = d := by simp only [dd, U32.ofNatCore_val_eq]; omega
  have hl : (ll.val : ℤ) = l := by simp only [ll, U32.ofNatCore_val_eq]; omega
  refine ⟨.Match dd ll, ⟨?_, k, ?_, rfl⟩, hl, hd⟩
  · show ismatchP s.val _ _ _
    simpa only [hd, hl] using hm
  · simpa only [tokenLength, hl] using hk

theorem optimal_spec {s : Aeneas.Std.Slice U8} {n c : ℤ} {t : Lz77.spec.Token}
    (hn : 1 ≤ n ∧ n ≤ s.val.length) (ho : Optimal s n c t) :
    mincost_spec n s c ∧ besttoken_spec n s t := by
  have children : ∀ r : ℤ, 0 ≤ r → r < n → ∃ k, mincost_spec r s k :=
    fun r hr hrn => mincost_exists' r s ⟨hr, by omega⟩
  have hmin : mincost_spec n s c := by
    rw [mincost_spec_iff]
    refine ⟨⟨by omega, hn.2⟩, fun h => absurd h (by omega), ?_⟩
    intro _
    obtain ⟨k, hk⟩ := children (n - 1) (by omega) (by omega)
    have hcan : Candidate s n (1 + k) (.Lit s.val[(s.val.length - n).toNat]!) := by
      refine ⟨rfl, k, ?_, rfl⟩
      simpa [tokenLength] using hk
    refine ⟨⟨k, hk, rank_cost_le hn ho.1 hcan (ho.2 _ _ hcan)⟩, ?_, ?_⟩
    · intro l d hm
      have hb := ismatchP_bounds hm
      obtain ⟨k2, hk2⟩ := children (n - l) (by omega) (by omega)
      obtain ⟨t2, ht2, _, _⟩ := match_candidate hm hk2
      exact ⟨k2, hk2, rank_cost_le hn ho.1 ht2 (ho.2 _ _ ht2)⟩
    · have hh := ho.1.2
      cases t with
      | Lit ch => left; simpa [tokenLength] using hh
      | Match d l =>
        right
        exact ⟨l.val, d.val, ho.1.1, hh⟩
  have reject : ∀ l d : ℤ, ismatchP s.val (s.val.length - n) d l →
      ((tokenLength t).val < l ∨ (tokenLength t).val = l ∧ d < tokenDist t) →
      ∃ k, mincost_spec (n - l) s k ∧ ∃ cost, mincost_spec n s cost ∧ ¬ 1 + k = cost := by
    intro l d hm better
    have hb := ismatchP_bounds hm
    obtain ⟨k, hk⟩ := children (n - l) (by omega) (by omega)
    obtain ⟨t2, ht2, hl, hd⟩ := match_candidate hm hk
    refine ⟨k, hk, c, hmin, ?_⟩
    intro he
    rw [he] at ht2
    have hr := rank_tie hn ho.1 ht2 (ho.2 _ _ ht2)
    omega
  refine ⟨hmin, ?_⟩
  rw [besttoken_spec_iff]
  refine ⟨hn, ?_⟩
  cases t with
  | Lit ch =>
    refine ⟨ho.1.1, ?_, ?_⟩
    · obtain ⟨k, hk, he⟩ := ho.1.2
      refine ⟨k, ?_, ?_⟩
      · simpa [tokenLength] using hk
      · simpa only [he] using hmin
    · intro l _ _ d _ _ hm
      apply reject l d hm
      left; simp [tokenLength]; omega
  | Match d l =>
    refine ⟨ho.1.1, ?_, ?_, ?_⟩
    · obtain ⟨k, hk, he⟩ := ho.1.2
      exact ⟨k, hk, by simpa only [he] using hmin⟩
    · intro l2 hl _ d2 _ _ hm
      apply reject l2 d2 hm
      left; simp only [tokenLength]; omega
    · intro d2 hd hdm hm
      apply reject l.val d2 hm
      right; exact ⟨rfl, hdm⟩

@[step] theorem best_at_model (s : Aeneas.Std.Slice U8) (pos : Usize)
    (costs : Aeneas.Std.Slice Usize) (hp : pos.val < s.val.length)
    (ht : CostTable s costs.val) (hc : s.val.length - pos.val - 1 ≤ costs.val.length) :
    Lz77.solution.best_at s pos costs
      ⦃ x => mincost_spec (s.val.length - pos.val) s x.1.val ∧
        besttoken_spec (s.val.length - pos.val) s x.2 ⦄ := by
  apply Aeneas.Std.WP.spec_mono (best_at_optimal s pos costs hp ht hc)
  intro x hx
  exact optimal_spec (by omega) hx

/-! ## Implementation: the two loops of compress -/

def ChoiceTable (s : Aeneas.Std.Slice U8) (choices : List Lz77.spec.Token) : Prop :=
  ∀ i : ℕ, i < choices.length → besttoken_spec (i + 1) s choices[i]!

theorem cost_table_push {s : Aeneas.Std.Slice U8} {costs : List Usize} {c : Usize}
    (h : CostTable s costs) (hc : mincost_spec (costs.length + 1) s c.val) :
    CostTable s (costs ++ [c]) := by
  intro i hi
  by_cases hl : i < costs.length
  · rw [List.getElem!_append_left costs [c] i hl]
    exact h i hl
  · have he : i = costs.length := by simp only [List.length_append, List.length_singleton] at hi; omega
    subst i
    simpa using hc

theorem choice_table_push {s : Aeneas.Std.Slice U8} {choices : List Lz77.spec.Token} {t : Lz77.spec.Token}
    (h : ChoiceTable s choices) (hc : besttoken_spec (choices.length + 1) s t) :
    ChoiceTable s (choices ++ [t]) := by
  intro i hi
  by_cases hl : i < choices.length
  · rw [List.getElem!_append_left choices [t] i hl]
    exact h i hl
  · have he : i = choices.length := by simp only [List.length_append, List.length_singleton] at hi; omega
    subst i
    simpa using hc

def BuildInv (s : Aeneas.Std.Slice U8)
    (x : alloc.vec.Vec Usize × alloc.vec.Vec Lz77.spec.Token × Usize) : Prop :=
  x.2.2.val ≤ s.val.length ∧ x.1.val.length = x.2.2.val ∧ x.2.1.val.length = x.2.2.val ∧
  CostTable s x.1.val ∧ ChoiceTable s x.2.1.val

def BuildPost (s : Aeneas.Std.Slice U8) (choices : alloc.vec.Vec Lz77.spec.Token) : Prop :=
  choices.val.length = s.val.length ∧ ChoiceTable s choices.val

theorem build_body_model (s : Aeneas.Std.Slice U8) (costs : alloc.vec.Vec Usize)
    (choices : alloc.vec.Vec Lz77.spec.Token) (n : Usize)
    (hi : BuildInv s (costs, choices, n)) :
    Lz77.solution.compress_loop0.body s costs choices n
      ⦃ r => match r with
        | .done x => BuildPost s x
        | .cont x => BuildInv s x ∧ s.val.length - x.2.2.val < s.val.length - n.val ⦄ := by
  obtain ⟨hn, hcost, hchoices, hct, hbt⟩ := hi
  simp only [Prod.fst, Prod.snd] at *
  unfold Lz77.solution.compress_loop0.body
  step*
  · simpa [alloc.vec.Vec.deref] using hct
  · simp only [alloc.vec.Vec.deref, Slice.from_val]
    simp only [Slice.len_val, Slice.length] at i2_post i2_post1
    omega
  · simp only [BuildInv, Prod.fst, Prod.snd, costs1_post, choices1_post,
      List.length_append, List.length_singleton]
    simp only [Slice.len_val, Slice.length] at i2_post i2_post1
    refine ⟨⟨by omega, by omega, by omega, ?_, ?_⟩, by scalar_tac⟩
    · apply cost_table_push hct
      have he : (s.val.length : ℤ) - i2.val = costs.val.length + 1 := by omega
      simpa only [he] using cost_post
    · apply choice_table_push hbt
      have he : (s.val.length : ℤ) - i2.val = choices.val.length + 1 := by omega
      simpa only [he] using cost_post1
  · exact ⟨by scalar_tac, hbt⟩

@[step] theorem build_model (s : Aeneas.Std.Slice U8) (costs : alloc.vec.Vec Usize)
    (choices : alloc.vec.Vec Lz77.spec.Token) (n : Usize)
    (hi : BuildInv s (costs, choices, n)) :
    Lz77.solution.compress_loop0 s costs choices n ⦃ x => BuildPost s x ⦄ := by
  unfold Lz77.solution.compress_loop0
  apply loop.spec_decr_nat (fun x => s.val.length - x.2.2.val) (BuildInv s)
  · rintro ⟨c, t, n⟩ h
    exact Aeneas.Std.WP.spec_mono (build_body_model s c t n h)
      (by intro r h; cases r <;> exact h)
  · exact hi

def PrefixValid (s : Aeneas.Std.Slice U8) (ts : List Lz77.spec.Token) : Prop :=
  ∀ i : ℕ, i < ts.length → besttoken_spec (s.val.length - byteCount (ts.take i)) s ts[i]!

theorem prefix_push {s : Aeneas.Std.Slice U8} {ts : List Lz77.spec.Token} {t : Lz77.spec.Token}
    (h : PrefixValid s ts) (ht : besttoken_spec (s.val.length - byteCount ts) s t) :
    PrefixValid s (ts ++ [t]) := by
  intro i hi
  by_cases hl : i < ts.length
  · have htake : (ts ++ [t]).take i = ts.take i := by
      simp [List.take_append, Nat.sub_eq_zero_of_le (Nat.le_of_lt hl)]
    rw [htake, List.getElem!_append_left ts [t] i hl]
    exact h i hl
  · have he : i = ts.length := by simp only [List.length_append, List.length_singleton] at hi; omega
    subst i
    simpa using ht

def EmitInv (s : Aeneas.Std.Slice U8) (x : alloc.vec.Vec Lz77.spec.Token × Usize) : Prop :=
  x.2.val ≤ s.val.length ∧ x.1.val.length ≤ x.2.val ∧
  byteCount x.1.val = x.2.val ∧ PrefixValid s x.1.val

theorem emit_body_model (s : Aeneas.Std.Slice U8) (choices output : alloc.vec.Vec Lz77.spec.Token)
    (pos : Usize) (hc : BuildPost s choices) (hi : EmitInv s (output, pos)) :
    Lz77.solution.compress_loop1.body s choices output pos
      ⦃ r => match r with
        | .done x => compress_spec s x
        | .cont x => EmitInv s x ∧ s.val.length - x.2.val < s.val.length - pos.val ⦄ := by
  obtain ⟨hp, hol, hbytes, hvalid⟩ := hi
  obtain ⟨hcl, hchoices⟩ := hc
  simp only [Prod.fst, Prod.snd] at *
  unfold Lz77.solution.compress_loop1.body
  dsimp only
  split
  · step as ⟨remaining, hremaining, hremainingBound⟩
    step as ⟨idx, hidx, hidxBound⟩
    step as ⟨token, htoken⟩
    have hbt := hchoices idx.val (by scalar_tac)
    have he : (idx.val : ℤ) + 1 = s.val.length - pos.val := by
      simp only [Slice.len_val, Slice.length] at hremaining hremainingBound
      omega
    rw [he] at hbt
    have htok : choices.val[idx.val]! = token := by
      rw [getElem!_pos choices.val idx.val (by scalar_tac)]
      exact htoken.symm
    rw [htok] at hbt
    have hlen := bestP_len ((besttoken_spec_iff _ _ _).1 hbt)
    step*
    have hcast : i5.val = (tokenLength token).val := by scalar_tac
    simp only [EmitInv, Prod.fst, Prod.snd, output1_post, List.length_append,
      List.length_singleton, byteCount_append, byteCount_singleton]
    refine ⟨⟨by omega, by omega, by omega, ?_⟩, by scalar_tac⟩
    apply prefix_push hvalid
    simpa only [hbytes] using hbt
  · have he : pos.val = s.val.length := by scalar_tac
    simp only [Aeneas.Std.WP.spec_ok]
    rw [compress_spec_iff]
    exact ⟨by omega, hvalid⟩

@[step] theorem emit_model (s : Aeneas.Std.Slice U8) (choices output : alloc.vec.Vec Lz77.spec.Token)
    (pos : Usize) (hc : BuildPost s choices) (hi : EmitInv s (output, pos)) :
    Lz77.solution.compress_loop1 s choices output pos ⦃ x => compress_spec s x ⦄ := by
  unfold Lz77.solution.compress_loop1
  apply loop.spec_decr_nat (fun x => s.val.length - x.2.val) (EmitInv s)
  · rintro ⟨o, p⟩ h
    exact Aeneas.Std.WP.spec_mono (emit_body_model s choices o p hc h)
      (by intro r h; cases r <;> exact h)
  · exact hi

theorem compress.impl_correct (s : Aeneas.Std.Slice U8) (h : compress_pre s) :
    Lz77.spec.compress s ⦃ ts => compress_spec s ts ⦄ := by
  unfold Lz77.spec.compress Lz77.solution.compress
  step*
  · simp [BuildInv, CostTable, ChoiceTable]
  · simp [EmitInv, PrefixValid]

end Lz77.Proofs
