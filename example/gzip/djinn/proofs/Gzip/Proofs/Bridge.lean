/-  Bridge.lean — every leaf-based relation of `Gzip.Spec` is equivalent to its former
    first-order form in `Gzip.Old` (OldSpec.lean), against which the helper modules are
    written: `f_spec_iff : f_spec args ↔ Gzip.Old.f_spec (views)`.  Selection functions of
    functional relations read the relation (`exists_sel_iff_of_unique`), so each bridge is
    `simp [djinn_leaves]` plus the callee bridges and uniqueness. -/
import Aeneas
import Gzip.Spec
import Gzip.Code.Funs
import Gzip.Vocab
import Gzip.Proofs.OldSpec
import Gzip.Proofs.Decode.Decoding
import Gzip.Proofs.Decode.Huffman
import Gzip.Proofs.Decode.Encoding
import Gzip.Proofs.Decode.Parsing

open Aeneas Std Result
open Gzip.Spec
open Djinn.Vocab

set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Gzip.Proofs.Bridge


theorem deref_val {T : Type} (v : alloc.vec.Vec T) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref, Slice.from_val]

theorem sel_ok_iff {A O : Type} {R : A → O → Prop} {sel : A → Result O} (hsel : Selects R sel)
    (hu : ∀ a v w, R a v → R a w → v = w) (a : A) (v : O) : sel a = ok v ↔ R a v := by
  constructor
  · exact hsel.1 a v
  · intro h
    obtain ⟨w, hw⟩ := hsel.2 a ⟨v, h⟩
    have := hsel.1 a w hw
    rw [hu a v w h this]; exact hw

theorem exists_sel_iff_of_unique {A O : Type} {R : A → O → Prop} (hu : ∀ a v w, R a v → R a w → v = w)
    {P : (A → Result O) → Prop} {Q : Prop}
    (hP : ∀ sel, (∀ a v, sel a = ok v ↔ R a v) → (P sel ↔ Q)) :
    (∃ sel, Selects R sel ∧ P sel) ↔ Q := by
  constructor
  · rintro ⟨sel, hsel, h⟩
    exact (hP sel (sel_ok_iff hsel hu)).1 h
  · intro h
    obtain ⟨sel, hsel⟩ := exists_selects R
    exact ⟨sel, hsel, (hP sel (sel_ok_iff hsel hu)).2 h⟩

theorem exists_unique_iff {O : Type} {R : O → Prop} {v : O} (hv : R v) (hu : ∀ x y, R x → R y → x = y)
    (P : O → Prop) : (∃ y, R y ∧ P y) ↔ P v := by
  constructor
  · rintro ⟨y, hy, hp⟩; rwa [hu y v hy hv] at hp
  · intro h; exact ⟨v, hv, h⟩

theorem ite_ok_true (c : Prop) [Decidable c] (d : Bool) :
    ((if c then ok d else ok false) = ok true) ↔ (c ∧ d = true) := by
  split <;> simp [*]

theorem ite_ok_true' (c : Prop) [Decidable c] (x : Result Bool) :
    ((if c then x else ok false) = ok true) ↔ (c ∧ x = ok true) := by
  split <;> simp [*]

theorem and_congr_assoc {A A1 A2 B B' : Prop} (h1 : A ↔ A1 ∧ A2) (h2 : B ↔ B') : (A ∧ B) ↔ (A1 ∧ A2 ∧ B') := by
  rw [h1, h2, and_assoc]

/-- Strip the shared implications and left conjuncts of an equivalence. -/
macro "peel" : tactic => `(tactic| repeat' first | (apply imp_congr_right; intro _) | (apply and_congr Iff.rfl) | intro _)

theorem ite_ok_decide (c d : Prop) [Decidable c] [Decidable d] (b : Bool) :
    ((if c then ok (decide d) else ok false) = ok b) ↔ (b = decide (c ∧ d)) := by
  split <;> simp [*, eq_comm]

theorem ite_ok_decide' (c d : Prop) [Decidable c] [Decidable d] (b : Bool) :
    ((if c then ok true else ok (decide d)) = ok b) ↔ (b = decide (c ∨ d)) := by
  split <;> simp [*, eq_comm]

theorem dite_ok_of {c : Prop} [Decidable c] (hc : c) {T : Type} (f : c → T) (e : Error) :
    (if h : c then ok (f h) else fail e) = ok (f hc) := by
  rw [dite_eq_left hc]

theorem ite_fail_of {c : Prop} [Decidable c] (hc : ¬ c) {T : Type} (x : T) (e : Error) :
    (if c then fail e else ok x) = ok x := by
  rw [if_neg hc]

theorem ite_ok_of {c : Prop} [Decidable c] (hc : c) {T : Type} (x : T) (e : Error) :
    (if c then ok x else fail e) = ok x := by
  rw [if_pos hc]

theorem guard_and (p q : Prop) : (p ∧ (p → q)) ↔ p ∧ q := by tauto

/-! ## bit -/

theorem bit_spec_iff (s : Aeneas.Std.Slice U8) (i b : ℤ) : bit_spec s i b ↔ Gzip.Old.bit_spec s.val i b := by
  unfold bit_spec Gzip.Old.bit_spec bit_pre Gzip.Old.bit_pre
  simp [djinn_leaves, bind_ok_iff', ite_ok_true]
  intro h0 h1
  have hb : (i / 8).toNat < s.val.length := by omega
  simp (disch := omega) [dite_ok_of, ite_fail_of, List.getElem?_eq_getElem hb]

theorem bit_unique' : ∀ (a : Aeneas.Std.Slice U8 × ℤ) (v w : ℤ), bit_spec a.1 a.2 v → bit_spec a.1 a.2 w → v = w := by
  intro a v w hv hw
  rw [bit_spec_iff] at hv hw
  exact Gzip.Proofs.Decode.Decoding.bit_unique _ _ _ _ hv hw

/-! ## field -/

theorem field_spec_iff (s : Aeneas.Std.Slice U8) (i n v : ℤ) : field_spec s i n v ↔ Gzip.Old.field_spec s.val i n v := by
  generalize hm : n.toNat = m
  induction m using Nat.strong_induction_on generalizing s i n v with
  | h m ih =>
  rw [field_spec, Gzip.Old.field_spec]
  unfold field_pre Gzip.Old.field_pre
  simp [djinn_leaves, bind_ok_iff']
  intro hn
  apply imp_congr_right; intro _
  apply and_congr Iff.rfl
  apply imp_congr_right
  intro hz
  have hu : ∀ (a : Aeneas.Std.Slice U8 × ℤ × ℤ) (v w : ℤ),
      (Djinn.Vocab.measure (ok a.2.2) < Djinn.Vocab.measure (ok n) ∧ field_spec a.1 a.2.1 a.2.2 v) →
      (Djinn.Vocab.measure (ok a.2.2) < Djinn.Vocab.measure (ok n) ∧ field_spec a.1 a.2.1 a.2.2 w) → v = w := by
    rintro a v w ⟨hlt, hv⟩ ⟨_, hw⟩
    simp [Djinn.Vocab.measure] at hlt
    rw [ih _ (by omega) _ _ _ _ rfl] at hv hw
    exact Gzip.Proofs.Decode.Decoding.field_unique _ _ _ _ _ hv hw
  apply exists_sel_iff_of_unique bit_unique'
  intro sb hsb
  apply exists_sel_iff_of_unique hu
  intro sf hsf
  simp only [hsb, hsf, bit_spec_iff, Djinn.Vocab.measure]
  have hlt : (n - 1).toNat < m := by omega
  simp [ih _ hlt _ _ _ _ rfl, guard_and, show 0 < n by omega]

theorem field_unique' : ∀ (a : Aeneas.Std.Slice U8 × ℤ × ℤ) (v w : ℤ),
    field_spec a.1 a.2.1 a.2.2 v → field_spec a.1 a.2.1 a.2.2 w → v = w := by
  intro a v w hv hw
  rw [field_spec_iff] at hv hw
  exact Gzip.Proofs.Decode.Decoding.field_unique _ _ _ _ _ hv hw

/-! ## code -/

theorem code_spec_iff (s : Aeneas.Std.Slice U8) (i n v : ℤ) : code_spec s i n v ↔ Gzip.Old.code_spec s.val i n v := by
  generalize hm : n.toNat = m
  induction m using Nat.strong_induction_on generalizing s i n v with
  | h m ih =>
  rw [code_spec, Gzip.Old.code_spec]
  unfold code_pre Gzip.Old.code_pre
  simp [djinn_leaves, bind_ok_iff']
  intro hn
  apply imp_congr_right; intro _
  apply and_congr Iff.rfl
  apply imp_congr_right
  intro hz
  have hu : ∀ (a : Aeneas.Std.Slice U8 × ℤ × ℤ) (v w : ℤ),
      (Djinn.Vocab.measure (ok a.2.2) < Djinn.Vocab.measure (ok n) ∧ code_spec a.1 a.2.1 a.2.2 v) →
      (Djinn.Vocab.measure (ok a.2.2) < Djinn.Vocab.measure (ok n) ∧ code_spec a.1 a.2.1 a.2.2 w) → v = w := by
    rintro a v w ⟨hlt, hv⟩ ⟨_, hw⟩
    simp [Djinn.Vocab.measure] at hlt
    rw [ih _ (by omega) _ _ _ _ rfl] at hv hw
    exact Gzip.Proofs.Decode.Decoding.code_unique _ _ _ _ _ hv hw
  apply exists_sel_iff_of_unique hu
  intro sc hsc
  apply exists_sel_iff_of_unique bit_unique'
  intro sb hsb
  simp only [hsb, hsc, bit_spec_iff, Djinn.Vocab.measure]
  have hlt : (n - 1).toNat < m := by omega
  simp [ih _ hlt _ _ _ _ rfl, show 0 < n by omega]

theorem code_unique' : ∀ (a : Aeneas.Std.Slice U8 × ℤ × ℤ) (v w : ℤ),
    code_spec a.1 a.2.1 a.2.2 v → code_spec a.1 a.2.1 a.2.2 w → v = w := by
  intro a v w hv hw
  rw [code_spec_iff] at hv hw
  exact Gzip.Proofs.Decode.Decoding.code_unique _ _ _ _ _ hv hw

/-! ## u16le, u32le -/

theorem u16le_spec_iff (s : Aeneas.Std.Slice U8) (i v : ℤ) : u16le_spec s i v ↔ Gzip.Old.u16le_spec s.val i v := by
  unfold u16le_spec Gzip.Old.u16le_spec u16le_pre Gzip.Old.u16le_pre
  simp [djinn_leaves, bind_ok_iff', ite_ok_true]
  intro h0 h1
  have hb : i.toNat < s.val.length := by omega
  have hb1 : (i + 1).toNat < s.val.length := by omega
  simp (disch := omega) [dite_ok_of, List.getElem?_eq_getElem hb, List.getElem?_eq_getElem hb1]

theorem u16le_unique_old (s : List U8) (i x y : ℤ) (hx : Gzip.Old.u16le_spec s i x) (hy : Gzip.Old.u16le_spec s i y) : x = y :=
  hx.2.2.trans hy.2.2.symm

theorem u16le_unique' : ∀ (a : Aeneas.Std.Slice U8 × ℤ) (v w : ℤ), u16le_spec a.1 a.2 v → u16le_spec a.1 a.2 w → v = w := by
  intro a v w hv hw
  rw [u16le_spec_iff] at hv hw
  exact u16le_unique_old _ _ _ _ hv hw

theorem u32le_spec_iff (s : Aeneas.Std.Slice U8) (i v : ℤ) : u32le_spec s i v ↔ Gzip.Old.u32le_spec s.val i v := by
  unfold u32le_spec Gzip.Old.u32le_spec u32le_pre Gzip.Old.u32le_pre
  simp only [true_and]
  apply exists_sel_iff_of_unique u16le_unique'
  intro sel hsel
  simp [djinn_leaves, bind_ok_iff', hsel, u16le_spec_iff]

/-! ## shorter -/

theorem shorter_spec_iff (lens : Aeneas.Std.Slice U8) (k n c : ℤ) : shorter_spec lens k n c ↔ Gzip.Old.shorter_spec lens.val k n c := by
  generalize hm : k.toNat = m
  induction m using Nat.strong_induction_on generalizing lens k n c with
  | h m ih =>
  rw [shorter_spec, Gzip.Old.shorter_spec]
  unfold shorter_pre Gzip.Old.shorter_pre
  simp [djinn_leaves, bind_ok_iff', ite_ok_true, -Bool.exists_bool, -Int.pred_toNat]
  intro hk0 hkl
  apply imp_congr_right; intro _
  have hu : ∀ (a : Aeneas.Std.Slice U8 × ℤ × ℤ) (v w : ℤ),
      (Djinn.Vocab.measure (ok a.2.1) < Djinn.Vocab.measure (ok k) ∧ shorter_spec a.1 a.2.1 a.2.2 v) →
      (Djinn.Vocab.measure (ok a.2.1) < Djinn.Vocab.measure (ok k) ∧ shorter_spec a.1 a.2.1 a.2.2 w) → v = w := by
    rintro a v w ⟨hlt, hv⟩ ⟨_, hw⟩
    simp [Djinn.Vocab.measure] at hlt
    rw [ih _ (by omega) _ _ _ _ rfl] at hv hw
    exact Gzip.Proofs.Decode.Decoding.shorter_unique _ _ _ _ _ hv hw
  by_cases hk : k = 0
  · simp [hk]
  have hb : (k - 1).toNat < lens.val.length := by omega
  have hlt : (k - 1).toNat < m := by omega
  simp (disch := omega) [hk, dite_ok_of, List.getElem?_eq_getElem hb, -Bool.exists_bool, -Int.pred_toNat, ite_ok_decide]
  apply imp_congr_right; intro _
  by_cases h1 : 1 ≤ (lens.val[(k - 1).toNat]'hb).val
  · by_cases h2 : ((lens.val[(k - 1).toNat]'hb).val : ℤ) < n
    · simp [h1, h2, _root_.not_le.mpr h2, -Int.pred_toNat]
      apply exists_sel_iff_of_unique hu
      intro sel hsel
      simp (disch := omega) [hsel, ih _ hlt _ _ _ _ rfl, Djinn.Vocab.measure, ite_fail_of, -Int.pred_toNat]
    · simp [h1, h2, _root_.not_lt.mp h2, -Int.pred_toNat]
      apply exists_sel_iff_of_unique hu
      intro sel hsel
      simp [hsel, ih _ hlt _ _ _ _ rfl, Djinn.Vocab.measure, show 0 < k by omega, -Int.pred_toNat]
  · simp [h1, -Int.pred_toNat]
    apply exists_sel_iff_of_unique hu
    intro sel hsel
    simp [hsel, ih _ hlt _ _ _ _ rfl, Djinn.Vocab.measure, show 0 < k by omega, -Int.pred_toNat]

theorem shorter_unique' : ∀ (a : Aeneas.Std.Slice U8 × ℤ × ℤ) (v w : ℤ),
    shorter_spec a.1 a.2.1 a.2.2 v → shorter_spec a.1 a.2.1 a.2.2 w → v = w := by
  intro a v w hv hw
  rw [shorter_spec_iff] at hv hw
  exact Gzip.Proofs.Decode.Decoding.shorter_unique _ _ _ _ _ hv hw

/-! ## earlier -/

theorem earlier_spec_iff (lens : Aeneas.Std.Slice U8) (k n c : ℤ) : earlier_spec lens k n c ↔ Gzip.Old.earlier_spec lens.val k n c := by
  generalize hm : k.toNat = m
  induction m using Nat.strong_induction_on generalizing lens k n c with
  | h m ih =>
  rw [earlier_spec, Gzip.Old.earlier_spec]
  unfold earlier_pre Gzip.Old.earlier_pre
  simp [djinn_leaves, bind_ok_iff', ite_ok_true, -Bool.exists_bool, -Int.pred_toNat]
  intro hk0 hkl
  apply imp_congr_right; intro _
  have hu : ∀ (a : Aeneas.Std.Slice U8 × ℤ × ℤ) (v w : ℤ),
      (Djinn.Vocab.measure (ok a.2.1) < Djinn.Vocab.measure (ok k) ∧ earlier_spec a.1 a.2.1 a.2.2 v) →
      (Djinn.Vocab.measure (ok a.2.1) < Djinn.Vocab.measure (ok k) ∧ earlier_spec a.1 a.2.1 a.2.2 w) → v = w := by
    rintro a v w ⟨hlt, hv⟩ ⟨_, hw⟩
    simp [Djinn.Vocab.measure] at hlt
    rw [ih _ (by omega) _ _ _ _ rfl] at hv hw
    exact Gzip.Proofs.Decode.Decoding.earlier_unique _ _ _ _ _ hv hw
  by_cases hk : k = 0
  · simp [hk]
  have hb : (k - 1).toNat < lens.val.length := by omega
  have hlt : (k - 1).toNat < m := by omega
  simp (disch := omega) [hk, dite_ok_of, -Bool.exists_bool, -Int.pred_toNat]
  apply imp_congr_right; intro _
  by_cases h1 : ((lens.val[(k - 1).toNat]'hb).val : ℤ) = n
  · simp [h1, -Int.pred_toNat]
    apply exists_sel_iff_of_unique hu
    intro sel hsel
    simp [hsel, ih _ hlt _ _ _ _ rfl, Djinn.Vocab.measure, show 0 < k by omega, -Int.pred_toNat]
  · simp [h1, -Int.pred_toNat]
    apply exists_sel_iff_of_unique hu
    intro sel hsel
    simp [hsel, ih _ hlt _ _ _ _ rfl, Djinn.Vocab.measure, show 0 < k by omega, -Int.pred_toNat]

theorem earlier_unique' : ∀ (a : Aeneas.Std.Slice U8 × ℤ × ℤ) (v w : ℤ),
    earlier_spec a.1 a.2.1 a.2.2 v → earlier_spec a.1 a.2.1 a.2.2 w → v = w := by
  intro a v w hv hw
  rw [earlier_spec_iff] at hv hw
  exact Gzip.Proofs.Decode.Decoding.earlier_unique _ _ _ _ _ hv hw

/-! ## codeword -/

theorem codeword_spec_iff (lens : Aeneas.Std.Slice U8) (sym c : ℤ) : codeword_spec lens sym c ↔ Gzip.Old.codeword_spec lens.val sym c := by
  unfold codeword_spec Gzip.Old.codeword_spec codeword_pre Gzip.Old.codeword_pre
  simp [djinn_leaves, bind_ok_iff', ite_ok_true]
  intro h0 h1
  have hb : sym.toNat < lens.val.length := by omega
  simp (disch := omega) [dite_ok_of, List.getElem?_eq_getElem hb]
  apply exists_sel_iff_of_unique shorter_unique'; intro s1 hs1
  apply exists_sel_iff_of_unique earlier_unique'; intro s2 hs2
  simp [hs1, hs2, shorter_spec_iff, earlier_spec_iff]

theorem codeword_unique' : ∀ (a : Aeneas.Std.Slice U8 × ℤ) (v w : ℤ),
    codeword_spec a.1 a.2 v → codeword_spec a.1 a.2 w → v = w := by
  intro a v w hv hw
  rw [codeword_spec_iff] at hv hw
  exact Gzip.Proofs.Decode.Encoding.codeword_unique _ _ _ _ hv hw

/-! ## valid -/

theorem shorter_exists_old (lens : List U8) (k n : ℤ) (hk : 0 ≤ k ∧ k ≤ (lens.length : ℤ)) :
    ∃ c, Gzip.Old.shorter_spec lens k n c := by
  generalize hm : k.toNat = m
  induction m using Nat.strong_induction_on generalizing k with
  | h m ih =>
  by_cases hk0 : k = 0
  · refine ⟨0, ?_⟩
    rw [Gzip.Old.shorter_spec]
    exact ⟨hk, fun _ => ⟨fun _ => rfl, fun h => absurd hk0 h⟩⟩
  · obtain ⟨c, hc⟩ := ih (k - 1).toNat (by omega) (k - 1) ⟨by omega, by omega⟩ rfl
    by_cases hl : 1 ≤ ((lens[(k - 1).toNat]!).val : ℤ) ∧ ((lens[(k - 1).toNat]!).val : ℤ) < n
    · refine ⟨c + 2 ^ (n - ((lens[(k - 1).toNat]!).val : ℤ)).toNat, ?_⟩
      rw [Gzip.Old.shorter_spec]
      exact ⟨hk, fun _ => ⟨fun h => absurd h hk0, fun _ => ⟨fun _ => ⟨c, hc, rfl⟩, fun h => absurd hl h⟩⟩⟩
    · refine ⟨c, ?_⟩
      rw [Gzip.Old.shorter_spec]
      exact ⟨hk, fun _ => ⟨fun h => absurd h hk0, fun _ => ⟨fun h => absurd h hl, fun _ => hc⟩⟩⟩

theorem valid_spec_iff (lens : Aeneas.Std.Slice U8) (n : ℤ) (b : Bool) : valid_spec lens n b ↔ Gzip.Old.valid_spec lens.val n b := by
  unfold valid_spec Gzip.Old.valid_spec valid_pre Gzip.Old.valid_pre
  simp [djinn_leaves, bind_ok_iff', allM_ok', -Bool.exists_bool]
  intro hn
  apply exists_sel_iff_of_unique shorter_unique'; intro sel hsel
  obtain ⟨v, hv⟩ := shorter_exists_old lens.val lens.val.length (n + 1) ⟨by omega, by omega⟩
  have hv' : shorter_spec lens (lens.val.length : ℤ) (n + 1) v := (shorter_spec_iff _ _ _ _).2 hv
  have hu := Gzip.Proofs.Decode.Decoding.shorter_unique lens.val (lens.val.length : ℤ) (n + 1)
  have hu' : ∀ x y, shorter_spec lens (lens.val.length : ℤ) (n + 1) x → shorter_spec lens (lens.val.length : ℤ) (n + 1) y → x = y :=
    fun x y hx hy => hu x y ((shorter_spec_iff _ _ _ _).1 hx) ((shorter_spec_iff _ _ _ _).1 hy)
  simp only [hsel, exists_unique_iff hv hu]
  by_cases hq : ∀ x ∈ lens.val, (x.val : ℤ) ≤ n
  · simp (disch := omega) [iff_true_intro hq, ite_fail_of, bind_ok_iff, bind_ok_iff', exists_unique_iff hv' hu', hsel]
    cases b <;> simp
  · simp [hq]

/-! ## symbol -/

theorem symbol_spec_iff (s : Aeneas.Std.Slice U8) (i : ℤ) (lens : Aeneas.Std.Slice U8) (sym : ℤ) :
    symbol_spec s i lens sym ↔ Gzip.Old.symbol_spec s.val i lens.val sym := by
  unfold symbol_spec Gzip.Old.symbol_spec symbol_pre Gzip.Old.symbol_pre
  simp [djinn_leaves, bind_ok_iff', ite_ok_true]
  intro h0 h1
  have hb : sym.toNat < lens.val.length := by omega
  simp (disch := omega) [dite_ok_of, List.getElem?_eq_getElem hb]
  intro _
  apply exists_sel_iff_of_unique code_unique'; intro s1 hs1
  apply exists_sel_iff_of_unique codeword_unique'; intro s2 hs2
  simp [hs1, hs2, code_spec_iff, codeword_spec_iff]
  exact exists_congr fun y => and_comm

theorem symbol_unique' : ∀ (a : Aeneas.Std.Slice U8 × ℤ × Aeneas.Std.Slice U8) (v w : ℤ),
    symbol_spec a.1 a.2.1 a.2.2 v → symbol_spec a.1 a.2.1 a.2.2 w → v = w := by
  intro a v w hv hw
  rw [symbol_spec_iff] at hv hw
  exact Gzip.Proofs.Decode.Huffman.symbol_unique _ _ _ _ _ hv hw

/-! ## fixedlen, fixedlit, fixeddist -/

theorem fixedlen_spec_iff (sym n : ℤ) : fixedlen_spec sym n ↔ Gzip.Old.fixedlen_spec sym n := by
  unfold fixedlen_spec Gzip.Old.fixedlen_spec fixedlen_pre Gzip.Old.fixedlen_pre
  simp [djinn_leaves, bind_ok_iff']
  split_ifs <;> simp [eq_comm]

theorem fixedlen_unique' : ∀ (a : ℤ) (v w : ℤ), fixedlen_spec a v → fixedlen_spec a w → v = w := by
  intro a v w hv hw
  rw [fixedlen_spec_iff] at hv hw
  exact hv.2.trans hw.2.symm

theorem fixedlit_spec_iff (lens : alloc.vec.Vec U8) : fixedlit_spec lens ↔ Gzip.Old.fixedlit_spec lens.val := by
  unfold fixedlit_spec Gzip.Old.fixedlit_spec fixedlit_pre Gzip.Old.fixedlit_pre
  simp [djinn_leaves, bind_ok_iff', deref_val]
  intro hlen
  apply forall_congr'; intro k; apply imp_congr_right; intro hk0; apply imp_congr_right; intro hk
  have hb : k.toNat < lens.val.length := by omega
  simp (disch := omega) [dite_ok_of, List.getElem?_eq_getElem hb]
  apply exists_sel_iff_of_unique fixedlen_unique'; intro sel hsel
  simp [hsel, fixedlen_spec_iff]

theorem fixeddist_spec_iff (lens : alloc.vec.Vec U8) : fixeddist_spec lens ↔ Gzip.Old.fixeddist_spec lens.val := by
  unfold fixeddist_spec Gzip.Old.fixeddist_spec fixeddist_pre Gzip.Old.fixeddist_pre
  simp [djinn_leaves, bind_ok_iff', deref_val]

/-! ## lextra, lbase, dextra, dbase -/

theorem lextra_spec_iff (k e : ℤ) : lextra_spec k e ↔ Gzip.Old.lextra_spec k e := by
  unfold lextra_spec Gzip.Old.lextra_spec lextra_pre Gzip.Old.lextra_pre
  simp [djinn_leaves, bind_ok_iff', ite_ok_true, ite_ok_decide', -Bool.exists_bool]

theorem lextra_unique' : ∀ (a : ℤ) (v w : ℤ), lextra_spec a v → lextra_spec a w → v = w := by
  intro a v w hv hw
  rw [lextra_spec_iff] at hv hw
  exact Gzip.Proofs.Decode.Parsing.lextra_unique _ _ _ hv hw

theorem lextra_nonneg_old (k e : ℤ) (h : Gzip.Old.lextra_spec k e) : 0 ≤ e := by
  obtain ⟨_, hk, he⟩ := h
  by_cases hc : k < 8 ∨ k = 28
  · have := he.1 hc; omega
  · have := he.2 hc; omega

theorem dextra_spec_iff (k e : ℤ) : dextra_spec k e ↔ Gzip.Old.dextra_spec k e := by
  unfold dextra_spec Gzip.Old.dextra_spec dextra_pre Gzip.Old.dextra_pre
  simp [djinn_leaves, bind_ok_iff', ite_ok_true, -Bool.exists_bool]

theorem dextra_unique' : ∀ (a : ℤ) (v w : ℤ), dextra_spec a v → dextra_spec a w → v = w := by
  intro a v w hv hw
  rw [dextra_spec_iff] at hv hw
  exact Gzip.Proofs.Decode.Parsing.dextra_unique _ _ _ hv hw

theorem dextra_nonneg_old (k e : ℤ) (h : Gzip.Old.dextra_spec k e) : 0 ≤ e := by
  obtain ⟨_, hk, he⟩ := h
  by_cases hc : k < 4
  · have := he.1 hc; omega
  · have := he.2 hc; omega

theorem lbase_spec_iff (k b : ℤ) : lbase_spec k b ↔ Gzip.Old.lbase_spec k b := by
  generalize hm : k.toNat = m
  induction m using Nat.strong_induction_on generalizing k b with
  | h m ih =>
  rw [lbase_spec, Gzip.Old.lbase_spec]
  unfold lbase_pre Gzip.Old.lbase_pre
  simp [djinn_leaves, bind_ok_iff', -Bool.exists_bool, guard_and]
  intros
  apply imp_congr_right; intro hk0
  apply and_congr Iff.rfl
  apply imp_congr_right; intro hk28
  have hu : ∀ (a : ℤ) (v w : ℤ),
      (Djinn.Vocab.measure (ok a) < Djinn.Vocab.measure (ok k) ∧ lbase_spec a v) →
      (Djinn.Vocab.measure (ok a) < Djinn.Vocab.measure (ok k) ∧ lbase_spec a w) → v = w := by
    rintro a v w ⟨hlt, hv⟩ ⟨_, hw⟩
    simp [Djinn.Vocab.measure] at hlt
    rw [ih _ (by omega) _ _ rfl] at hv hw
    exact Gzip.Proofs.Decode.Parsing.lbase_unique _ _ _ hv hw
  have hlt : (k - 1).toNat < m := by omega
  apply exists_sel_iff_of_unique hu; intro s1 hs1
  apply exists_sel_iff_of_unique lextra_unique'; intro s2 hs2
  simp [hs1, hs2, lextra_spec_iff, Djinn.Vocab.measure, ih _ hlt _ _ rfl, show 0 < k by omega]
  apply exists_congr; intro y
  apply and_congr Iff.rfl
  apply exists_congr; intro y1
  apply and_congr_right; intro hy1
  have := lextra_nonneg_old _ _ hy1
  simp (disch := omega) [ite_fail_of]

theorem lbase_unique' : ∀ (a : ℤ) (v w : ℤ), lbase_spec a v → lbase_spec a w → v = w := by
  intro a v w hv hw
  rw [lbase_spec_iff] at hv hw
  exact Gzip.Proofs.Decode.Parsing.lbase_unique _ _ _ hv hw

theorem dbase_spec_iff (k b : ℤ) : dbase_spec k b ↔ Gzip.Old.dbase_spec k b := by
  generalize hm : k.toNat = m
  induction m using Nat.strong_induction_on generalizing k b with
  | h m ih =>
  rw [dbase_spec, Gzip.Old.dbase_spec]
  unfold dbase_pre Gzip.Old.dbase_pre
  simp [djinn_leaves, bind_ok_iff', -Bool.exists_bool, guard_and]
  intros
  apply imp_congr_right; intro hk0
  have hu : ∀ (a : ℤ) (v w : ℤ),
      (Djinn.Vocab.measure (ok a) < Djinn.Vocab.measure (ok k) ∧ dbase_spec a v) →
      (Djinn.Vocab.measure (ok a) < Djinn.Vocab.measure (ok k) ∧ dbase_spec a w) → v = w := by
    rintro a v w ⟨hlt, hv⟩ ⟨_, hw⟩
    simp [Djinn.Vocab.measure] at hlt
    rw [ih _ (by omega) _ _ rfl] at hv hw
    exact Gzip.Proofs.Decode.Parsing.dbase_unique _ _ _ hv hw
  have hlt : (k - 1).toNat < m := by omega
  apply exists_sel_iff_of_unique hu; intro s1 hs1
  apply exists_sel_iff_of_unique dextra_unique'; intro s2 hs2
  simp [hs1, hs2, dextra_spec_iff, Djinn.Vocab.measure, ih _ hlt _ _ rfl, show 0 < k by omega]
  apply exists_congr; intro y
  apply and_congr Iff.rfl
  apply exists_congr; intro y1
  apply and_congr_right; intro hy1
  have := dextra_nonneg_old _ _ hy1
  simp (disch := omega) [ite_fail_of]

theorem dbase_unique' : ∀ (a : ℤ) (v w : ℤ), dbase_spec a v → dbase_spec a w → v = w := by
  intro a v w hv hw
  rw [dbase_spec_iff] at hv hw
  exact Gzip.Proofs.Decode.Parsing.dbase_unique _ _ _ hv hw

/-! ## append, copy -/

theorem append_spec_iff (prev : Aeneas.Std.Slice U8) (x : ℤ) (out : alloc.vec.Vec U8) :
    append_spec prev x out ↔ Gzip.Old.append_spec prev.val x out.val := by
  unfold append_spec Gzip.Old.append_spec append_pre Gzip.Old.append_pre
  simp [djinn_leaves, bind_ok_iff', deref_val]
  intro hlen
  have hb : prev.val.length < out.val.length := by omega
  simp (disch := omega) [dite_ok_of, ite_ok_of, List.getElem?_eq_getElem hb, Slice.from_val]

theorem append_unique' : ∀ (a : Aeneas.Std.Slice U8 × ℤ) (v w : alloc.vec.Vec U8),
    append_spec a.1 a.2 v → append_spec a.1 a.2 w → v = w := by
  intro a v w hv hw
  rw [append_spec_iff] at hv hw
  have h := Gzip.Proofs.Decode.Parsing.append_unique _ _ _ _ hv hw
  exact alloc.vec.Vec.ext _ _ h

theorem copy_spec_iff (prev : Aeneas.Std.Slice U8) (d len : ℤ) (out : alloc.vec.Vec U8) :
    copy_spec prev d len out ↔ Gzip.Old.copy_spec prev.val d len out.val := by
  unfold copy_spec Gzip.Old.copy_spec copy_pre Gzip.Old.copy_pre
  simp [djinn_leaves, bind_ok_iff', deref_val, ite_ok_true]
  intro hd1 hd2 hlen
  by_cases hlp : prev.val.length ≤ out.val.length
  swap
  · simp [hlp]
    intro h
    have := congrArg List.length h
    simp at this
    omega
  simp only [ite_ok_of hlp, Slice.from_val, ok.injEq, exists_eq_left']
  apply and_congr Iff.rfl
  apply forall_congr'; intro k; apply imp_congr_right; intro hk1; apply imp_congr_right; intro hk2
  have hb1 : k.toNat < out.val.length := by omega
  have hb2 : (k - d).toNat < out.val.length := by omega
  have hdk : d ≤ k := by omega
  have hk0 : 0 ≤ k := by omega
  simp [hdk, hk0, hb1, hb2, List.getElem?_eq_getElem hb1, List.getElem?_eq_getElem hb2, ← UScalar.eq_equiv]

end Gzip.Proofs.Bridge
