import Gzip.Proofs.Bridge

open Aeneas Std Result
open Gzip.Spec
open Djinn.Vocab
open Gzip.Proofs.Bridge

set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Gzip.Proofs.Bridge

/-! ## xor -/

theorem xor_unique_old (a b x y : ℤ) (hx : Gzip.Old.xor_spec a b x) (hy : Gzip.Old.xor_spec a b y) : x = y := by
  rw [Gzip.Old.xor_spec] at hx hy
  have hp : 0 ≤ a ∧ 0 ≤ b := hx.1
  have hxx := hx.2 hp
  have hyy := hy.2 hp
  by_cases hz : a = 0 ∧ b = 0
  · exact (hxx.1 hz).trans (hyy.1 hz).symm
  · obtain ⟨v, hv, he⟩ := hxx.2 hz
    obtain ⟨w, hw, hf⟩ := hyy.2 hz
    have := xor_unique_old (a / 2) (b / 2) v w hv hw
    omega
termination_by (a + b).toNat
decreasing_by simp_wf; simp only [Gzip.Old.xor_pre] at *; omega

theorem xor_spec_iff (a b c : ℤ) : xor_spec a b c ↔ Gzip.Old.xor_spec a b c := by
  generalize hm : (a + b).toNat = m
  induction m using Nat.strong_induction_on generalizing a b c with
  | h m ih =>
  rw [xor_spec, Gzip.Old.xor_spec]
  unfold xor_pre Gzip.Old.xor_pre
  simp [djinn_leaves, bind_ok_iff', ite_ok_true, ite_ok_decide, -Bool.exists_bool]
  peel
  have hu : ∀ (x : ℤ × ℤ) (v w : ℤ),
      (Djinn.Vocab.measure (ok (x.1 + x.2)) < Djinn.Vocab.measure (ok (a + b)) ∧ xor_spec x.1 x.2 v) →
      (Djinn.Vocab.measure (ok (x.1 + x.2)) < Djinn.Vocab.measure (ok (a + b)) ∧ xor_spec x.1 x.2 w) → v = w := by
    rintro x v w ⟨hlt, hv⟩ ⟨_, hw⟩
    simp [Djinn.Vocab.measure] at hlt
    rw [ih _ (by omega) _ _ _ rfl] at hv hw
    exact xor_unique_old _ _ _ _ hv hw
  apply exists_sel_iff_of_unique hu; intro sel hsel
  have hlt : (a / 2 + b / 2).toNat < m := by omega
  simp [hsel, Djinn.Vocab.measure, ih _ hlt _ _ _ rfl, show (a / 2 + b / 2).toNat < (a + b).toNat by omega]

theorem xor_unique' : ∀ (x : ℤ × ℤ) (v w : ℤ), xor_spec x.1 x.2 v → xor_spec x.1 x.2 w → v = w := by
  intro x v w hv hw
  rw [xor_spec_iff] at hv hw
  exact xor_unique_old _ _ _ _ hv hw

/-! ## crcbit -/

theorem crcbit_unique_old (c x y : ℤ) (hx : Gzip.Old.crcbit_spec c x) (hy : Gzip.Old.crcbit_spec c y) : x = y := by
  by_cases hp : c % 2 = 1
  · exact xor_unique_old _ _ _ _ (hx.2.1 hp) (hy.2.1 hp)
  · exact (hx.2.2 hp).trans (hy.2.2 hp).symm

theorem crcbit_spec_iff (c d : ℤ) : crcbit_spec c d ↔ Gzip.Old.crcbit_spec c d := by
  unfold crcbit_spec Gzip.Old.crcbit_spec crcbit_pre Gzip.Old.crcbit_pre
  simp [djinn_leaves, bind_ok_iff', -Bool.exists_bool, Gzip.spec.POLY]
  peel
  apply exists_sel_iff_of_unique xor_unique'; intro sel hsel
  simp [hsel, xor_spec_iff]

theorem crcbit_unique' : ∀ (x : ℤ) (v w : ℤ), crcbit_spec x v → crcbit_spec x w → v = w := by
  intro x v w hv hw
  rw [crcbit_spec_iff] at hv hw
  exact crcbit_unique_old _ _ _ hv hw

/-! ## crcbits -/

theorem crcbits_unique_old (c n x y : ℤ) (hx : Gzip.Old.crcbits_spec c n x) (hy : Gzip.Old.crcbits_spec c n y) : x = y := by
  rw [Gzip.Old.crcbits_spec] at hx hy
  have hp : 0 ≤ c ∧ 0 ≤ n := hx.1
  have hxx := hx.2 hp
  have hyy := hy.2 hp
  by_cases hz : n = 0
  · exact (hxx.1 hz).trans (hyy.1 hz).symm
  · obtain ⟨v, hv, he⟩ := hxx.2 hz
    obtain ⟨w, hw, hf⟩ := hyy.2 hz
    have h := crcbits_unique_old c (n - 1) v w hv hw
    subst w
    exact crcbit_unique_old _ _ _ he hf
termination_by n.toNat
decreasing_by simp_wf; simp only [Gzip.Old.crcbits_pre] at *; omega

theorem crcbits_spec_iff (c n d : ℤ) : crcbits_spec c n d ↔ Gzip.Old.crcbits_spec c n d := by
  generalize hm : n.toNat = m
  induction m using Nat.strong_induction_on generalizing c n d with
  | h m ih =>
  rw [crcbits_spec, Gzip.Old.crcbits_spec]
  unfold crcbits_pre Gzip.Old.crcbits_pre
  simp [djinn_leaves, bind_ok_iff', ite_ok_true, -Bool.exists_bool]
  peel
  have hu : ∀ (x : ℤ × ℤ) (v w : ℤ),
      (Djinn.Vocab.measure (ok x.2) < Djinn.Vocab.measure (ok n) ∧ crcbits_spec x.1 x.2 v) →
      (Djinn.Vocab.measure (ok x.2) < Djinn.Vocab.measure (ok n) ∧ crcbits_spec x.1 x.2 w) → v = w := by
    rintro x v w ⟨hlt, hv⟩ ⟨_, hw⟩
    simp [Djinn.Vocab.measure] at hlt
    rw [ih _ (by omega) _ _ _ rfl] at hv hw
    exact crcbits_unique_old _ _ _ _ hv hw
  have hlt : (n - 1).toNat < m := by omega
  apply exists_sel_iff_of_unique crcbit_unique'; intro s1 hs1
  apply exists_sel_iff_of_unique hu; intro s2 hs2
  simp [hs1, hs2, crcbit_spec_iff, Djinn.Vocab.measure, ih _ hlt _ _ _ rfl, show 0 < n by omega]

theorem crcbits_unique' : ∀ (x : ℤ × ℤ) (v w : ℤ), crcbits_spec x.1 x.2 v → crcbits_spec x.1 x.2 w → v = w := by
  intro x v w hv hw
  rw [crcbits_spec_iff] at hv hw
  exact crcbits_unique_old _ _ _ _ hv hw

/-! ## crcreg -/

theorem crcreg_unique_old (data : List U8) (n x y : ℤ)
    (hx : Gzip.Old.crcreg_spec data n x) (hy : Gzip.Old.crcreg_spec data n y) : x = y := by
  rw [Gzip.Old.crcreg_spec] at hx hy
  have hp : 0 ≤ n ∧ n ≤ (data.length : ℤ) := hx.1
  have hxx := hx.2 hp
  have hyy := hy.2 hp
  by_cases hz : n = 0
  · exact (hxx.1 hz).trans (hyy.1 hz).symm
  · obtain ⟨v, hv, q, hq, he⟩ := hxx.2 hz
    obtain ⟨w, hw, r, hr, hf⟩ := hyy.2 hz
    have h := crcreg_unique_old data (n - 1) v w hv hw
    subst w
    have h := xor_unique_old _ _ _ _ hq hr
    subst r
    exact crcbits_unique_old _ _ _ _ he hf
termination_by n.toNat
decreasing_by simp_wf; simp only [Gzip.Old.crcreg_pre] at *; omega

theorem crcreg_spec_iff (data : Aeneas.Std.Slice U8) (n c : ℤ) : crcreg_spec data n c ↔ Gzip.Old.crcreg_spec data.val n c := by
  generalize hm : n.toNat = m
  induction m using Nat.strong_induction_on generalizing data n c with
  | h m ih =>
  rw [crcreg_spec, Gzip.Old.crcreg_spec]
  unfold crcreg_pre Gzip.Old.crcreg_pre
  simp [djinn_leaves, bind_ok_iff', ite_ok_true, -Bool.exists_bool, -Int.pred_toNat]
  peel
  have hu : ∀ (x : Aeneas.Std.Slice U8 × ℤ) (v w : ℤ),
      (Djinn.Vocab.measure (ok x.2) < Djinn.Vocab.measure (ok n) ∧ crcreg_spec x.1 x.2 v) →
      (Djinn.Vocab.measure (ok x.2) < Djinn.Vocab.measure (ok n) ∧ crcreg_spec x.1 x.2 w) → v = w := by
    rintro x v w ⟨hlt, hv⟩ ⟨_, hw⟩
    simp [Djinn.Vocab.measure] at hlt
    rw [ih _ (by omega) _ _ _ rfl] at hv hw
    exact crcreg_unique_old _ _ _ _ hv hw
  have hb : (n - 1).toNat < data.val.length := by omega
  have hlt : (n - 1).toNat < m := by omega
  apply exists_sel_iff_of_unique crcbits_unique'; intro s1 hs1
  apply exists_sel_iff_of_unique xor_unique'; intro s2 hs2
  apply exists_sel_iff_of_unique hu; intro s3 hs3
  simp (disch := omega) [hs1, hs2, hs3, dite_ok_of, List.getElem?_eq_getElem hb, crcbits_spec_iff, xor_spec_iff,
    Djinn.Vocab.measure, ih _ hlt _ _ _ rfl, show 0 < n by omega, -Int.pred_toNat]

theorem crcreg_unique' : ∀ (x : Aeneas.Std.Slice U8 × ℤ) (v w : ℤ), crcreg_spec x.1 x.2 v → crcreg_spec x.1 x.2 w → v = w := by
  intro x v w hv hw
  rw [crcreg_spec_iff] at hv hw
  exact crcreg_unique_old _ _ _ _ hv hw

/-! ## crc32 -/

theorem crc32_unique_old (data : List U8) (x y : U32) (hx : Gzip.Old.crc32_spec data x) (hy : Gzip.Old.crc32_spec data y) : x = y := by
  obtain ⟨_, v, hv, q, hq, he⟩ := hx
  obtain ⟨_, w, hw, r, hr, hf⟩ := hy
  have h := crcreg_unique_old data _ v w hv hw
  subst w
  have h := xor_unique_old _ _ _ _ hq hr
  exact UScalar.eq_of_val_eq (by omega)

theorem crc32_spec_iff (data : Aeneas.Std.Slice U8) (c : U32) : crc32_spec data c ↔ Gzip.Old.crc32_spec data.val c := by
  unfold crc32_spec Gzip.Old.crc32_spec crc32_pre Gzip.Old.crc32_pre
  simp only [true_and]
  apply exists_sel_iff_of_unique xor_unique'; intro s1 hs1
  apply exists_sel_iff_of_unique crcreg_unique'; intro s2 hs2
  simp [djinn_leaves, bind_ok_iff', hs1, hs2, xor_spec_iff, crcreg_spec_iff]

theorem crc32_unique' : ∀ (x : Aeneas.Std.Slice U8) (v w : U32), crc32_spec x v → crc32_spec x w → v = w := by
  intro x v w hv hw
  rw [crc32_spec_iff] at hv hw
  exact crc32_unique_old _ _ _ hv hw

/-! ## flag -/

theorem flag_spec_iff (f k : ℤ) (b : Bool) : flag_spec f k b ↔ Gzip.Old.flag_spec f k b := by
  unfold flag_spec Gzip.Old.flag_spec flag_pre Gzip.Old.flag_pre
  simp [djinn_leaves, bind_ok_iff']
  intro hk
  simp (disch := omega) [ite_fail_of]
  cases b <;> simp

theorem flag_unique' : ∀ (x : ℤ × ℤ) (v w : Bool), flag_spec x.1 x.2 v → flag_spec x.1 x.2 w → v = w := by
  intro x v w hv hw
  rw [flag_spec_iff] at hv hw
  obtain ⟨_, hv⟩ := hv
  obtain ⟨_, hw⟩ := hw
  cases v <;> cases w <;> simp_all <;> omega

theorem flag_cond_iff (f k : ℤ) (hk : 0 ≤ k) (P Q : Prop) :
    (∃ b_0 : Bool, flag_spec f k b_0 ∧ (b_0 = true → P) ∧ (b_0 = false → Q)) ↔
      ((Gzip.Old.flag_spec f k true → P) ∧ (¬ Gzip.Old.flag_spec f k true → Q)) := by
  simp only [flag_spec_iff]
  unfold Gzip.Old.flag_spec Gzip.Old.flag_pre
  by_cases hf : (f / 2 ^ k.toNat) % 2 = 1 <;> simp [hf, hk]

/-! ## zero -/

theorem zero_spec_iff (s : Aeneas.Std.Slice U8) (i z : ℤ) : zero_spec s i z ↔ Gzip.Old.zero_spec s.val i z := by
  unfold zero_spec Gzip.Old.zero_spec zero_pre Gzip.Old.zero_pre
  simp [djinn_leaves, bind_ok_iff', ite_ok_true, ite_ok_true']
  intro h0 h1 h2
  have hb : z.toNat < s.val.length := by omega
  simp (disch := omega) [dite_ok_of, List.getElem?_eq_getElem hb]
  peel
  apply forall_congr'; intro k; apply imp_congr_right; intro hk1; apply imp_congr_right; intro hk2
  have hbk : k.toNat < s.val.length := by omega
  simp (disch := omega) [dite_ok_of, List.getElem?_eq_getElem hbk]

theorem zero_unique' : ∀ (x : Aeneas.Std.Slice U8 × ℤ) (v w : ℤ), zero_spec x.1 x.2 v → zero_spec x.1 x.2 w → v = w := by
  intro x v w hv hw
  rw [zero_spec_iff] at hv hw
  exact Gzip.Proofs.Decode.Parsing.zero_unique _ _ _ _ hv hw

/-! ## header -/

theorem header_spec_iff (s : Aeneas.Std.Slice U8) (n : ℤ) : header_spec s n ↔ Gzip.Old.header_spec s.val n := by
  unfold header_spec Gzip.Old.header_spec header_pre Gzip.Old.header_pre
  simp [djinn_leaves, bind_ok_iff', -Bool.exists_bool]
  intro hlen
  have h0 : 0 < s.val.length := by omega
  have h1 : 1 < s.val.length := by omega
  have h2 : 2 < s.val.length := by omega
  have h3 : 3 < s.val.length := by omega
  simp (disch := omega) [dite_ok_of, List.getElem?_eq_getElem h0, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2, List.getElem?_eq_getElem h3, -Bool.exists_bool, ite_ok_true, ite_ok_true']
  peel
  apply exists_congr; intro a
  apply and_congr_assoc
  · apply exists_sel_iff_of_unique flag_unique'; intro s1 hs1
    simp only [hs1, flag_cond_iff _ 2 (by norm_num)]
    apply and_congr (imp_congr_right fun _ => ?_) Iff.rfl
    apply exists_sel_iff_of_unique u16le_unique'; intro s2 hs2
    simp [hs2, u16le_spec_iff]
  apply exists_congr; intro b
  apply and_congr_assoc
  · apply exists_sel_iff_of_unique flag_unique'; intro s1 hs1
    simp only [hs1, flag_cond_iff _ 3 (by norm_num)]
    apply and_congr (imp_congr_right fun _ => ?_) Iff.rfl
    apply exists_sel_iff_of_unique zero_unique'; intro s2 hs2
    simp [hs2, zero_spec_iff]
  apply exists_congr; intro c
  apply and_congr_assoc
  · apply exists_sel_iff_of_unique flag_unique'; intro s1 hs1
    simp only [hs1, flag_cond_iff _ 4 (by norm_num)]
    apply and_congr (imp_congr_right fun _ => ?_) Iff.rfl
    apply exists_sel_iff_of_unique zero_unique'; intro s2 hs2
    simp [hs2, zero_spec_iff]
  apply and_congr_assoc
  · apply exists_sel_iff_of_unique flag_unique'; intro s1 hs1
    simp only [hs1, flag_cond_iff _ 1 (by norm_num)]
  · exact Iff.rfl

theorem header_unique' : ∀ (x : Aeneas.Std.Slice U8) (v w : ℤ), header_spec x v → header_spec x w → v = w := by
  intro x v w hv hw
  rw [header_spec_iff] at hv hw
  exact Gzip.Proofs.Decode.Parsing.header_unique _ _ _ hv hw

end Gzip.Proofs.Bridge
