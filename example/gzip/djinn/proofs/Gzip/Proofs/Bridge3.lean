/-  Bridge3.lean — bridge lemmas for the structured relations: stored, symbols, lengths, tables,
    block, blocks, member, decompress, compress (see Bridge.lean). -/
import Gzip.Proofs.Bridge2
import Gzip.Proofs.Decode.SymbolsFacts
import Gzip.Proofs.Decode.BlockFacts

open Aeneas Std Result
open Gzip.Spec
open Djinn.Vocab
open Gzip.Proofs.Bridge
open scoped Classical

set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Gzip.Proofs.Bridge

/-- Controlled unfolding of leaves: literals, binds, decided conditions, one-point rules. -/
macro "lsimp" : tactic => `(tactic| simp only [djinn_leaves, IScalar.ofInt_val_eq, bind_ok, bind_ok_iff', decide_eq_true_eq,
  decide_eq_false_iff_not, ite_ok_true, ite_ok_true', ok.injEq, exists_eq_left', exists_eq_left, exists_eq_right,
  exists_eq_right', true_and, and_true, true_implies, guard_and, Bool.not_eq_true, Bool.false_eq_true,
  Bool.true_eq_false, false_implies, imp_self, implies_true, exists_prop])

theorem measure_ok (n : ℤ) : Djinn.Vocab.measure (ok n) = n.toNat := by
  simp [Djinn.Vocab.measure]

theorem and_congr_dep {A A' B B' : Prop} (h1 : A ↔ A') (h2 : A' → (B ↔ B')) : (A ∧ B) ↔ (A' ∧ B') := by
  rw [h1]; exact and_congr_right h2

theorem u16le_nonneg_old (s : List U8) (i v : ℤ) (h : Gzip.Old.u16le_spec s i v) : 0 ≤ i ∧ 0 ≤ v := by
  obtain ⟨_, hi, he⟩ := h
  constructor
  · omega
  · rw [he]; positivity

/-! ## stored -/

theorem stored_spec_iff (s : Aeneas.Std.Slice U8) (i : ℤ) (prev out : Aeneas.Std.Slice U8) (j : ℤ) :
    stored_spec s i prev out j ↔ Gzip.Old.stored_spec s.val i prev.val out.val j := by
  unfold stored_spec Gzip.Old.stored_spec stored_pre Gzip.Old.stored_pre
  simp [djinn_leaves, bind_ok_iff']
  apply exists_congr; intro len
  apply and_congr_dep
  · apply exists_sel_iff_of_unique u16le_unique'; intro s1 hs1
    simp [hs1, u16le_spec_iff]
  intro hl1
  apply and_congr_dep
  · apply exists_sel_iff_of_unique u16le_unique'; intro s1 hs1
    simp [hs1, u16le_spec_iff]
  intro hl2
  apply and_congr_right; intro h3
  apply and_congr_right; intro h4
  have hn := u16le_nonneg_old _ _ _ hl1
  have hb1 : prev.val.length ≤ out.val.length := by omega
  simp (disch := omega) [ite_ok_of, Slice.from_val]

theorem stored_unique' : ∀ (x : Aeneas.Std.Slice U8 × ℤ × Aeneas.Std.Slice U8 × Aeneas.Std.Slice U8) (v w : ℤ),
    stored_spec x.1 x.2.1 x.2.2.1 x.2.2.2 v → stored_spec x.1 x.2.1 x.2.2.1 x.2.2.2 w → v = w := by
  intro x v w hv hw
  rw [stored_spec_iff] at hv hw
  exact (Gzip.Proofs.Decode.Parsing.stored_unique _ _ _ _ _ _ _ hv hw).2

theorem copy_unique' : ∀ (a : Aeneas.Std.Slice U8 × ℤ × ℤ) (v w : alloc.vec.Vec U8),
    copy_spec a.1 a.2.1 a.2.2 v → copy_spec a.1 a.2.1 a.2.2 w → v = w := by
  intro a v w hv hw
  rw [copy_spec_iff] at hv hw
  exact alloc.vec.Vec.ext _ _ (Gzip.Proofs.Decode.Parsing.copy_unique _ _ _ _ _ hv hw)

/-! ## symbols -/

theorem symbols_spec_iff (s : Aeneas.Std.Slice U8) (i : ℤ) (lit dist prev out : Aeneas.Std.Slice U8) (j : ℤ) :
    symbols_spec s i lit dist prev out j ↔ Gzip.Old.symbols_spec s.val i lit.val dist.val prev.val out.val j := by
  generalize hm : (8 * (s.val.length : ℤ) - i).toNat = m
  induction m using Nat.strong_induction_on generalizing s i lit dist prev out j with
  | h m ih =>
  rw [symbols_spec, Gzip.Old.symbols_spec]
  unfold symbols_pre Gzip.Old.symbols_pre
  lsimp
  have hu : ∀ (x : Aeneas.Std.Slice U8 × ℤ × Aeneas.Std.Slice U8 × Aeneas.Std.Slice U8 × Aeneas.Std.Slice U8 × Aeneas.Std.Slice U8) (v w : ℤ),
      (Djinn.Vocab.measure (ok (8 * (x.1.val.length : ℤ) - x.2.1)) < Djinn.Vocab.measure (ok (8 * (s.val.length : ℤ) - i)) ∧
        symbols_spec x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 v) →
      (Djinn.Vocab.measure (ok (8 * (x.1.val.length : ℤ) - x.2.1)) < Djinn.Vocab.measure (ok (8 * (s.val.length : ℤ) - i)) ∧
        symbols_spec x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 w) → v = w := by
    rintro x v w ⟨hlt, hv⟩ ⟨_, hw⟩
    simp only [measure_ok] at hlt
    rw [ih _ (by omega) _ _ _ _ _ _ _ rfl] at hv hw
    exact (Gzip.Proofs.Decode.Parsing.symbols_unique _ _ _ _ _ _ _ _ _ hv hw).2
  apply exists_congr; intro sym; apply exists_congr; intro a
  apply and_congr_dep
  · apply exists_sel_iff_of_unique symbol_unique'; intro s1 hs1
    simp only [hs1, symbol_spec_iff]
  intro hsym
  have hbs : 0 ≤ sym ∧ sym.toNat < lit.val.length := by have := hsym.2.1; omega
  rw [getElem!_pos lit.val sym.toNat hbs.2]
  simp only [dite_ok_of hbs, ok.injEq, exists_eq_left']
  apply and_congr_right; intro ha
  apply and_congr_right; intro hbnd
  apply and_congr Iff.rfl
  apply imp_congr_right; intro hne
  have hlt : (8 * (s.val.length : ℤ) - a).toNat < m := by omega
  apply and_congr
  · apply imp_congr_right; intro hlt256
    apply exists_sel_iff_of_unique hu; intro s1 hs1
    apply exists_sel_iff_of_unique append_unique'; intro s2 hs2
    simp only [hs1, hs2, append_spec_iff, measure_ok]
    constructor
    · rintro ⟨y, h1, -, h2⟩
      refine ⟨y.val, h1, ?_⟩
      have := (ih _ hlt s a lit dist y.deref out j rfl).1 h2
      simpa only [deref_val] using this
    · rintro ⟨l, h1, h2⟩
      have hl : l.length ≤ Usize.max :=
        _root_.le_trans (Gzip.Proofs.Decode.SymbolsFacts.symbols_length _ _ _ _ _ _ _ h2) out.property
      refine ⟨alloc.vec.Vec.from l hl, by simpa using h1, by omega, ?_⟩
      exact (ih _ hlt s a lit dist (alloc.vec.Vec.from l hl).deref out j rfl).2 (by simpa only [deref_val, alloc.vec.Vec.from_val] using h2)
  · apply imp_congr_right; intro hge
    apply exists_congr; intro len; apply exists_congr; intro b; apply exists_congr; intro dc
    apply exists_congr; intro d; apply exists_congr; intro c
    apply and_congr
    · apply exists_sel_iff_of_unique lbase_unique'; intro s1 hs1
      apply exists_sel_iff_of_unique field_unique'; intro s2 hs2
      apply exists_sel_iff_of_unique lextra_unique'; intro s3 hs3
      simp only [hs1, hs2, hs3, lbase_spec_iff, field_spec_iff, lextra_spec_iff]
    apply and_congr
    · apply exists_sel_iff_of_unique lextra_unique'; intro s1 hs1
      simp only [hs1, lextra_spec_iff]
    apply and_congr_dep
    · apply exists_sel_iff_of_unique symbol_unique'; intro s1 hs1
      simp only [hs1, symbol_spec_iff]
    intro hdc
    have hbd : 0 ≤ dc ∧ dc.toNat < dist.val.length := by have := hdc.2.1; omega
    rw [getElem!_pos dist.val dc.toNat hbd.2]
    simp only [dite_ok_of hbd, ok.injEq, exists_eq_left']
    apply and_congr
    · apply exists_sel_iff_of_unique dbase_unique'; intro s1 hs1
      apply exists_sel_iff_of_unique field_unique'; intro s2 hs2
      apply exists_sel_iff_of_unique dextra_unique'; intro s3 hs3
      simp only [hs1, hs2, hs3, dbase_spec_iff, field_spec_iff, dextra_spec_iff]
    apply and_congr
    · apply exists_sel_iff_of_unique dextra_unique'; intro s1 hs1
      simp only [hs1, dextra_spec_iff]
    apply and_congr_right; intro hc
    have hltc : (8 * (s.val.length : ℤ) - c).toNat < m := by omega
    apply exists_sel_iff_of_unique hu; intro s1 hs1
    apply exists_sel_iff_of_unique copy_unique'; intro s2 hs2
    simp only [hs1, hs2, copy_spec_iff, measure_ok]
    constructor
    · rintro ⟨y, h1, -, h2⟩
      refine ⟨y.val, h1, ?_⟩
      have := (ih _ hltc s c lit dist y.deref out j rfl).1 h2
      simpa only [deref_val] using this
    · rintro ⟨l, h1, h2⟩
      have hl : l.length ≤ Usize.max :=
        _root_.le_trans (Gzip.Proofs.Decode.SymbolsFacts.symbols_length _ _ _ _ _ _ _ h2) out.property
      refine ⟨alloc.vec.Vec.from l hl, by simpa using h1, by omega, ?_⟩
      exact (ih _ hltc s c lit dist (alloc.vec.Vec.from l hl).deref out j rfl).2 (by simpa only [deref_val, alloc.vec.Vec.from_val] using h2)

theorem symbols_unique' : ∀ (x : Aeneas.Std.Slice U8 × ℤ × Aeneas.Std.Slice U8 × Aeneas.Std.Slice U8 × Aeneas.Std.Slice U8 × Aeneas.Std.Slice U8) (v w : ℤ),
    symbols_spec x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 v →
    symbols_spec x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 w → v = w := by
  intro x v w hv hw
  rw [symbols_spec_iff] at hv hw
  exact (Gzip.Proofs.Decode.Parsing.symbols_unique _ _ _ _ _ _ _ _ _ hv hw).2

/-- An existential over slices against one over lists, when the list side bounds the length. -/
theorem exists_slice_iff {N : Aeneas.Std.Slice U8 → Prop} {O : List U8 → Prop}
    (h : ∀ sl, N sl ↔ O sl.val) (hb : ∀ l, O l → l.length ≤ Usize.max) : (∃ sl, N sl) ↔ ∃ l, O l := by
  constructor
  · rintro ⟨sl, hs⟩; exact ⟨sl.val, (h sl).1 hs⟩
  · rintro ⟨l, hl⟩
    refine ⟨Slice.from l (hb l hl), (h _).2 ?_⟩
    rw [Slice.from_val]; exact hl

theorem exists_vec_iff {N : alloc.vec.Vec U8 → Prop} {O : List U8 → Prop}
    (h : ∀ v, N v ↔ O v.val) (hb : ∀ l, O l → l.length ≤ Usize.max) : (∃ v, N v) ↔ ∃ l, O l := by
  constructor
  · rintro ⟨v, hv⟩; exact ⟨v.val, (h v).1 hv⟩
  · rintro ⟨l, hl⟩
    refine ⟨alloc.vec.Vec.from l (hb l hl), (h _).2 ?_⟩
    rw [alloc.vec.Vec.from_val]; exact hl

theorem usize_ge_2_30 : (1073741824 : ℕ) ≤ Usize.max := by scalar_tac

theorem maxout_val : (Gzip.spec.MAXOUT.val : ℤ) = 1073741824 := by simp [Gzip.spec.MAXOUT]

theorem header_val : Gzip.spec.HEADER.val = [31#u8, 139#u8, 8#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8] := by
  simp [Gzip.spec.HEADER]

theorem cl_order_val : Gzip.spec.CL_ORDER.val =
    [16#u8, 17#u8, 18#u8, 0#u8, 8#u8, 7#u8, 9#u8, 6#u8, 10#u8, 5#u8, 11#u8, 4#u8, 12#u8, 3#u8, 13#u8, 2#u8, 14#u8, 1#u8, 15#u8] := by
  simp [Gzip.spec.CL_ORDER]

/-! ## lengths -/

theorem lengths_spec_iff (s : Aeneas.Std.Slice U8) (i : ℤ) (cl : Aeneas.Std.Slice U8) (p : ℤ) (all : Aeneas.Std.Slice U8) (j : ℤ) :
    lengths_spec s i cl p all j ↔ Gzip.Old.lengths_spec s.val i cl.val p all.val j := by
  generalize hm : ((all.val.length : ℤ) - p).toNat = m
  induction m using Nat.strong_induction_on generalizing s i cl p all j with
  | h m ih =>
  rw [lengths_spec, Gzip.Old.lengths_spec]
  unfold lengths_pre Gzip.Old.lengths_pre
  lsimp
  have hu : ∀ (x : Aeneas.Std.Slice U8 × ℤ × Aeneas.Std.Slice U8 × ℤ × Aeneas.Std.Slice U8) (v w : ℤ),
      (Djinn.Vocab.measure (ok ((x.2.2.2.2.val.length : ℤ) - x.2.2.2.1)) < Djinn.Vocab.measure (ok ((all.val.length : ℤ) - p)) ∧
        lengths_spec x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 v) →
      (Djinn.Vocab.measure (ok ((x.2.2.2.2.val.length : ℤ) - x.2.2.2.1)) < Djinn.Vocab.measure (ok ((all.val.length : ℤ) - p)) ∧
        lengths_spec x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 w) → v = w := by
    rintro x v w ⟨hlt, hv⟩ ⟨_, hw⟩
    simp only [measure_ok] at hlt
    rw [ih _ (by omega) _ _ _ _ _ _ rfl] at hv hw
    exact (Gzip.Proofs.Decode.Parsing.lengths_unique _ _ _ _ _ _ _ _ rfl (fun _ _ _ => rfl) hv hw).2
  apply and_congr_right; rintro ⟨hp0, hpl⟩
  apply and_congr Iff.rfl
  apply imp_congr_right; intro hne
  apply exists_congr; intro sym; apply exists_congr; intro a; apply exists_congr; intro n
  apply and_congr_dep
  · apply exists_sel_iff_of_unique symbol_unique'; intro s1 hs1
    simp only [hs1, symbol_spec_iff]
  intro hsym
  have hbs : 0 ≤ sym ∧ sym.toNat < cl.val.length := by have := hsym.2.1; omega
  rw [getElem!_pos cl.val sym.toNat hbs.2]
  simp only [dite_ok_of hbs, ok.injEq, exists_eq_left']
  apply and_congr_right; intro ha
  apply and_congr
  · apply imp_congr_right; intro hs16
    apply and_congr_right; intro hn1
    apply and_congr
    · apply forall_congr'; intro k; apply imp_congr_right; intro hk1; apply imp_congr_right; intro hk2
      have hbk : 0 ≤ k ∧ k.toNat < all.val.length := by omega
      rw [getElem!_pos all.val k.toNat hbk.2]
      simp only [dite_ok_of hbk, ok.injEq, exists_eq_left']
    · have hlt : ((all.val.length : ℤ) - (p + n)).toNat < m := by omega
      apply exists_sel_iff_of_unique hu; intro s1 hs1
      simp only [hs1, measure_ok, ih _ hlt _ _ _ _ _ _ rfl,
        show ((all.val.length : ℤ) - (p + n)).toNat < ((all.val.length : ℤ) - p).toNat by omega, true_and]
  · apply imp_congr_right; intro hs16
    apply and_congr
    · apply imp_congr_right; intro h16
      apply and_congr_right; intro hp1
      apply and_congr_dep
      · apply exists_sel_iff_of_unique field_unique'; intro s1 hs1
        simp only [hs1, field_spec_iff]
      intro hf
      apply and_congr_right; rintro ⟨hpn1, hpn2⟩
      apply and_congr
      · apply forall_congr'; intro k; apply imp_congr_right; intro hk1; apply imp_congr_right; intro hk2
        have hbk : 0 ≤ k ∧ k.toNat < all.val.length := by omega
        have hbp : 0 ≤ p - 1 ∧ (p - 1).toNat < all.val.length := by omega
        rw [getElem!_pos all.val k.toNat hbk.2, getElem!_pos all.val (p - 1).toNat hbp.2]
        simp only [dite_ok_of hbk, dite_ok_of hbp, ok.injEq, exists_eq_left']
        rw [UScalar.eq_equiv]; omega
      · have hlt : ((all.val.length : ℤ) - (p + n)).toNat < m := by omega
        apply exists_sel_iff_of_unique hu; intro s1 hs1
        simp only [hs1, measure_ok, ih _ hlt _ _ _ _ _ _ rfl,
          show ((all.val.length : ℤ) - (p + n)).toNat < ((all.val.length : ℤ) - p).toNat by omega, true_and]
    · apply imp_congr_right; intro hn16
      apply and_congr
      · apply imp_congr_right; intro h17
        apply and_congr_dep
        · apply exists_sel_iff_of_unique field_unique'; intro s1 hs1
          simp only [hs1, field_spec_iff]
        intro hf
        apply and_congr_right; rintro ⟨hpn1, hpn2⟩
        apply and_congr
        · apply forall_congr'; intro k; apply imp_congr_right; intro hk1; apply imp_congr_right; intro hk2
          have hbk : 0 ≤ k ∧ k.toNat < all.val.length := by omega
          rw [getElem!_pos all.val k.toNat hbk.2]
          simp only [dite_ok_of hbk, ok.injEq, exists_eq_left']
        · have hlt : ((all.val.length : ℤ) - (p + n)).toNat < m := by omega
          apply exists_sel_iff_of_unique hu; intro s1 hs1
          simp only [hs1, measure_ok, ih _ hlt _ _ _ _ _ _ rfl,
            show ((all.val.length : ℤ) - (p + n)).toNat < ((all.val.length : ℤ) - p).toNat by omega, true_and]
      · apply imp_congr_right; intro hn17
        apply and_congr_right; intro h18
        apply and_congr_dep
        · apply exists_sel_iff_of_unique field_unique'; intro s1 hs1
          simp only [hs1, field_spec_iff]
        intro hf
        apply and_congr_right; rintro ⟨hpn1, hpn2⟩
        apply and_congr
        · apply forall_congr'; intro k; apply imp_congr_right; intro hk1; apply imp_congr_right; intro hk2
          have hbk : 0 ≤ k ∧ k.toNat < all.val.length := by omega
          rw [getElem!_pos all.val k.toNat hbk.2]
          simp only [dite_ok_of hbk, ok.injEq, exists_eq_left']
        · have hlt : ((all.val.length : ℤ) - (p + n)).toNat < m := by omega
          apply exists_sel_iff_of_unique hu; intro s1 hs1
          simp only [hs1, measure_ok, ih _ hlt _ _ _ _ _ _ rfl,
            show ((all.val.length : ℤ) - (p + n)).toNat < ((all.val.length : ℤ) - p).toNat by omega, true_and]

theorem lengths_unique' : ∀ (x : Aeneas.Std.Slice U8 × ℤ × Aeneas.Std.Slice U8 × ℤ × Aeneas.Std.Slice U8) (v w : ℤ),
    lengths_spec x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 v → lengths_spec x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 w → v = w := by
  intro x v w hv hw
  rw [lengths_spec_iff] at hv hw
  exact (Gzip.Proofs.Decode.Parsing.lengths_unique _ _ _ _ _ _ _ _ rfl (fun _ _ _ => rfl) hv hw).2

theorem valid_unique' : ∀ (x : Aeneas.Std.Slice U8 × ℤ) (v w : Bool), valid_spec x.1 x.2 v → valid_spec x.1 x.2 w → v = w := by
  intro x v w hv hw
  rw [valid_spec_iff] at hv hw
  obtain ⟨_, hv⟩ := hv
  obtain ⟨_, hw⟩ := hw
  exact Bool.eq_iff_iff.mpr (hv.trans hw.symm)

/-! ## tables -/

theorem field_lt_old (s : List U8) (i n v : ℤ) (h : Gzip.Old.field_spec s i n v) : v < 2 ^ n.toNat :=
  (Gzip.Proofs.Decode.ReaderImpl.field_range s i n v h).2

theorem tables_spec_iff (s : Aeneas.Std.Slice U8) (i : ℤ) (lit dist : Aeneas.Std.Slice U8) (j : ℤ) :
    tables_spec s i lit dist j ↔ Gzip.Old.tables_spec s.val i lit.val dist.val j := by
  unfold tables_spec Gzip.Old.tables_spec tables_pre Gzip.Old.tables_pre
  lsimp
  apply exists_congr; intro hclen
  apply exists_slice_iff
  swap
  · rintro l ⟨all, h⟩
    have h19 := h.2.2.2.1
    have := usize_ge_2_30
    omega
  intro cl
  apply exists_slice_iff
  swap
  · intro l h
    obtain ⟨⟨v4, hv4, hl4⟩, ⟨v5, hv5, hl5⟩, -, -, -, -, hall, -⟩ := h
    have := field_lt_old _ _ _ _ hv4
    have := field_lt_old _ _ _ _ hv5
    have := usize_ge_2_30
    simp at *
    omega
  intro all
  apply and_congr
  · apply exists_sel_iff_of_unique field_unique'; intro s1 hs1
    simp only [hs1, field_spec_iff]
  apply and_congr
  · apply exists_sel_iff_of_unique field_unique'; intro s1 hs1
    simp only [hs1, field_spec_iff]
  apply and_congr
  · apply exists_sel_iff_of_unique field_unique'; intro s1 hs1
    simp only [hs1, field_spec_iff]
  apply and_congr_right; intro hcl
  apply and_congr
  · apply forall_congr'; intro k; apply imp_congr_right; intro hk0; apply imp_congr_right; intro hk19
    have hkb : 0 ≤ k ∧ k.toNat < Gzip.spec.CL_ORDER.val.length := by rw [cl_order_val]; simp; omega
    have hkb' : k.toNat < ([16#u8, 17#u8, 18#u8, 0#u8, 8#u8, 7#u8, 9#u8, 6#u8, 10#u8, 5#u8, 11#u8, 4#u8, 12#u8, 3#u8, 13#u8, 2#u8, 14#u8, 1#u8, 15#u8] : List U8).length := by simp; omega
    have hco : (([16#u8, 17#u8, 18#u8, 0#u8, 8#u8, 7#u8, 9#u8, 6#u8, 10#u8, 5#u8, 11#u8, 4#u8, 12#u8, 3#u8, 13#u8, 2#u8, 14#u8, 1#u8, 15#u8][k.toNat]!).val) < 19 := by
      interval_cases k <;> decide
    have hceq : ∀ (h : k.toNat < Gzip.spec.CL_ORDER.val.length),
        Gzip.spec.CL_ORDER.val[k.toNat]'h =
          ([16#u8, 17#u8, 18#u8, 0#u8, 8#u8, 7#u8, 9#u8, 6#u8, 10#u8, 5#u8, 11#u8, 4#u8, 12#u8, 3#u8, 13#u8, 2#u8, 14#u8, 1#u8, 15#u8] : List U8)[k.toNat]'hkb' :=
      fun h => List.getElem_of_eq cl_order_val h
    rw [getElem!_pos _ k.toNat hkb'] at hco ⊢
    simp only [dite_ok_of hkb, ok.injEq, exists_eq_left', hceq]
    set L : U8 := ([16#u8, 17#u8, 18#u8, 0#u8, 8#u8, 7#u8, 9#u8, 6#u8, 10#u8, 5#u8, 11#u8, 4#u8, 12#u8, 3#u8, 13#u8, 2#u8, 14#u8, 1#u8, 15#u8] : List U8)[k.toNat]'hkb' with hL
    have hcl' : L.val < cl.val.length := by omega
    have hcb : 0 ≤ ((L.val : ℕ) : ℤ) ∧ L.val < cl.val.length := ⟨by positivity, hcl'⟩
    rw [getElem!_pos cl.val L.val hcl']
    simp only [Int.toNat_natCast, dite_ok_of hcb, ok.injEq, exists_eq_left']
    apply and_congr ?_ Iff.rfl
    apply imp_congr_right; intro _
    apply exists_sel_iff_of_unique field_unique'; intro s1 hs1
    simp only [hs1, field_spec_iff]
  apply and_congr
  · apply exists_sel_iff_of_unique valid_unique'; intro s1 hs1
    simp only [hs1, valid_spec_iff]
  apply and_congr_right; intro hall
  have hla : lit.val.length ≤ all.val.length := by omega
  apply and_congr
  · simp only [ite_ok_of (show (0:ℤ) ≤ 0 ∧ 0 ≤ (lit.val.length : ℤ) ∧ (lit.val.length : ℤ) ≤ all.val.length by omega),
      Slice.from_val, ok.injEq, exists_eq_left', sub_zero, Int.toNat_natCast, Int.toNat_zero, List.drop_zero]
  apply and_congr
  · simp only [ite_ok_of (show (0:ℤ) ≤ (lit.val.length : ℤ) ∧ (lit.val.length : ℤ) ≤ all.val.length ∧ (all.val.length : ℤ) ≤ all.val.length by omega),
      Slice.from_val, ok.injEq, exists_eq_left', Int.toNat_natCast]
  apply and_congr
  · apply exists_sel_iff_of_unique lengths_unique'; intro s1 hs1
    simp only [hs1, lengths_spec_iff]
  apply and_congr
  · apply exists_sel_iff_of_unique valid_unique'; intro s1 hs1
    simp only [hs1, valid_spec_iff]
  · apply exists_sel_iff_of_unique valid_unique'; intro s1 hs1
    simp only [hs1, valid_spec_iff]

theorem tables_unique' : ∀ (x : Aeneas.Std.Slice U8 × ℤ × Aeneas.Std.Slice U8 × Aeneas.Std.Slice U8) (v w : ℤ),
    tables_spec x.1 x.2.1 x.2.2.1 x.2.2.2 v → tables_spec x.1 x.2.1 x.2.2.1 x.2.2.2 w → v = w := by
  intro x v w hv hw
  rw [tables_spec_iff] at hv hw
  exact (Gzip.Proofs.Decode.Parsing.tables_unique _ _ _ _ _ _ _ _ hv hw).2.2

theorem fixedlit_unique' : ∀ (x : Unit) (v w : alloc.vec.Vec U8), fixedlit_spec v → fixedlit_spec w → v = w := by
  intro x v w hv hw
  rw [fixedlit_spec_iff] at hv hw
  exact alloc.vec.Vec.ext _ _ (Gzip.Proofs.Decode.Parsing.fixedlit_unique _ _ hv hw)

theorem fixeddist_unique' : ∀ (x : Unit) (v w : alloc.vec.Vec U8), fixeddist_spec v → fixeddist_spec w → v = w := by
  intro x v w hv hw
  rw [fixeddist_spec_iff] at hv hw
  exact alloc.vec.Vec.ext _ _ (Gzip.Proofs.Decode.Parsing.fixeddist_unique _ _ hv hw)

/-! ## block -/

theorem block_spec_iff (s : Aeneas.Std.Slice U8) (i : ℤ) (prev out : Aeneas.Std.Slice U8) (j : ℤ) :
    block_spec s i prev out j ↔ Gzip.Old.block_spec s.val i prev.val out.val j := by
  unfold block_spec Gzip.Old.block_spec block_pre Gzip.Old.block_pre
  lsimp
  by_cases hex : ∃ v, Gzip.Old.field_spec s.val i 2 v
  · obtain ⟨v, hv⟩ := hex
    have hv' : field_spec s i 2 v := (field_spec_iff _ _ _ _).2 hv
    have hu0 : ∀ x y, field_spec s i 2 x → field_spec s i 2 y → x = y :=
      fun x y hx hy => field_unique' (s, i, 2) x y hx hy
    have e0 : Gzip.Old.field_spec s.val i 2 0 ↔ v = 0 :=
      ⟨fun h => Gzip.Proofs.Decode.Decoding.field_unique _ _ _ _ _ hv h, fun h => h ▸ hv⟩
    have e1 : Gzip.Old.field_spec s.val i 2 1 ↔ v = 1 :=
      ⟨fun h => Gzip.Proofs.Decode.Decoding.field_unique _ _ _ _ _ hv h, fun h => h ▸ hv⟩
    have e2 : Gzip.Old.field_spec s.val i 2 2 ↔ v = 2 :=
      ⟨fun h => Gzip.Proofs.Decode.Decoding.field_unique _ _ _ _ _ hv h, fun h => h ▸ hv⟩
    rw [e0, e1, e2]
    apply exists_sel_iff_of_unique field_unique'; intro s1 hs1
    simp only [hs1, exists_unique_iff hv' hu0, exists_eq_left', decide_eq_true_eq, decide_eq_false_iff_not]
    apply and_congr
    · apply imp_congr_right; intro _
      apply exists_sel_iff_of_unique stored_unique'; intro s2 hs2
      simp only [hs2, stored_spec_iff]
    · apply imp_congr_right; intro _
      apply exists_sel_iff_of_unique field_unique'; intro s2 hs2
      simp only [hs2, exists_unique_iff hv' hu0, exists_eq_left', decide_eq_true_eq, decide_eq_false_iff_not]
      apply and_congr
      · apply imp_congr_right; intro _
        apply exists_sel_iff_of_unique symbols_unique'; intro s3 hs3
        apply exists_sel_iff_of_unique fixedlit_unique'; intro s4 hs4
        apply exists_sel_iff_of_unique fixeddist_unique'; intro s5 hs5
        simp only [hs3, hs4, hs5, fixedlit_spec_iff, fixeddist_spec_iff, symbols_spec_iff, deref_val]
        apply exists_vec_iff
        · intro y
          apply and_congr Iff.rfl
          apply exists_vec_iff
          · intro y1; exact Iff.rfl
          · rintro l ⟨hl, -⟩; have := hl.2.1; have := usize_ge_2_30; omega
        · rintro l ⟨hl, -⟩; have := hl.2.1; have := usize_ge_2_30; omega
      · apply imp_congr_right; intro _
        apply and_congr
        · apply exists_sel_iff_of_unique field_unique'; intro s3 hs3
          simp only [hs3]
          exact ⟨fun h => (hu0 _ _ h hv').symm, fun h => h ▸ hv'⟩
        · apply exists_slice_iff
          swap
          · rintro l ⟨dist, k, hT, -⟩
            obtain ⟨-, hclen, cl, all, ⟨v4, hv4, hl4⟩, -⟩ := hT
            have := field_lt_old _ _ _ _ hv4
            have := usize_ge_2_30
            simp at *
            omega
          intro lit
          apply exists_slice_iff
          swap
          · rintro l ⟨k, hT, -⟩
            obtain ⟨-, hclen, cl, all, -, ⟨v5, hv5, hl5⟩, -⟩ := hT
            have := field_lt_old _ _ _ _ hv5
            have := usize_ge_2_30
            simp at *
            omega
          intro dist
          apply exists_congr; intro k
          apply and_congr
          · apply exists_sel_iff_of_unique tables_unique'; intro s3 hs3
            simp only [hs3, tables_spec_iff]
          · apply exists_sel_iff_of_unique symbols_unique'; intro s3 hs3
            simp only [hs3, symbols_spec_iff]
  · constructor
    · rintro ⟨sel, hsel, b0, ⟨y, hy, -⟩, -⟩
      exact absurd ⟨y, (field_spec_iff _ _ _ _).1 (hsel.1 _ _ hy)⟩ hex
    · rintro ⟨-, h2⟩
      have h3 := h2 (fun h => hex ⟨0, h⟩)
      exact absurd ⟨2, (h3.2 (fun h => hex ⟨1, h⟩)).1⟩ hex

theorem block_unique' : ∀ (x : Aeneas.Std.Slice U8 × ℤ × Aeneas.Std.Slice U8 × Aeneas.Std.Slice U8) (v w : ℤ),
    block_spec x.1 x.2.1 x.2.2.1 x.2.2.2 v → block_spec x.1 x.2.1 x.2.2.1 x.2.2.2 w → v = w := by
  intro x v w hv hw
  rw [block_spec_iff] at hv hw
  exact (Gzip.Proofs.Decode.Parsing.block_unique _ _ _ _ _ _ _ hv hw).2

/-! ## blocks -/

theorem blocks_nonneg (s : Aeneas.Std.Slice U8) (i : ℤ) (prev out : Aeneas.Std.Slice U8) (j : ℤ)
    (h : blocks_spec s i prev out j) : 0 ≤ i := by
  rw [blocks_spec] at h
  obtain ⟨-, h⟩ := h
  obtain ⟨sel, hsel, b0, hb0, -⟩ := h trivial
  simp only [djinn_leaves, bind_ok_iff'] at hb0
  obtain ⟨y, hy, -⟩ := hb0
  exact ((bit_spec_iff _ _ _).1 (hsel.1 _ _ hy)).2.1.1

theorem blocks_spec_iff (s : Aeneas.Std.Slice U8) (i : ℤ) (prev out : Aeneas.Std.Slice U8) (j : ℤ) (hi : 0 ≤ i) :
    blocks_spec s i prev out j ↔ Gzip.Old.blocks_spec s.val i prev.val out.val j := by
  generalize hm : (8 * (s.val.length : ℤ) - i).toNat = m
  induction m using Nat.strong_induction_on generalizing s i prev out j with
  | h m ih =>
  rw [blocks_spec, Gzip.Old.blocks_spec]
  unfold blocks_pre Gzip.Old.blocks_pre
  lsimp
  have hu : ∀ (x : Aeneas.Std.Slice U8 × ℤ × Aeneas.Std.Slice U8 × Aeneas.Std.Slice U8) (v w : ℤ),
      (Djinn.Vocab.measure (ok (8 * (x.1.val.length : ℤ) - x.2.1)) < Djinn.Vocab.measure (ok (8 * (s.val.length : ℤ) - i)) ∧
        blocks_spec x.1 x.2.1 x.2.2.1 x.2.2.2 v) →
      (Djinn.Vocab.measure (ok (8 * (x.1.val.length : ℤ) - x.2.1)) < Djinn.Vocab.measure (ok (8 * (s.val.length : ℤ) - i)) ∧
        blocks_spec x.1 x.2.1 x.2.2.1 x.2.2.2 w) → v = w := by
    rintro x v w ⟨hlt, hv⟩ ⟨_, hw⟩
    simp only [measure_ok] at hlt
    have hx := blocks_nonneg _ _ _ _ _ hv
    rw [ih _ (by omega) _ _ _ _ _ hx rfl] at hv hw
    exact (Gzip.Proofs.Decode.Parsing.blocks_unique _ _ _ _ _ _ _ hv hw).2
  by_cases hil : i < 8 * (s.val.length : ℤ)
  · have hbit : Gzip.Old.bit_spec s.val i ((((s.val[(i / 8).toNat]!).val : ℤ) / 2 ^ (i % 8).toNat) % 2) :=
      ⟨trivial, ⟨hi, hil⟩, rfl⟩
    have hv' := (bit_spec_iff _ _ _).2 hbit
    have hu0 : ∀ x y, bit_spec s i x → bit_spec s i y → x = y := fun x y hx hy => bit_unique' (s, i) x y hx hy
    have e0 : Gzip.Old.bit_spec s.val i 0 ↔ (((s.val[(i / 8).toNat]!).val : ℤ) / 2 ^ (i % 8).toNat) % 2 = 0 :=
      ⟨fun h => Gzip.Proofs.Decode.Decoding.bit_unique _ _ _ _ hbit h, fun h => h ▸ hbit⟩
    rw [e0]
    apply exists_sel_iff_of_unique bit_unique'; intro s1 hs1
    simp only [hs1, exists_unique_iff hv' hu0, exists_eq_left', decide_eq_true_eq, decide_eq_false_iff_not]
    apply and_congr
    · apply imp_congr_right; intro _
      apply exists_slice_iff
      swap
      · rintro l ⟨k, -, -, hbl⟩
        exact _root_.le_trans (Gzip.Proofs.Decode.BlockFacts.blocks_length _ _ _ _ _ hbl) out.property
      intro mid
      apply exists_congr; intro k
      apply and_congr
      · apply exists_sel_iff_of_unique block_unique'; intro s2 hs2
        simp only [hs2, block_spec_iff]
      apply and_congr_right; rintro ⟨hik, hk8⟩
      have hlt : (8 * (s.val.length : ℤ) - k).toNat < m := by omega
      apply exists_sel_iff_of_unique hu; intro s2 hs2
      simp only [hs2, measure_ok, ih _ hlt s k mid out j (by omega) rfl,
        show (8 * (s.val.length : ℤ) - k).toNat < (8 * (s.val.length : ℤ) - i).toNat by omega, true_and]
    · apply imp_congr_right; intro _
      apply exists_sel_iff_of_unique block_unique'; intro s2 hs2
      simp only [hs2, block_spec_iff]
  · constructor
    · rintro ⟨sel, hsel, b0, ⟨y, hy, -⟩, -⟩
      have := ((bit_spec_iff _ _ _).1 (hsel.1 _ _ hy)).2.1
      simp only at this
      omega
    · rintro ⟨-, h2⟩
      have hb := h2 (fun h => by have := h.2.1; omega)
      have h1 := (Gzip.Proofs.Decode.BlockFacts.block_bounds_length _ _ _ _ _ hb).1
      have h2 := (Gzip.Proofs.Decode.BlockFacts.block_bounds_length _ _ _ _ _ hb).2.1
      omega

theorem blocks_unique' : ∀ (x : Aeneas.Std.Slice U8 × ℤ × Aeneas.Std.Slice U8 × Aeneas.Std.Slice U8) (v w : ℤ),
    blocks_spec x.1 x.2.1 x.2.2.1 x.2.2.2 v → blocks_spec x.1 x.2.1 x.2.2.1 x.2.2.2 w → v = w := by
  intro x v w hv hw
  have hx := blocks_nonneg _ _ _ _ _ hv
  rw [blocks_spec_iff _ _ _ _ _ hx] at hv hw
  exact (Gzip.Proofs.Decode.Parsing.blocks_unique _ _ _ _ _ _ _ hv hw).2

/-! ## member -/

theorem u32le_unique_old (s : List U8) (i x y : ℤ) (hx : Gzip.Old.u32le_spec s i x) (hy : Gzip.Old.u32le_spec s i y) : x = y := by
  obtain ⟨-, a, ha, b, hb, rfl⟩ := hx
  obtain ⟨-, a', ha', b', hb', rfl⟩ := hy
  rw [u16le_unique_old _ _ _ _ ha ha', u16le_unique_old _ _ _ _ hb hb']

theorem u32le_unique' : ∀ (x : Aeneas.Std.Slice U8 × ℤ) (v w : ℤ), u32le_spec x.1 x.2 v → u32le_spec x.1 x.2 w → v = w := by
  intro x v w hv hw
  rw [u32le_spec_iff] at hv hw
  exact u32le_unique_old _ _ _ _ hv hw

theorem header_nonneg_old (s : List U8) (n : ℤ) (h : Gzip.Old.header_spec s n) : 10 ≤ n := by
  obtain ⟨-, -, -, -, a, b, c, ha, hb, hc, hn, -⟩ := h
  have h10 : 10 ≤ a := by
    by_cases h2 : Gzip.Old.flag_spec ((s[3]!).val : ℤ) 2 true
    · obtain ⟨v, hv, rfl⟩ := ha.1 h2
      have := u16le_nonneg_old _ _ _ hv
      omega
    · rw [ha.2 h2]
  have hab : a ≤ b := by
    by_cases h3 : Gzip.Old.flag_spec ((s[3]!).val : ℤ) 3 true
    · obtain ⟨v, hv, rfl⟩ := hb.1 h3
      have := hv.2.1.1
      omega
    · rw [hb.2 h3]
  have hbc : b ≤ c := by
    by_cases h4 : Gzip.Old.flag_spec ((s[3]!).val : ℤ) 4 true
    · obtain ⟨v, hv, rfl⟩ := hc.1 h4
      have := hv.2.1.1
      omega
    · rw [hc.2 h4]
  by_cases h1 : Gzip.Old.flag_spec ((s[3]!).val : ℤ) 1 true
  · rw [hn.1 h1]; omega
  · rw [hn.2 h1]; omega

theorem empty_slice_val : (Std.Array.empty U8).to_slice.val = [] := rfl

theorem member_spec_iff (s : Aeneas.Std.Slice U8) (out : alloc.vec.Vec U8) :
    member_spec s out ↔ Gzip.Old.member_spec s.val out.val := by
  unfold member_spec Gzip.Old.member_spec member_pre Gzip.Old.member_pre
  lsimp
  simp only [Aeneas.Std.lift, ok.injEq, exists_eq_left']
  apply exists_congr; intro h; apply exists_congr; intro j; apply exists_congr; intro t
  apply and_congr_dep
  · apply exists_sel_iff_of_unique header_unique'; intro s1 hs1
    simp only [hs1, header_spec_iff]
  intro hh
  have hh0 : 0 ≤ 8 * h := by have := header_nonneg_old _ _ hh; omega
  apply and_congr
  · apply exists_sel_iff_of_unique blocks_unique'; intro s1 hs1
    simp only [hs1, blocks_spec_iff _ _ _ _ _ hh0, deref_val, empty_slice_val]
  apply and_congr
  · simp
    exact eq_comm
  apply and_congr Iff.rfl
  apply and_congr
  · apply exists_sel_iff_of_unique u32le_unique'; intro s1 hs1
    apply exists_sel_iff_of_unique crc32_unique'; intro s2 hs2
    simp only [hs1, hs2, u32le_spec_iff, crc32_spec_iff, deref_val]
    constructor
    · rintro ⟨y, hy, y1, hy1, rfl⟩; exact ⟨y1, hy1, hy⟩
    · rintro ⟨v2, hv2, hu⟩; exact ⟨_, hu, v2, hv2, rfl⟩
  · apply exists_sel_iff_of_unique u32le_unique'; intro s1 hs1
    simp only [hs1, u32le_spec_iff, ite_fail_of (show ¬ ((4294967296:ℤ) = 0) by norm_num), ok.injEq, deref_val,
      exists_eq_right, exists_eq_right']

theorem member_unique' : ∀ (x : Aeneas.Std.Slice U8) (v w : alloc.vec.Vec U8), member_spec x v → member_spec x w → v = w := by
  intro x v w hv hw
  rw [member_spec_iff] at hv hw
  exact alloc.vec.Vec.ext _ _ (Gzip.Proofs.Decode.Parsing.member_unique _ _ _ hv hw)

/-! ## decompress -/

theorem decompress_spec_iff (s : Aeneas.Std.Slice U8) (r : Option (alloc.vec.Vec U8)) :
    decompress_spec s r ↔ Gzip.Old.decompress_spec s.val (r.map (fun v => v.val)) := by
  unfold decompress_spec Gzip.Old.decompress_spec decompress_pre Gzip.Old.decompress_pre
  lsimp
  apply and_congr
  · apply exists_sel_iff_of_unique member_unique'; intro sel hsel
    by_cases hex : ∃ v : alloc.vec.Vec U8, member_spec s v
    · obtain ⟨v, hv⟩ := hex
      have hv' := (member_spec_iff s v).1 hv
      have huq : ∀ x y : alloc.vec.Vec U8, member_spec s x → member_spec s y → x = y :=
        fun x y hx hy => member_unique' s x y hx hy
      have hex' : ∃ o0, Gzip.Old.member_spec s.val o0 := ⟨v.val, hv'⟩
      have huo : ∀ x y, Gzip.Old.member_spec s.val x → Gzip.Old.member_spec s.val y → x = y :=
        Gzip.Proofs.Decode.Parsing.member_unique s.val
      rw [if_pos ⟨v, hv⟩]
      simp only [bind_ok_iff', hsel, exists_unique_iff hv huq, deref_val, maxout_val, ok.injEq, hex', true_and,
        exists_unique_iff hv' huo]
      cases r <;> simp
    · have h2 : ¬ ∃ w, Gzip.Old.member_spec s.val w ∧ (w.length : ℤ) ≤ 1073741824 := by
        rintro ⟨w, hw, hl⟩
        have hwl : w.length ≤ Usize.max := by have := usize_ge_2_30; omega
        exact hex ⟨alloc.vec.Vec.from w hwl, (member_spec_iff _ _).2 (by rw [alloc.vec.Vec.from_val]; exact hw)⟩
      rw [if_neg hex]
      simp only [ok.injEq, h2, and_false]
      cases r <;> simp
  · cases r with
    | none => simp
    | some v =>
      simp only [Option.isSome_some, Option.map_some, Option.get!_some, true_implies]
      apply exists_sel_iff_of_unique member_unique'; intro sel hsel
      simp only [hsel, deref_val, ok.injEq, exists_eq_left', member_spec_iff]
      constructor
      · rintro ⟨y, hy, he⟩; rwa [he] at hy
      · intro h; exact ⟨v, h, rfl⟩

theorem decompress_unique' : ∀ (x : Aeneas.Std.Slice U8) (v w : Option (alloc.vec.Vec U8)),
    decompress_spec x v → decompress_spec x w → v = w := by
  intro x v w hv hw
  rw [decompress_spec_iff] at hv hw
  have h := Gzip.Proofs.Decode.Decoding.decompress_unique_of_member_unique x.val
    (Gzip.Proofs.Decode.Parsing.member_unique x.val) _ _ hv hw
  cases v with
  | none => cases w with
    | none => rfl
    | some b => simp at h
  | some a => cases w with
    | none => simp at h
    | some b =>
      simp only [Option.map_some, Option.some.injEq] at h
      rw [alloc.vec.Vec.ext _ _ h]

/-! ## compress -/

theorem compress_body_iff (data : Aeneas.Std.Slice U8) (level : U8) (X : Aeneas.Std.Slice U8) (out : alloc.vec.Vec U8) :
    (compress_pre data level ∧
      (∃ (sel_decompress : Aeneas.Std.Slice U8 → Result (Option (alloc.vec.Vec U8))), Djinn.Vocab.Selects (fun a_ v_ => decompress_spec a_ v_) sel_decompress ∧ (Gzip.spec.djinn_leaf_compress_1 ⟨fun _ a0 => sel_decompress (a0)⟩ () data level (alloc.vec.Vec.deref out) X) = ok true) ∧
      (Gzip.spec.djinn_leaf_compress_2 data level (alloc.vec.Vec.deref out) X) = ok true ∧
      (Gzip.spec.djinn_leaf_compress_3 data level (alloc.vec.Vec.deref out) X) = ok true ∧
      (Gzip.spec.djinn_leaf_compress_4 data level (alloc.vec.Vec.deref out) X) = ok true ∧
      (Gzip.spec.djinn_leaf_compress_5 data level (alloc.vec.Vec.deref out) X) = ok true ∧
      (Gzip.spec.djinn_leaf_compress_6 data level (alloc.vec.Vec.deref out) X) = ok true) ↔
    (Gzip.Old.compress_pre data.val level ∧
      (∃ v_out0 : Option (List U8), Gzip.Old.decompress_spec X.val v_out0 ∧ v_out0 = (some data.val)) ∧
      out.val = X.val ∧
      (out.val.length : ℤ) ≥ 18 ∧
      ((out.val.drop 0).take 8) = [31#u8, 139#u8, 8#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8] ∧
      ((out.val[8]!).val : ℤ) = (if (level.val : ℤ) = 0 then 0 else (if (level.val : ℤ) < 5 then 4 else 2 : ℤ) : ℤ) ∧
      ((out.val[9]!).val : ℤ) = 255) := by
  unfold compress_pre Gzip.Old.compress_pre
  lsimp
  simp only [maxout_val, header_val, deref_val]
  apply and_congr Iff.rfl
  apply and_congr
  · apply exists_sel_iff_of_unique decompress_unique'; intro sel hsel
    simp only [hsel]
    constructor
    · rintro ⟨y, hy, hs, y1, hy1, he⟩
      cases y with
      | none => simp at hs
      | some w =>
        simp only [ok.injEq] at hy1
        subst hy1
        have := (decompress_spec_iff X (some w)).1 hy
        simp only [Option.map_some, deref_val] at this he
        rwa [he] at this
    · intro hv
      refine ⟨some (alloc.vec.Vec.from data.val data.property), ?_, rfl, _, rfl, ?_⟩
      · rw [decompress_spec_iff]
        simpa only [Option.map_some, alloc.vec.Vec.from_val] using hv
      · simp only [deref_val, alloc.vec.Vec.from_val]
  apply and_congr_right; intro hX
  apply and_congr_right; intro h18
  have h8 : 8 < out.val.length := by omega
  have h9 : 9 < out.val.length := by omega
  rw [getElem!_pos out.val 8 h8, getElem!_pos out.val 9 h9]
  apply and_congr
  · rw [if_pos (show (0:ℤ) ≤ 0 ∧ (0:ℤ) ≤ 8 ∧ (8:ℤ) ≤ (out.val.length : ℤ) by omega)]
    constructor
    · rintro ⟨y, hy, hv⟩
      rw [ok.injEq] at hy
      rw [← hv, ← hy, Slice.from_val]
      simp
    · intro hh
      exact ⟨_, rfl, by rw [Slice.from_val]; simpa using hh⟩
  apply and_congr
  · rw [dif_pos (show (0:ℤ) ≤ 8 ∧ Int.toNat 8 < out.val.length by omega)]
    constructor
    · rintro ⟨y, hy, hy1⟩
      rw [ok.injEq] at hy
      subst hy
      split_ifs at hy1 ⊢ <;> rw [ok.injEq] at hy1 <;> exact hy1.symm
    · intro hh
      refine ⟨_, rfl, ?_⟩
      rw [show (((out.val[Int.toNat 8]'(by omega)).val : ℕ) : ℤ) =
          (if (level.val : ℤ) = 0 then 0 else if (level.val : ℤ) < 5 then 4 else 2) from hh]
      split_ifs <;> rfl
  · rw [dif_pos (show (0:ℤ) ≤ 9 ∧ Int.toNat 9 < out.val.length by omega)]
    constructor
    · rintro ⟨y, hy, he⟩
      rw [ok.injEq] at hy
      subst hy
      exact he
    · intro hh
      exact ⟨_, rfl, hh⟩

theorem compress_spec_iff (data : Aeneas.Std.Slice U8) (level : U8) (out : alloc.vec.Vec U8) :
    compress_spec data level out ↔ Gzip.Old.compress_spec data.val level out.val := by
  constructor
  · rintro ⟨o, h⟩
    refine ⟨fun l lv => if hl : l.length ≤ Usize.max then (o (Slice.from l hl) lv).val else [], ?_⟩
    have hfrom : Slice.from data.val data.property = data := Slice.ext _ _ (Slice.from_val _ _)
    have := (compress_body_iff data level (o data level) out).1 h
    unfold Gzip.Old.compress_body
    simp only [dif_pos data.property, hfrom]
    exact this
  · rintro ⟨o', h⟩
    have hlen : (o' data.val level).length ≤ Usize.max := by
      have := h.2.2.1
      rw [← this]; exact alloc.vec.Vec.len_ineq out
    refine ⟨fun sl lv => if hl : (o' sl.val lv).length ≤ Usize.max then Slice.from (o' sl.val lv) hl else Slice.from [] (by simp), ?_⟩
    unfold compress_body
    simp only [dif_pos hlen]
    unfold Gzip.Old.compress_body at h
    exact (compress_body_iff data level (Slice.from (o' data.val level) hlen) out).2 (by simpa only [Slice.from_val] using h)

end Gzip.Proofs.Bridge
