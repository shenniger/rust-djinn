/-  Bridge.lean — the relations of `Spec.lean` (leaf-based) restated in their
    first-order form over `List` views (the `_old` forms of `Conjecture.lean`),
    and the bridge lemmas `f_spec_iff` proving the two forms equivalent.
    Everything downstream (`Solver.lean`, `Proofs.lean`) works with the `_old`
    forms and crosses the bridge once per obligation. -/
import Aeneas
import Sudoku.Spec
import Sudoku.Code.Funs
open Aeneas Std Result
open Sudoku.Spec
open Djinn.Vocab

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Sudoku.Proofs

/-! ## Views -/

@[simp] theorem vec_deref_val {α : Type} (c : alloc.vec.Vec α) : (alloc.vec.Vec.deref c).val = c.val := by
  simp [alloc.vec.Vec.deref]

@[simp] theorem vec_mk_val {α : Type} (s : Aeneas.Std.Slice α) : (alloc.vec.Vec.mk s).val = s.val := rfl

theorem vec_ext {α : Type} {v w : alloc.vec.Vec α} (h : v.val = w.val) : v = w :=
  alloc.vec.Vec.ext v w h

theorem eq_decide_iff (b : Bool) (P : Prop) [Decidable P] : (b = decide P) ↔ (b = true ↔ P) := by
  cases b <;> simp

theorem decide_eq_iff (b : Bool) (P : Prop) [Decidable P] : (decide P = b) ↔ (b = true ↔ P) := by
  cases b <;> simp

/-- A `List U8` of length 81 is a `Vec`. -/
theorem exists_vec_of_list (l : List U8) (hl : l.length ≤ Usize.max) :
    ∃ v : alloc.vec.Vec U8, v.val = l :=
  ⟨alloc.vec.Vec.mk (Slice.from l hl), by simp⟩

theorem small_le_usize_max (n : ℕ) (hn : n ≤ 1000) : n ≤ Usize.max := by
  scalar_tac

/-! ## sameunit -/

def sameunit_pre_old (i : ℤ) (j : ℤ) : Prop :=
  (((0 ≤ i ∧ i < 81) ∧ 0 ≤ j) ∧ j < 81)

def sameunit_spec_old (i : ℤ) (j : ℤ) (b : Bool) : Prop :=
  sameunit_pre_old i j ∧
  (b = true ↔ (((i / 9) = (j / 9) ∨ (i % 9) = (j % 9)) ∨ ((i / 27) = (j / 27) ∧ ((i % 9) / 3) = ((j % 9) / 3))))

theorem sameunit_pre_iff (i j : ℤ) : sameunit_pre i j ↔ sameunit_pre_old i j := by
  simp [sameunit_pre, sameunit_pre_old, djinn_leaves]
  split_ifs <;> simp_all

theorem sameunit_spec_iff (i j : ℤ) (b : Bool) : sameunit_spec i j b ↔ sameunit_spec_old i j b := by
  simp [sameunit_spec, sameunit_pre, sameunit_spec_old, sameunit_pre_old, djinn_leaves]
  split_ifs <;> simp_all <;> cases b <;> simp_all

/-! ## completion -/

def completion_pre_old (g : List U8) : Prop :=
  (g.length : ℤ) = 81

def completion_spec_old (g : List U8) (c : List U8) : Prop :=
  completion_pre_old g ∧
  (c.length : ℤ) = 81 ∧
  (∀ i : ℤ, 0 ≤ i → i < 81 → ((1 ≤ ((c[i.toNat]!).val : ℤ) ∧ ((c[i.toNat]!).val : ℤ) ≤ 9) ∧ (((g[i.toNat]!).val : ℤ) ≠ 0 → c[i.toNat]! = g[i.toNat]!))) ∧
  (∀ i : ℤ, 0 ≤ i → i < 81 → (∀ j : ℤ, 0 ≤ j → j < 81 → ((i ≠ j ∧ sameunit_spec_old i j true) → c[i.toNat]! ≠ c[j.toNat]!)))

theorem completion_pre_iff (g : Aeneas.Std.Slice U8) : completion_pre g ↔ completion_pre_old g.val := by
  simp [completion_pre, completion_pre_old, djinn_leaves]

theorem leaf_completion_1_iff (g c : Aeneas.Std.Slice U8) :
    Sudoku.spec.djinn_leaf_completion_1 g c = ok true ↔ (c.val.length : ℤ) = 81 := by
  simp [djinn_leaves]

theorem leaf_completion_2_eq (g c : Aeneas.Std.Slice U8) (i : ℤ) (hi : 0 ≤ i) (hc : i.toNat < c.val.length) :
    Sudoku.spec.djinn_leaf_completion_2 g c i =
      ok (decide (1 ≤ ((c.val[i.toNat]!).val : ℤ) ∧ ((c.val[i.toNat]!).val : ℤ) ≤ 9)) := by
  simp [djinn_leaves, hi, hc, getElem!_pos]
  split_ifs <;> simp_all

theorem leaf_completion_3_eq (g c : Aeneas.Std.Slice U8) (i : ℤ) (hi : 0 ≤ i) (hg : i.toNat < g.val.length) :
    Sudoku.spec.djinn_leaf_completion_3 g c i = ok (decide (((g.val[i.toNat]!).val : ℤ) ≠ 0)) := by
  simp [djinn_leaves, hi, hg, getElem!_pos]

theorem leaf_completion_4_eq (g c : Aeneas.Std.Slice U8) (i : ℤ) (hi : 0 ≤ i)
    (hg : i.toNat < g.val.length) (hc : i.toNat < c.val.length) :
    Sudoku.spec.djinn_leaf_completion_4 g c i = ok (decide (c.val[i.toNat]! = g.val[i.toNat]!)) := by
  simp [djinn_leaves, hi, hg, hc, getElem!_pos, UScalar.eq_equiv]

theorem leaf_completion_5_eq (g c : Aeneas.Std.Slice U8) (i j : ℤ) (sel : ℤ × ℤ → Result Bool) :
    Sudoku.spec.djinn_leaf_completion_5 ⟨fun _ a0 a1 => sel (a0, a1)⟩ () g c i j =
      if i = j then ok false else sel (i, j) := by
  simp [djinn_leaves]

theorem leaf_completion_6_eq (g c : Aeneas.Std.Slice U8) (i j : ℤ) (hi : 0 ≤ i) (hj : 0 ≤ j)
    (hci : i.toNat < c.val.length) (hcj : j.toNat < c.val.length) :
    Sudoku.spec.djinn_leaf_completion_6 g c i j = ok (decide (c.val[i.toNat]! ≠ c.val[j.toNat]!)) := by
  simp [djinn_leaves, hi, hj, hci, hcj, getElem!_pos, UScalar.eq_equiv]

theorem completion_cell_iff (g c : Aeneas.Std.Slice U8) (i : ℤ) (hi : 0 ≤ i) (hi81 : i < 81)
    (hg : (g.val.length : ℤ) = 81) (hc : (c.val.length : ℤ) = 81) :
    (Sudoku.spec.djinn_leaf_completion_2 g c i = ok true ∧
      ∃ b_0, Sudoku.spec.djinn_leaf_completion_3 g c i = ok b_0 ∧
        (b_0 = true → Sudoku.spec.djinn_leaf_completion_4 g c i = ok true)) ↔
    ((1 ≤ ((c.val[i.toNat]!).val : ℤ) ∧ ((c.val[i.toNat]!).val : ℤ) ≤ 9) ∧
      (((g.val[i.toNat]!).val : ℤ) ≠ 0 → c.val[i.toNat]! = g.val[i.toNat]!)) := by
  have hci : i.toNat < c.val.length := by omega
  have hgi : i.toNat < g.val.length := by omega
  rw [leaf_completion_2_eq g c i hi hci, leaf_completion_3_eq g c i hi hgi, leaf_completion_4_eq g c i hi hgi hci]
  simp only [ok.injEq, exists_eq_left', decide_eq_true_eq, ne_eq]

theorem completion_pair_iff (g c : Aeneas.Std.Slice U8) (i j : ℤ) (hi : 0 ≤ i) (hi81 : i < 81)
    (hj : 0 ≤ j) (hj81 : j < 81) (hc : (c.val.length : ℤ) = 81) :
    (∃ (sel_sameunit : ℤ × ℤ → Result Bool), Djinn.Vocab.Selects (fun a_ v_ => sameunit_spec a_.1 a_.2 v_) sel_sameunit ∧
      (∃ (b_1 : Bool), (Sudoku.spec.djinn_leaf_completion_5 ⟨fun _ a0 a1 => sel_sameunit (a0, a1)⟩ () g c i j) = ok b_1 ∧
        (b_1 = true → (Sudoku.spec.djinn_leaf_completion_6 g c i j) = ok true)))
    ↔ ((i ≠ j ∧ sameunit_spec_old i j true) → c.val[i.toNat]! ≠ c.val[j.toNat]!) := by
  have hci : i.toNat < c.val.length := by omega
  have hcj : j.toNat < c.val.length := by omega
  rw [leaf_completion_6_eq g c i j hi hj hci hcj]
  simp only [leaf_completion_5_eq]
  by_cases hij : i = j
  · simp [hij, exists_sel_const]
    exact exists_selects _
  · simp only [ite_eq_right hij]
    rw [exists_sel_call_iff]
    simp only [sameunit_spec_iff, sameunit_spec_old, sameunit_pre_old]
    constructor
    · rintro ⟨v, ⟨_, hv⟩, hq⟩ ⟨_, _, hu⟩
      have hU : ((i / 9) = (j / 9) ∨ (i % 9) = (j % 9)) ∨ ((i / 27) = (j / 27) ∧ ((i % 9) / 3) = ((j % 9) / 3)) := by
        simpa using hu
      have hvt : v = true := hv.mpr hU
      subst hvt
      simpa using hq rfl
    · intro h
      refine ⟨decide (((i / 9) = (j / 9) ∨ (i % 9) = (j % 9)) ∨ ((i / 27) = (j / 27) ∧ ((i % 9) / 3) = ((j % 9) / 3))),
        ⟨⟨⟨⟨hi, hi81⟩, hj⟩, hj81⟩, by simp⟩, ?_⟩
      intro hd
      simp only [decide_eq_true_eq] at hd
      simpa using h ⟨hij, ⟨⟨⟨hi, hi81⟩, hj⟩, hj81⟩, by simpa using hd⟩

theorem completion_spec_iff (g : Aeneas.Std.Slice U8) (c : alloc.vec.Vec U8) :
    completion_spec g c ↔ completion_spec_old g.val c.val := by
  unfold completion_spec completion_spec_old
  rw [completion_pre_iff]
  apply and_congr_right; intro hg
  rw [leaf_completion_1_iff]
  simp only [vec_deref_val]
  apply and_congr_right; intro hc
  apply and_congr
  · apply forall_congr'; intro i
    apply imp_congr_right; intro hi
    apply imp_congr_right; intro hi81
    have := completion_cell_iff g (alloc.vec.Vec.deref c) i hi hi81 hg (by simpa using hc)
    simpa using this
  · apply forall_congr'; intro i
    apply imp_congr_right; intro hi
    apply imp_congr_right; intro hi81
    apply forall_congr'; intro j
    apply imp_congr_right; intro hj
    apply imp_congr_right; intro hj81
    have := completion_pair_iff g (alloc.vec.Vec.deref c) i j hi hi81 hj hj81 (by simpa using hc)
    simpa using this

/-- The puzzles with a completion, in both forms. -/
theorem completion_exists_iff (g : Aeneas.Std.Slice U8) :
    (∃ v : alloc.vec.Vec U8, completion_spec g v) ↔
      (completion_pre_old g.val ∧ ∃ o0 : List U8, completion_spec_old g.val o0) := by
  constructor
  · rintro ⟨v, hv⟩
    rw [completion_spec_iff] at hv
    exact ⟨hv.1, v.val, hv⟩
  · rintro ⟨_, o0, ho⟩
    have hl : o0.length ≤ Usize.max := by
      apply small_le_usize_max; have := ho.2.1; omega
    obtain ⟨v, hv⟩ := exists_vec_of_list o0 hl
    refine ⟨v, ?_⟩
    rw [completion_spec_iff, hv]
    exact ho

theorem completion_exists_iff' (l : List U8) :
    (∃ v : alloc.vec.Vec U8, completion_spec_old l v.val) ↔
      (completion_pre_old l ∧ ∃ o0 : List U8, completion_spec_old l o0) := by
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨hv.1, v.val, hv⟩
  · rintro ⟨_, o0, ho⟩
    have hl : o0.length ≤ Usize.max := by
      apply small_le_usize_max; have := ho.2.1; omega
    obtain ⟨v, hv⟩ := exists_vec_of_list o0 hl
    exact ⟨v, by rw [hv]; exact ho⟩

/-! ## prefixthen -/

def prefixthen_pre_old (g : List U8) (c : List U8) (i : ℤ) (d : ℤ) : Prop :=
  ((((g.length : ℤ) = 81 ∧ (c.length : ℤ) = 81) ∧ 0 ≤ i) ∧ i < 81)

def prefixthen_spec_old (g : List U8) (c : List U8) (i : ℤ) (d : ℤ) (h : List U8) : Prop :=
  prefixthen_pre_old g c i d ∧
  (h.length : ℤ) = 81 ∧
  (∀ j : ℤ, 0 ≤ j → j < i → h[j.toNat]! = c[j.toNat]!) ∧
  ((h[i.toNat]!).val : ℤ) = d ∧
  (∀ j : ℤ, (i + 1) ≤ j → j < 81 → h[j.toNat]! = g[j.toNat]!)

theorem prefixthen_pre_iff (g c : Aeneas.Std.Slice U8) (i d : ℤ) :
    prefixthen_pre g c i d ↔ prefixthen_pre_old g.val c.val i d := by
  simp [prefixthen_pre, prefixthen_pre_old, djinn_leaves]
  split_ifs <;> simp_all

theorem leaf_prefixthen_1_iff (g c : Aeneas.Std.Slice U8) (i d : ℤ) (h : Aeneas.Std.Slice U8) :
    Sudoku.spec.djinn_leaf_prefixthen_1 g c i d h = ok true ↔ (h.val.length : ℤ) = 81 := by
  simp [djinn_leaves]

theorem leaf_prefixthen_2_eq (g c : Aeneas.Std.Slice U8) (i d : ℤ) (h : Aeneas.Std.Slice U8) (j : ℤ)
    (hj : 0 ≤ j) (hh : j.toNat < h.val.length) (hc : j.toNat < c.val.length) :
    Sudoku.spec.djinn_leaf_prefixthen_2 g c i d h j = ok (decide (h.val[j.toNat]! = c.val[j.toNat]!)) := by
  simp [djinn_leaves, hj, hh, hc, getElem!_pos, UScalar.eq_equiv]

theorem leaf_prefixthen_3_eq (g c : Aeneas.Std.Slice U8) (i d : ℤ) (h : Aeneas.Std.Slice U8)
    (hi : 0 ≤ i) (hh : i.toNat < h.val.length) :
    Sudoku.spec.djinn_leaf_prefixthen_3 g c i d h = ok (decide (((h.val[i.toNat]!).val : ℤ) = d)) := by
  simp [djinn_leaves, hi, hh, getElem!_pos]

theorem leaf_prefixthen_4_eq (g c : Aeneas.Std.Slice U8) (i d : ℤ) (h : Aeneas.Std.Slice U8) :
    Sudoku.spec.djinn_leaf_prefixthen_4 g c i d h = ok (i + 1) := by
  simp [djinn_leaves]

theorem leaf_prefixthen_5_eq (g c : Aeneas.Std.Slice U8) (i d : ℤ) (h : Aeneas.Std.Slice U8) (j : ℤ)
    (hj : 0 ≤ j) (hh : j.toNat < h.val.length) (hg : j.toNat < g.val.length) :
    Sudoku.spec.djinn_leaf_prefixthen_5 g c i d h j = ok (decide (h.val[j.toNat]! = g.val[j.toNat]!)) := by
  simp [djinn_leaves, hj, hh, hg, getElem!_pos, UScalar.eq_equiv]

theorem prefixthen_spec_iff (g c : Aeneas.Std.Slice U8) (i d : ℤ) (h : alloc.vec.Vec U8) :
    prefixthen_spec g c i d h ↔ prefixthen_spec_old g.val c.val i d h.val := by
  unfold prefixthen_spec prefixthen_spec_old
  rw [prefixthen_pre_iff]
  apply and_congr_right; intro hpre
  obtain ⟨⟨⟨hg, hc⟩, hi⟩, hi81⟩ := hpre
  rw [leaf_prefixthen_1_iff]
  simp only [vec_deref_val]
  apply and_congr_right; intro hh
  apply and_congr
  · apply forall_congr'; intro j
    apply imp_congr_right; intro hj
    apply imp_congr_right; intro hji
    rw [leaf_prefixthen_2_eq g c i d _ j hj (by simp; omega) (by omega)]
    simp
  apply and_congr
  · rw [leaf_prefixthen_3_eq g c i d _ hi (by simp; omega)]
    simp
  · simp only [leaf_prefixthen_4_eq, ok.injEq, exists_eq_left']
    apply forall_congr'; intro j
    apply imp_congr_right; intro hj
    apply imp_congr_right; intro hj81
    rw [leaf_prefixthen_5_eq g c i d _ j (by omega) (by simp; omega) (by omega)]
    simp

theorem prefixthen_unique {g c : List U8} {i d : ℤ} {h1 h2 : List U8}
    (p1 : prefixthen_spec_old g c i d h1) (p2 : prefixthen_spec_old g c i d h2) : h1 = h2 := by
  obtain ⟨⟨⟨⟨hg, hc⟩, hi⟩, hi81⟩, hl1, hb1, ha1, hf1⟩ := p1
  obtain ⟨_, hl2, hb2, ha2, hf2⟩ := p2
  apply List.ext_getElem
  · omega
  · intro k hk1 hk2
    have hk : (k : ℤ) < 81 := by omega
    rw [← getElem!_pos h1 k hk1, ← getElem!_pos h2 k hk2]
    by_cases hki : (k : ℤ) < i
    · have e1 := hb1 k (by omega) hki
      have e2 := hb2 k (by omega) hki
      simp only [Int.toNat_natCast] at e1 e2
      rw [e1, e2]
    · by_cases hke : (k : ℤ) = i
      · have hkn : k = i.toNat := by omega
        subst hkn
        apply UScalar.eq_of_val_eq
        omega
      · have e1 := hf1 k (by omega) hk
        have e2 := hf2 k (by omega) hk
        simp only [Int.toNat_natCast] at e1 e2
        rw [e1, e2]

/-! ## digitof -/

def digitof_spec_old (ch : U8) (d : U8) : Prop :=
  True ∧
  (d.val : ℤ) = (if (49 ≤ (ch.val : ℤ) ∧ (ch.val : ℤ) ≤ 57) then ((ch.val : ℤ) - 48) else 0 : ℤ)

theorem digitof_spec_iff (ch d : U8) : digitof_spec ch d ↔ digitof_spec_old ch d := by
  simp [digitof_spec, digitof_pre, digitof_spec_old, djinn_leaves]
  split_ifs <;> simp_all

/-! ## digitchar -/

def digitchar_spec_old (d : U8) (ch : U8) : Prop :=
  True ∧
  (ch.val : ℤ) = (if (d.val : ℤ) ≤ 9 then (48 + (d.val : ℤ)) else 63 : ℤ)

theorem digitchar_spec_iff (d ch : U8) : digitchar_spec d ch ↔ digitchar_spec_old d ch := by
  simp [digitchar_spec, digitchar_pre, digitchar_spec_old, djinn_leaves]
  split_ifs <;> simp_all

/-! ## parsepuzzle -/

def parsepuzzle_pre_old (s : List U8) : Prop :=
  (s.length : ℤ) = 81

def parsepuzzle_spec_old (s : List U8) (g : List U8) : Prop :=
  parsepuzzle_pre_old s ∧
  (g.length : ℤ) = 81 ∧
  (∀ i : ℤ, 0 ≤ i → i < 81 → digitof_spec_old s[i.toNat]! g[i.toNat]!)

theorem parsepuzzle_pre_iff (s : Aeneas.Std.Slice U8) : parsepuzzle_pre s ↔ parsepuzzle_pre_old s.val := by
  simp [parsepuzzle_pre, parsepuzzle_pre_old, djinn_leaves]

theorem leaf_parsepuzzle_1_iff (s g : Aeneas.Std.Slice U8) :
    Sudoku.spec.djinn_leaf_parsepuzzle_1 s g = ok true ↔ (g.val.length : ℤ) = 81 := by
  simp [djinn_leaves]

theorem leaf_parsepuzzle_2_iff (s g : Aeneas.Std.Slice U8) (i : ℤ) (hi : 0 ≤ i)
    (hs : i.toNat < s.val.length) (hg : i.toNat < g.val.length) (sel : U8 → Result U8) :
    Sudoku.spec.djinn_leaf_parsepuzzle_2 ⟨fun _ a0 => sel a0⟩ () s g i = ok true ↔
      ∃ v, sel s.val[i.toNat]! = ok v ∧ ((g.val[i.toNat]!).val : ℤ) = (v.val : ℤ) := by
  simp [djinn_leaves, hi, hs, hg, getElem!_pos, bind_tc_eq, bind_ok_iff, bind_ok_iff']

theorem parsepuzzle_cell_iff (s g : Aeneas.Std.Slice U8) (i : ℤ) (hi : 0 ≤ i) (hi81 : i < 81)
    (hs : (s.val.length : ℤ) = 81) (hg : (g.val.length : ℤ) = 81) :
    (∃ (sel_digitof : U8 → Result U8), Djinn.Vocab.Selects (fun a_ v_ => digitof_spec a_ v_) sel_digitof ∧
      (Sudoku.spec.djinn_leaf_parsepuzzle_2 ⟨fun _ a0 => sel_digitof (a0)⟩ () s g i) = ok true) ↔
    digitof_spec_old s.val[i.toNat]! g.val[i.toNat]! := by
  simp only [leaf_parsepuzzle_2_iff s g i hi (by omega) (by omega)]
  rw [exists_sel_call_iff]
  simp only [digitof_spec_iff]
  constructor
  · rintro ⟨v, hv, he⟩
    have : g.val[i.toNat]! = v := UScalar.eq_of_val_eq (by omega)
    rw [this]; exact hv
  · intro h; exact ⟨_, h, rfl⟩

theorem parsepuzzle_spec_iff (s : Aeneas.Std.Slice U8) (g : alloc.vec.Vec U8) :
    parsepuzzle_spec s g ↔ parsepuzzle_spec_old s.val g.val := by
  unfold parsepuzzle_spec parsepuzzle_spec_old
  rw [parsepuzzle_pre_iff]
  apply and_congr_right; intro hs
  rw [leaf_parsepuzzle_1_iff]
  simp only [vec_deref_val]
  apply and_congr_right; intro hg
  apply forall_congr'; intro i
  apply imp_congr_right; intro hi
  apply imp_congr_right; intro hi81
  have := parsepuzzle_cell_iff s (alloc.vec.Vec.deref g) i hi hi81 hs (by simpa using hg)
  simpa using this

/-! ## showgrid -/

def showgrid_pre_old (c : List U8) : Prop :=
  (c.length : ℤ) = 81

def showgrid_spec_old (c : List U8) (s : List U8) : Prop :=
  showgrid_pre_old c ∧
  (s.length : ℤ) = ((c.length : ℤ) + 1) ∧
  (∀ i : ℤ, 0 ≤ i → i < (c.length : ℤ) → digitchar_spec_old c[i.toNat]! s[i.toNat]!) ∧
  ((s[c.length]!).val : ℤ) = 10

theorem showgrid_pre_iff (c : Aeneas.Std.Slice U8) : showgrid_pre c ↔ showgrid_pre_old c.val := by
  simp [showgrid_pre, showgrid_pre_old, djinn_leaves]

theorem leaf_showgrid_1_iff (c s : Aeneas.Std.Slice U8) :
    Sudoku.spec.djinn_leaf_showgrid_1 c s = ok true ↔ (s.val.length : ℤ) = ((c.val.length : ℤ) + 1) := by
  simp [djinn_leaves]

theorem leaf_showgrid_2_eq (c s : Aeneas.Std.Slice U8) :
    Sudoku.spec.djinn_leaf_showgrid_2 c s = ok (c.val.length : ℤ) := by
  simp [djinn_leaves]

theorem leaf_showgrid_3_iff (c s : Aeneas.Std.Slice U8) (i : ℤ) (hi : 0 ≤ i)
    (hs : i.toNat < s.val.length) (hc : i.toNat < c.val.length) (sel : U8 → Result U8) :
    Sudoku.spec.djinn_leaf_showgrid_3 ⟨fun _ a0 => sel a0⟩ () c s i = ok true ↔
      ∃ v, sel c.val[i.toNat]! = ok v ∧ ((s.val[i.toNat]!).val : ℤ) = (v.val : ℤ) := by
  simp [djinn_leaves, hi, hs, hc, getElem!_pos, bind_tc_eq, bind_ok_iff, bind_ok_iff']

theorem leaf_showgrid_4_eq (c s : Aeneas.Std.Slice U8) (hs : c.val.length < s.val.length) :
    Sudoku.spec.djinn_leaf_showgrid_4 c s = ok (decide (((s.val[c.val.length]!).val : ℤ) = 10)) := by
  simp [djinn_leaves, hs, getElem!_pos]

theorem showgrid_cell_iff (c s : Aeneas.Std.Slice U8) (i : ℤ) (hi : 0 ≤ i) (hic : i < (c.val.length : ℤ))
    (hs : (s.val.length : ℤ) = ((c.val.length : ℤ) + 1)) :
    (∃ (sel_digitchar : U8 → Result U8), Djinn.Vocab.Selects (fun a_ v_ => digitchar_spec a_ v_) sel_digitchar ∧
      (Sudoku.spec.djinn_leaf_showgrid_3 ⟨fun _ a0 => sel_digitchar (a0)⟩ () c s i) = ok true) ↔
    digitchar_spec_old c.val[i.toNat]! s.val[i.toNat]! := by
  simp only [leaf_showgrid_3_iff c s i hi (by omega) (by omega)]
  rw [exists_sel_call_iff]
  simp only [digitchar_spec_iff]
  constructor
  · rintro ⟨v, hv, he⟩
    have : s.val[i.toNat]! = v := UScalar.eq_of_val_eq (by omega)
    rw [this]; exact hv
  · intro h; exact ⟨_, h, rfl⟩

theorem showgrid_spec_iff (c : Aeneas.Std.Slice U8) (s : alloc.vec.Vec U8) :
    showgrid_spec c s ↔ showgrid_spec_old c.val s.val := by
  unfold showgrid_spec showgrid_spec_old
  rw [showgrid_pre_iff]
  apply and_congr_right; intro hc
  rw [leaf_showgrid_1_iff]
  simp only [vec_deref_val]
  apply and_congr_right; intro hs
  apply and_congr
  · simp only [leaf_showgrid_2_eq, ok.injEq, exists_eq_left']
    apply forall_congr'; intro i
    apply imp_congr_right; intro hi
    apply imp_congr_right; intro hic
    have := showgrid_cell_iff c (alloc.vec.Vec.deref s) i hi (by simpa using hic) (by simpa using hs)
    simpa using this
  · rw [leaf_showgrid_4_eq c _ (by simp; omega)]
    simp

/-! ## nosolutiontext -/

def nosolutiontext_spec_old (s : List U8) : Prop :=
  True ∧
  (s.length : ℤ) = 12 ∧
  ((s[0]!).val : ℤ) = 110 ∧
  ((s[1]!).val : ℤ) = 111 ∧
  ((s[2]!).val : ℤ) = 32 ∧
  ((s[3]!).val : ℤ) = 115 ∧
  ((s[4]!).val : ℤ) = 111 ∧
  ((s[5]!).val : ℤ) = 108 ∧
  ((s[6]!).val : ℤ) = 117 ∧
  ((s[7]!).val : ℤ) = 116 ∧
  ((s[8]!).val : ℤ) = 105 ∧
  ((s[9]!).val : ℤ) = 111 ∧
  ((s[10]!).val : ℤ) = 110 ∧
  ((s[11]!).val : ℤ) = 10

theorem leaf_nosolutiontext_0_iff (s : Aeneas.Std.Slice U8) :
    Sudoku.spec.djinn_leaf_nosolutiontext_0 s = ok true ↔ (s.val.length : ℤ) = 12 := by
  simp [djinn_leaves]

theorem nosolutiontext_spec_iff (s : alloc.vec.Vec U8) :
    nosolutiontext_spec s ↔ nosolutiontext_spec_old s.val := by
  unfold nosolutiontext_spec nosolutiontext_spec_old nosolutiontext_pre
  simp only [true_and]
  rw [leaf_nosolutiontext_0_iff]
  simp only [vec_deref_val]
  apply and_congr_right; intro hl
  have hl' : s.val.length = 12 := by omega
  simp [djinn_leaves, hl', getElem!_pos]

/-! ## showanswer -/

def showanswer_pre_old (a : Option (alloc.vec.Vec U8)) : Prop :=
  match a with
  | some c => (c.val.length : ℤ) = 81
  | none => True

def showanswer_spec_old (a : Option (alloc.vec.Vec U8)) (s : List U8) : Prop :=
  showanswer_pre_old a ∧
  match a with
  | some c => showgrid_spec_old c.val s
  | none => nosolutiontext_spec_old s

theorem showanswer_pre_iff (a : Option (alloc.vec.Vec U8)) : showanswer_pre a ↔ showanswer_pre_old a := by
  cases a <;> simp [showanswer_pre, showanswer_pre_old, djinn_leaves]

theorem showanswer_spec_iff (a : Option (alloc.vec.Vec U8)) (s : alloc.vec.Vec U8) :
    showanswer_spec a s ↔ showanswer_spec_old a s.val := by
  unfold showanswer_spec showanswer_spec_old
  rw [showanswer_pre_iff]
  apply and_congr_right; intro _
  cases a with
  | none =>
    simp only [djinn_leaves, bind_tc_eq, bind_ok_iff, bind_ok_iff', Option.isSome_none, ok.injEq,
      exists_eq_left', Bool.false_eq_true, false_implies, true_and, forall_const, vec_deref_val]
    rw [exists_sel_call_iff]
    simp only [nosolutiontext_spec_iff]
    constructor
    · rintro ⟨v, hv, he⟩
      have : v = s := vec_ext (by simpa using he)
      rw [← this]; exact hv
    · intro h; exact ⟨s, h, by simp⟩
  | some c =>
    simp only [djinn_leaves, bind_tc_eq, bind_ok_iff, bind_ok_iff', Option.isSome_some, ok.injEq,
      exists_eq_left', Bool.true_eq_false, false_implies, and_true, forall_const, vec_deref_val]
    rw [exists_sel_call_iff]
    simp only [showgrid_spec_iff, vec_deref_val]
    constructor
    · rintro ⟨v, hv, he⟩
      have : v = s := vec_ext (by simpa using he)
      rw [← this]; exact hv
    · intro h; exact ⟨s, h, by simp⟩

/-! ## solve -/

/-- A `prefixthen` output exists whenever its precondition holds and the digit fits a byte. -/
theorem prefix_witness {g c : List U8} {i d : ℤ}
    (hg : g.length = 81) (hc : c.length = 81)
    (hi : 0 ≤ i) (hi81 : i < 81) (hd0 : 0 ≤ d) (hd255 : d ≤ 255) :
    ∃ h, prefixthen_spec_old g c i d h := by
  let digit : U8 := UScalar.ofNatCore d.toNat (by norm_num; omega)
  have hdigit : (digit.val : ℤ) = d := by simp [digit]; omega
  let f : Fin 81 → U8 := fun k =>
    if (k.val : ℤ) < i then c[k.val]! else if (k.val : ℤ) = i then digit else g[k.val]!
  refine ⟨List.ofFn f, ?_⟩
  refine ⟨⟨⟨⟨by exact_mod_cast hg, by exact_mod_cast hc⟩, hi⟩, hi81⟩, by simp, ?_, ?_, ?_⟩
  · intro j hj hji
    rw [List.getElem!_ofFn f j.toNat (by omega)]
    simp [f, Int.toNat_of_nonneg hj, hji]
  · rw [List.getElem!_ofFn f i.toNat (by omega)]
    simpa [f, Int.toNat_of_nonneg hi] using hdigit
  · intro j hji hj81
    have hj : 0 ≤ j := by omega
    rw [List.getElem!_ofFn f j.toNat (by omega)]
    simp [f, Int.toNat_of_nonneg hj, show ¬ j < i by omega, show j ≠ i by omega]

def solve_pre_old (g : List U8) : Prop :=
  (g.length : ℤ) = 81

def solve_spec_old (g : List U8) (a : Option (List U8)) : Prop :=
  solve_pre_old g ∧
  (((completion_pre_old g ∧ ∃ (o0 : List U8), completion_spec_old g o0) → (a.isSome = true ∧ completion_spec_old g a.get! ∧ (∀ i : ℤ, 0 ≤ i → i < 81 → (((g[i.toNat]!).val : ℤ) = 0 → (∀ d : ℤ, 1 ≤ d → d < ((a.get![i.toNat]!).val : ℤ) → ¬((∃ v_call0 : List U8, prefixthen_spec_old g a.get! i d v_call0 ∧ (completion_pre_old v_call0 ∧ ∃ (o0 : List U8), completion_spec_old v_call0 o0)))))))) ∧ (¬((completion_pre_old g ∧ ∃ (o0 : List U8), completion_spec_old g o0)) → a = none))

theorem solve_pre_iff (g : Aeneas.Std.Slice U8) : solve_pre g ↔ solve_pre_old g.val := by
  simp [solve_pre, solve_pre_old, djinn_leaves]

theorem leaf_solve_1_eq (g : Aeneas.Std.Slice U8) (a : Option (alloc.vec.Vec U8)) (q : Bool) :
    Sudoku.spec.djinn_leaf_solve_1 g a q = ok q := by
  simp [djinn_leaves]

theorem leaf_solve_2_eq (g : Aeneas.Std.Slice U8) (a : Option (alloc.vec.Vec U8)) (q : Bool) :
    Sudoku.spec.djinn_leaf_solve_2 g a q = ok a.isSome := by
  simp [djinn_leaves]

theorem leaf_solve_8_eq (g : Aeneas.Std.Slice U8) (a : Option (alloc.vec.Vec U8)) (q : Bool) :
    Sudoku.spec.djinn_leaf_solve_8 g a q = ok a.isNone := by
  simp [djinn_leaves]

theorem leaf_solve_4_eq (g : Aeneas.Std.Slice U8) (a : Option (alloc.vec.Vec U8)) (q : Bool) (i : ℤ)
    (hi : 0 ≤ i) (hg : i.toNat < g.val.length) :
    Sudoku.spec.djinn_leaf_solve_4 g a q i = ok (decide (((g.val[i.toNat]!).val : ℤ) = 0)) := by
  simp [djinn_leaves, hi, hg, getElem!_pos]

theorem leaf_solve_5_eq (g : Aeneas.Std.Slice U8) (c : alloc.vec.Vec U8) (q : Bool) (i : ℤ)
    (hi : 0 ≤ i) (hc : i.toNat < c.val.length) :
    Sudoku.spec.djinn_leaf_solve_5 g (some c) q i = ok ((c.val[i.toNat]!).val : ℤ) := by
  have hc' : i < (c.val.length : ℤ) := by omega
  simp [djinn_leaves, hi, hc, hc', getElem!_pos]

theorem leaf_solve_6_iff (g : Aeneas.Std.Slice U8) (c : alloc.vec.Vec U8) (q : Bool) (i d : ℤ)
    (sel : (Aeneas.Std.Slice U8) × (Aeneas.Std.Slice U8) × ℤ × ℤ → Result (alloc.vec.Vec U8)) (v4 : alloc.vec.Vec U8) :
    Sudoku.spec.djinn_leaf_solve_6 ⟨fun _ a0 a1 a2 a3 => sel (a0, a1, a2, a3)⟩ () g (some c) q i d = ok v4 ↔
      ∃ v1, sel (g, alloc.vec.Vec.deref c, i, d) = ok v1 ∧ alloc.vec.Vec.mk (alloc.vec.Vec.deref v1) = v4 := by
  simp [djinn_leaves, bind_tc_eq, bind_ok_iff, bind_ok_iff']

theorem leaf_solve_3_iff (g : Aeneas.Std.Slice U8) (c : alloc.vec.Vec U8) (q : Bool) :
    (∃ (sel_completion : (Aeneas.Std.Slice U8) → Result (alloc.vec.Vec U8)),
      Djinn.Vocab.Selects (fun a_ v_ => completion_spec a_ v_) sel_completion ∧
      (Sudoku.spec.djinn_leaf_solve_3 ⟨fun _ a0 => sel_completion (a0)⟩ () g (some c) q) = ok true) ↔
    completion_spec_old g.val c.val := by
  simp only [djinn_leaves, bind_tc_eq, bind_ok_iff, bind_ok_iff', ok.injEq, exists_eq_left',
    decide_eq_true_eq, vec_deref_val]
  rw [exists_sel_call_iff]
  simp only [completion_spec_iff]
  constructor
  · rintro ⟨v, hv, he⟩
    have : v = c := vec_ext he
    rw [← this]; exact hv
  · intro h; exact ⟨c, h, rfl⟩

open scoped Classical in
theorem solve_cell_iff (g : Aeneas.Std.Slice U8) (c : alloc.vec.Vec U8) (q : Bool) (i : ℤ)
    (hi : 0 ≤ i) (hi81 : i < 81) (hg : (g.val.length : ℤ) = 81) (hc : (c.val.length : ℤ) = 81) :
    (∃ (b_2 : Bool), (Sudoku.spec.djinn_leaf_solve_4 g (some c) q i) = ok b_2 ∧
      (b_2 = true → (∃ (v_3 : ℤ), (Sudoku.spec.djinn_leaf_solve_5 g (some c) q i) = ok v_3 ∧
        (∀ d : ℤ, (1 : ℤ) ≤ d → d < v_3 →
          (∃ (sel_prefixthen : (Aeneas.Std.Slice U8) × (Aeneas.Std.Slice U8) × ℤ × ℤ → Result (alloc.vec.Vec U8)),
            Djinn.Vocab.Selects (fun a_ v_ => prefixthen_spec a_.1 a_.2.1 a_.2.2.1 a_.2.2.2 v_) sel_prefixthen ∧
            (∃ (v_4 : alloc.vec.Vec U8),
              (Sudoku.spec.djinn_leaf_solve_6 ⟨fun _ a0 a1 a2 a3 => sel_prefixthen (a0, a1, a2, a3)⟩ () g (some c) q i d) = ok v_4 ∧
              (Sudoku.spec.djinn_leaf_solve_7 g (some c) q i d
                (decide (∃ v_, completion_spec (alloc.vec.Vec.deref v_4) v_))) = ok true))))))
    ↔ (((g.val[i.toNat]!).val : ℤ) = 0 → (∀ d : ℤ, 1 ≤ d → d < ((c.val[i.toNat]!).val : ℤ) →
        ¬((∃ v_call0 : List U8, prefixthen_spec_old g.val c.val i d v_call0 ∧
          (completion_pre_old v_call0 ∧ ∃ (o0 : List U8), completion_spec_old v_call0 o0))))) := by
  rw [leaf_solve_4_eq g _ q i hi (by omega), leaf_solve_5_eq g c q i hi (by omega)]
  simp only [ok.injEq, exists_eq_left', decide_eq_true_eq]
  apply imp_congr_right; intro _
  apply forall_congr'; intro d
  apply imp_congr_right; intro hd1
  apply imp_congr_right; intro hdlt
  simp only [leaf_solve_6_iff, exists_exists_and_eq_and, Sudoku.spec.djinn_leaf_solve_7, ok.injEq,
    exists_eq_left', Bool.not_eq_true', decide_eq_false_iff_not]
  rw [exists_sel_call_iff]
  simp only [prefixthen_spec_iff, completion_exists_iff, vec_deref_val, vec_mk_val]
  simp only [decide_eq_true_eq, Bool.not_eq_true', decide_not, not_not, Bool.not_eq_true,
    decide_eq_false_iff_not]
  constructor
  · rintro ⟨v1, hp, hno⟩ ⟨h, hph, hcomp⟩
    have he := prefixthen_unique hp hph
    rw [he] at hno
    exact hno hcomp
  · intro hno
    have h255 : ((c.val[i.toNat]!).val : ℤ) ≤ 255 := by
      have := (c.val[i.toNat]!).hmax
      scalar_tac
    obtain ⟨h, hp⟩ := prefix_witness (g := g.val) (c := c.val) (i := i) (d := d)
      (by omega) (by omega) hi hi81 (by omega) (by omega)
    obtain ⟨v1, hv1⟩ := exists_vec_of_list h (small_le_usize_max _ (by have := hp.2.1; omega))
    refine ⟨v1, by rw [hv1]; exact hp, ?_⟩
    intro hcomp
    exact hno ⟨v1.val, by rw [hv1]; exact hp, hcomp⟩

open scoped Classical in
theorem solve_spec_iff (g : Aeneas.Std.Slice U8) (a : Option (alloc.vec.Vec U8)) :
    solve_spec g a ↔ solve_spec_old g.val (a.map alloc.vec.Vec.val) := by
  unfold solve_spec solve_spec_old
  rw [solve_pre_iff]
  apply and_congr_right; intro hg
  rw [completion_exists_iff]
  simp only [leaf_solve_1_eq, leaf_solve_2_eq, leaf_solve_8_eq, ok.injEq, exists_eq_left',
    decide_eq_true_eq, decide_eq_false_iff_not]
  cases a with
  | none =>
    simp
  | some c =>
    simp only [Option.isSome_some, Option.isNone_some, Option.map_some, Option.get!_some,
      Bool.false_eq_true, imp_false, true_and, Option.some_ne_none]
    apply and_congr_left; intro _
    apply imp_congr_right; intro hE
    rw [leaf_solve_3_iff]
    apply and_congr_right; intro hcomp
    apply forall_congr'; intro i
    apply imp_congr_right; intro hi
    apply imp_congr_right; intro hi81
    exact solve_cell_iff g c _ i hi hi81 hg hcomp.2.1

end Sudoku.Proofs
