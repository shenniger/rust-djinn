/- Bridge lemmas: each relation of `Spec.lean` (stated through leaves and
   selection functions) is shown equivalent to a plain proposition. -/
import Aeneas
import Lz77.Spec
import Lz77.Vocab
import Lz77.Code.Funs

open Aeneas Std Result
open Lz77.Spec
open Djinn.Vocab

set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Lz77.Proofs

/-! ## Generic helpers about leaves -/

@[simp] theorem ite_ok_false_iff {c : Prop} [Decidable c] (x : Result Bool) :
    (if c then x else ok false) = ok true ↔ c ∧ x = ok true := by
  split <;> simp_all

@[simp] theorem ite_ok_true_iff {c : Prop} [Decidable c] (x : Result Bool) :
    (if c then ok true else x) = ok true ↔ c ∨ x = ok true := by
  split <;> simp_all

@[simp] theorem ite_ok_fail_eq {α : Type} {c : Prop} [Decidable c] (y x : α) (e : Error) :
    (if c then ok y else fail e) = ok x ↔ c ∧ y = x := by
  split <;> simp_all

theorem ghost_at_eq {T : Type} [Inhabited T] (s : Aeneas.Std.Slice T) (i : ℤ) :
    spec.djinn_ghost_copies.at s i =
      if 0 ≤ i ∧ i.toNat < s.val.length then ok (s.val[i.toNat]!) else fail .panic := by
  by_cases h : 0 ≤ i ∧ i.toNat < s.val.length <;> simp [spec.djinn_ghost_copies.at, h, getElem!_pos]

@[simp] theorem measure_ok (v : ℤ) : Djinn.Vocab.measure (ok v) = v.toNat := rfl

@[simp] theorem u8_val_eq_iff (x y : U8) : x.val = y.val ↔ x = y := (UScalar.eq_equiv x y).symm

@[simp] theorem u32_val_eq_iff (x y : U32) : x.val = y.val ↔ x = y := (UScalar.eq_equiv x y).symm

@[simp] theorem measure_copies_0 (l : ℤ) (s : Aeneas.Std.Slice U8) (j d : ℤ) :
    Djinn.Vocab.measure (Lz77.spec.djinn_leaf_copies_0 l s j d) = l.toNat := rfl

@[simp] theorem measure_mincost_0 (n : ℤ) (s : Aeneas.Std.Slice U8) :
    Djinn.Vocab.measure (Lz77.spec.djinn_leaf_mincost_0 n s) = n.toNat := rfl

@[simp] theorem measure_encoded_0 (ts : Aeneas.Std.Slice Lz77.spec.Token) :
    Djinn.Vocab.measure (Lz77.spec.djinn_leaf_encoded_0 ts) = ts.val.length := by
  simp [Djinn.Vocab.measure, Lz77.spec.djinn_leaf_encoded_0, djinn_leaves]

@[simp] theorem measure_decode_0 (ts : Aeneas.Std.Slice Lz77.spec.Token) :
    Djinn.Vocab.measure (Lz77.spec.djinn_leaf_decode_0 ts) = ts.val.length := by
  simp [Djinn.Vocab.measure, Lz77.spec.djinn_leaf_decode_0, djinn_leaves]

theorem selects_sound {A O : Type} {R : A → O → Prop} {sel : A → Result O}
    (h : Selects R sel) {a : A} {v : O} (hv : sel a = ok v) : R a v := h.1 a v hv

theorem selects_total {A O : Type} {R : A → O → Prop} {sel : A → Result O}
    (h : Selects R sel) {a : A} (hv : ∃ v, R a v) : ∃ v, sel a = ok v := h.2 a hv

open scoped Classical in
noncomputable def selOf {A O : Type} (R : A → O → Prop) : A → Result O :=
  fun a => if h : ∃ w, R a w then ok (Classical.choose h) else fail .panic

theorem selects_selOf {A O : Type} (R : A → O → Prop) : Selects R (selOf R) := by
  constructor
  · intro a v hs
    unfold selOf at hs
    split at hs
    · rename_i h'; simp at hs; subst hs; exact Classical.choose_spec h'
    · simp at hs
  · intro a h'; exact ⟨Classical.choose h', by simp [selOf, h']⟩

theorem selOf_eq_ok {A O : Type} {R : A → O → Prop}
    (hR : ∀ a v w, R a v → R a w → v = w) {a : A} {v : O} (h : R a v) :
    selOf R a = ok v := by
  unfold selOf
  rw [dite_eq_left ⟨v, h⟩]
  congr
  exact hR _ _ _ (Classical.choose_spec _) h

/-- For a functional relation, a selection function is exactly the relation's graph. -/
theorem selects_iff_of_unique {A O : Type} {R : A → O → Prop}
    (hR : ∀ a v w, R a v → R a w → v = w) (sel : A → Result O) :
    Selects R sel ↔ ∀ a v, sel a = ok v ↔ R a v := by
  constructor
  · intro hsel a v
    constructor
    · exact hsel.1 a v
    · intro h
      obtain ⟨w, hw⟩ := hsel.2 a ⟨v, h⟩
      have := hsel.1 a w hw
      rw [hR a v w h this]
      exact hw
  · intro h
    constructor
    · intro a v hv; exact (h a v).1 hv
    · rintro a ⟨v, hv⟩; exact ⟨v, (h a v).2 hv⟩

theorem exists_graph_of_unique {A O : Type} {R : A → O → Prop}
    (hR : ∀ a v w, R a v → R a w → v = w) :
    ∃ sel : A → Result O, ∀ a v, sel a = ok v ↔ R a v :=
  ⟨selOf R, (selects_iff_of_unique hR _).1 (selects_selOf R)⟩

/-- The workhorse: a statement about an arbitrary selection function of a
    functional relation is a statement about the relation's graph. -/
theorem exists_sel_graph_iff {A O : Type} {R : A → O → Prop}
    (hR : ∀ a v w, R a v → R a w → v = w) {Φ : (A → Result O) → Prop} {Ψ : Prop}
    (h : ∀ sel, (∀ a v, sel a = ok v ↔ R a v) → (Φ sel ↔ Ψ)) :
    (∃ sel, Selects R sel ∧ Φ sel) ↔ Ψ := by
  constructor
  · rintro ⟨sel, hsel, hφ⟩
    exact (h sel ((selects_iff_of_unique hR sel).1 hsel)).1 hφ
  · intro hψ
    obtain ⟨sel, hsel⟩ := exists_graph_of_unique hR
    exact ⟨sel, (selects_iff_of_unique hR sel).2 hsel, (h sel hsel).2 hψ⟩

/-- A universally quantified selection function of a functional relation. -/
theorem forall_sel_graph_iff {A O : Type} {R : A → O → Prop}
    (hR : ∀ a v w, R a v → R a w → v = w) {Φ : (A → Result O) → Prop} {Ψ : Prop}
    (h : ∀ sel, (∀ a v, sel a = ok v ↔ R a v) → (Φ sel ↔ Ψ)) :
    (∀ sel, Selects R sel → Φ sel) ↔ Ψ := by
  constructor
  · intro hall
    obtain ⟨sel, hsel⟩ := exists_graph_of_unique hR
    exact (h sel hsel).1 (hall sel ((selects_iff_of_unique hR sel).2 hsel))
  · intro hψ sel hsel
    exact (h sel ((selects_iff_of_unique hR sel).1 hsel)).2 hψ

theorem exists_bool_iff (P X : Prop) :
    (∃ b : Bool, (b = true ↔ P) ∧ (b = true → X)) ↔ (P → X) := by
  classical
  constructor
  · rintro ⟨b, hb, hx⟩ hp; exact hx (hb.2 hp)
  · intro h; exact ⟨decide P, by simp, fun hb => h (by simpa using hb)⟩

theorem bool_eq_true_iff_unique {P : Prop} {v w : Bool} (hv : v = true ↔ P) (hw : w = true ↔ P) :
    v = w := by
  cases v <;> cases w <;> simp_all

/-! ## copies -/

def copiesP (l : ℤ) (s : List U8) (j d : ℤ) : Prop :=
  ∀ k : ℤ, j ≤ k → k < j + l → s[k.toNat]! = s[(k - d).toNat]!

theorem copiesP_zero (s : List U8) (j d : ℤ) : copiesP 0 s j d := by
  intro k h1 h2; omega

theorem copiesP_succ {l : ℤ} (hl : 1 ≤ l) (s : List U8) (j d : ℤ) :
    copiesP l s j d ↔ s[j.toNat]! = s[(j - d).toNat]! ∧ copiesP (l - 1) s (j + 1) d := by
  constructor
  · intro h
    exact ⟨h j le_rfl (by omega), fun k h1 h2 => h k (by omega) (by omega)⟩
  · rintro ⟨h0, h⟩ k h1 h2
    by_cases hk : k = j
    · subst hk; exact h0
    · exact h k (by omega) (by omega)

theorem copies_pre_iff (l : ℤ) (s : Aeneas.Std.Slice U8) (j d : ℤ) :
    copies_pre l s j d ↔ 0 ≤ l ∧ 1 ≤ d ∧ d ≤ j ∧ j + l ≤ s.val.length := by
  simp [copies_pre, djinn_leaves]

theorem copies_spec_iff (l : ℤ) (s : Aeneas.Std.Slice U8) (j d : ℤ) (b : Bool) :
    copies_spec l s j d b ↔
      (0 ≤ l ∧ 1 ≤ d ∧ d ≤ j ∧ j + l ≤ s.val.length) ∧ (b = true ↔ copiesP l s.val j d) := by
  induction l using (measure Int.toNat).wf.induction generalizing s j d b with
  | h l ih =>
  rw [copies_spec]
  rw [show (Lz77.spec.djinn_leaf_copies_1 l s j d = ok true) ↔ copies_pre l s j d from Iff.rfl]
  rw [copies_pre_iff]
  by_cases hpre : 0 ≤ l ∧ 1 ≤ d ∧ d ≤ j ∧ j + l ≤ s.val.length
  · simp only [hpre, true_and, true_implies]
    by_cases hl : l = 0
    · subst hl
      simp [djinn_leaves, exists_sel_const, copiesP_zero, exists_selects]
    · have h0 : 0 ≤ j ∧ j.toNat < s.val.length := by omega
      have h1 : 0 ≤ j - d ∧ (j - d).toNat < s.val.length := by omega
      rw [copiesP_succ (by omega)]
      simp only [Lz77.spec.djinn_leaf_copies_2, ghost_at_eq]
      simp [djinn_leaves, bind_ok_iff', hl, h0, h1, h0.1, h0.2, h1.1, h1.2]
      have ih' := ih (l - 1) (by change (l - 1).toNat < l.toNat; omega) s (j + 1) d
      have hpre' : 0 ≤ l - 1 ∧ 1 ≤ d ∧ d ≤ j + 1 ∧ j + 1 + (l - 1) ≤ s.val.length := by omega
      constructor
      · rintro ⟨sel, hsel, -, hleaf⟩
        split_ifs at hleaf with heq
        · have hr := hsel.1 _ _ hleaf
          simp only [ih', hpre', true_and] at hr
          simp [heq, hr.2.2]
        · simp at hleaf
          simp [heq, ← hleaf]
      · intro h
        have huniq : ∀ (a : ℤ × Aeneas.Std.Slice U8 × ℤ × ℤ) (v w : Bool),
            (a.1 < l ∧ 0 < l ∧ copies_spec a.1 a.2.1 a.2.2.1 a.2.2.2 v) →
            (a.1 < l ∧ 0 < l ∧ copies_spec a.1 a.2.1 a.2.2.1 a.2.2.2 w) → v = w := by
          rintro ⟨a1, a2, a3, a4⟩ v w ⟨hlt, -, hv⟩ ⟨-, -, hw⟩
          simp only at hlt hv hw
          rw [ih a1 (by change a1.toNat < l.toNat; omega)] at hv hw
          cases v <;> cases w <;> simp_all
        refine ⟨selOf _, selects_selOf _, by omega, ?_⟩
        split_ifs with heq
        · apply selOf_eq_ok huniq
          refine ⟨by omega, by omega, ?_⟩
          simp only
          rw [ih']
          simp [heq] at h
          exact ⟨hpre', h⟩
        · simp [heq] at h
          simp [h]
  · simp [hpre]

theorem copies_unique : ∀ (a : ℤ × Aeneas.Std.Slice U8 × ℤ × ℤ) (v w : Bool),
    copies_spec a.1 a.2.1 a.2.2.1 a.2.2.2 v → copies_spec a.1 a.2.1 a.2.2.1 a.2.2.2 w → v = w := by
  intro a v w hv hw
  rw [copies_spec_iff] at hv hw
  exact bool_eq_true_iff_unique hv.2 hw.2

theorem copies_exists (l : ℤ) (s : Aeneas.Std.Slice U8) (j d : ℤ)
    (hpre : 0 ≤ l ∧ 1 ≤ d ∧ d ≤ j ∧ j + l ≤ s.val.length) : ∃ b, copies_spec l s j d b := by
  classical
  exact ⟨decide (copiesP l s.val j d), by rw [copies_spec_iff]; simp [hpre]⟩

/-! ## ismatch -/

def ismatchP (s : List U8) (j d l : ℤ) : Prop :=
  1 ≤ d ∧ d ≤ 32768 ∧ d ≤ j ∧ 3 ≤ l ∧ l ≤ 258 ∧ j + l ≤ s.length ∧ copiesP l s j d

theorem ismatch_pre_iff (s : Aeneas.Std.Slice U8) (j d l : ℤ) :
    ismatch_pre s j d l ↔ 0 ≤ j ∧ j ≤ s.val.length := by
  simp [ismatch_pre, djinn_leaves]

theorem ismatch_spec_iff (s : Aeneas.Std.Slice U8) (j d l : ℤ) (b : Bool) :
    ismatch_spec s j d l b ↔ (0 ≤ j ∧ j ≤ s.val.length) ∧ (b = true ↔ ismatchP s.val j d l) := by
  rw [ismatch_spec, ismatch_pre_iff]
  apply and_congr_right
  intro hpre
  rw [exists_sel_graph_iff copies_unique]
  intro sel hsel
  simp [djinn_leaves, bind_ok_iff', global_simps, spec.djinn_ghost_copies.Z]
  split_ifs with h1 h2 h3 h4 h5 h6
  · rw [hsel]
    simp only
    rw [copies_spec_iff]
    have h0 : 0 ≤ l := by omega
    simp [ismatchP, h0, h1, h2, h3, h4, h5, h6]
  all_goals (cases b <;> simp_all [ismatchP])

theorem ismatch_unique : ∀ (a : (Aeneas.Std.Slice U8) × ℤ × ℤ × ℤ) (v w : Bool),
    ismatch_spec a.1 a.2.1 a.2.2.1 a.2.2.2 v → ismatch_spec a.1 a.2.1 a.2.2.1 a.2.2.2 w → v = w := by
  intro a v w hv hw
  rw [ismatch_spec_iff] at hv hw
  exact bool_eq_true_iff_unique hv.2 hw.2

theorem ismatchP_bounds {s : List U8} {j d l : ℤ} (h : ismatchP s j d l) :
    1 ≤ d ∧ d ≤ 32768 ∧ d ≤ j ∧ 3 ≤ l ∧ l ≤ 258 ∧ j + l ≤ s.length := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-! ## toklen -/

def tokenLength : Lz77.spec.Token → U32
  | .Lit _ => 1#u32
  | .Match _ l => l

theorem toklen_iff (t : Lz77.spec.Token) (n : U32) :
    toklen_spec t n ↔ n = tokenLength t := by
  cases t <;> simp only [toklen_spec, toklen_pre, true_and, tokenLength] <;>
    simp [djinn_leaves]
  constructor
  · intro h; apply UScalar.eq_of_val_eq; simpa using h
  · intro h; subst n; rfl

theorem toklen_unique : ∀ (a : Lz77.spec.Token) (v w : U32),
    toklen_spec a v → toklen_spec a w → v = w := by
  intro a v w hv hw
  rw [toklen_iff] at hv hw
  exact hv.trans hw.symm

/-! ## encoded -/

def byteCount (ts : List Lz77.spec.Token) : ℤ :=
  (ts.map (fun t => (tokenLength t).val : Lz77.spec.Token → ℤ)).sum

@[simp] theorem byteCount_nil : byteCount [] = 0 := rfl

@[simp] theorem byteCount_append (a b : List Lz77.spec.Token) :
    byteCount (a ++ b) = byteCount a + byteCount b := by
  simp [byteCount]

@[simp] theorem byteCount_singleton (t : Lz77.spec.Token) :
    byteCount [t] = (tokenLength t).val := by simp [byteCount]

@[simp] theorem byteCount_cons (t : Lz77.spec.Token) (ts : List Lz77.spec.Token) :
    byteCount (t :: ts) = (tokenLength t).val + byteCount ts := by simp [byteCount]

theorem byteCount_nonneg (ts : List Lz77.spec.Token) : 0 ≤ byteCount ts := by
  induction ts with
  | nil => simp
  | cons t ts ih => simp only [byteCount_cons]; omega

/-- A nonempty list is its prefix without the last element, then the last element. -/
theorem split_last {α : Type} [Inhabited α] (l : List α) (h : l.length ≠ 0) :
    l = l.take (l.length - 1) ++ [l[l.length - 1]!] := by
  have hlt : l.length - 1 < l.length := by omega
  rw [getElem!_pos l _ hlt]
  have h2 : l.drop (l.length - 1) = [l[l.length - 1]] := by
    rw [List.drop_eq_getElem_cons hlt, List.drop_eq_nil_of_le (by omega)]
  rw [← h2, List.take_append_drop]

theorem encoded_pre_iff (ts : Aeneas.Std.Slice Lz77.spec.Token) : encoded_pre ts ↔ True := by
  simp [encoded_pre]

/-- The slice of the first `k` elements. -/
def Slice.prefix {α : Type} (s : Aeneas.Std.Slice α) (k : ℕ) : Aeneas.Std.Slice α :=
  Slice.from (s.val.take k) (by have := s.property; simp only [List.length_take]; omega)

@[simp] theorem Slice.prefix_val {α : Type} (s : Aeneas.Std.Slice α) (k : ℕ) :
    (Slice.prefix s k).val = s.val.take k := by
  simp [Slice.prefix, Slice.from_val]

theorem Slice.from_take_eq_prefix {α : Type} (s : Aeneas.Std.Slice α) (k : ℕ) (h) :
    Slice.from (s.val.take k) h = Slice.prefix s k := rfl

/-- `encoded(ts[..ts.len() - 1]) + toklen(ts[ts.len() - 1]) == m`, read through
    selection functions of a functional relation `R` standing for the recursive call. -/
theorem encoded_3_iff {R : Aeneas.Std.Slice Lz77.spec.Token → ℤ → Prop}
    (hR : ∀ a v w, R a v → R a w → v = w) (ts : Aeneas.Std.Slice Lz77.spec.Token) (m : ℤ) :
    (∃ (sel_encoded : (Aeneas.Std.Slice Lz77.spec.Token) → Result ℤ), Djinn.Vocab.Selects R sel_encoded ∧ (∃ (sel_toklen : Lz77.spec.Token → Result U32), Djinn.Vocab.Selects (fun a_ v_ => toklen_spec a_ v_) sel_toklen ∧ (Lz77.spec.djinn_leaf_encoded_3 ⟨fun _ a0 => sel_encoded (a0)⟩ ⟨fun _ a0 => sel_toklen (a0)⟩ () () ts m) = ok true))
    ↔ 1 ≤ ts.val.length ∧ ∃ y, R (Slice.prefix ts (ts.val.length - 1)) y ∧
        m = y + (tokenLength ts.val[ts.val.length - 1]!).val := by
  rw [exists_sel_graph_iff hR]
  intro sel_e hsel_e
  rw [exists_sel_graph_iff toklen_unique]
  intro sel_t hsel_t
  simp only [Lz77.spec.djinn_leaf_encoded_3, ghost_at_eq]
  simp [djinn_leaves, bind_ok_iff', hsel_e, hsel_t, toklen_iff, Slice.from_take_eq_prefix]
  intro h1
  have h0 : 0 < ts.val.length := h1
  simp [h1, h0]

theorem encoded_iff (ts : Aeneas.Std.Slice Lz77.spec.Token) (m : ℤ) :
    encoded_spec ts m ↔ m = byteCount ts.val := by
  induction hN : ts.val.length using Nat.strong_induction_on generalizing ts m with
  | _ N ih =>
  rw [encoded_spec]
  simp only [encoded_pre, true_and, true_implies]
  by_cases hn : ts.val.length = 0
  · have hnil : ts.val = [] := List.length_eq_zero_iff.mp hn
    simp [djinn_leaves, hn, hnil]
  · have hRu : ∀ (a : Aeneas.Std.Slice Lz77.spec.Token) (v w : ℤ),
        (∃ _ : Djinn.Vocab.measure (Lz77.spec.djinn_leaf_encoded_0 a) < Djinn.Vocab.measure (Lz77.spec.djinn_leaf_encoded_0 ts), encoded_spec a v) →
        (∃ _ : Djinn.Vocab.measure (Lz77.spec.djinn_leaf_encoded_0 a) < Djinn.Vocab.measure (Lz77.spec.djinn_leaf_encoded_0 ts), encoded_spec a w) → v = w := by
      rintro a v w ⟨hm, hv⟩ ⟨-, hw⟩
      simp only [measure_encoded_0] at hm
      rw [ih a.val.length (by omega) a v rfl] at hv
      rw [ih a.val.length (by omega) a w rfl] at hw
      exact hv.trans hw.symm
    rw [encoded_3_iff hRu]
    have hlt : ts.val.length - 1 < ts.val.length := by omega
    have h1 : 1 ≤ ts.val.length := by omega
    have hpre : (Slice.prefix ts (ts.val.length - 1)).val.length = ts.val.length - 1 := by
      simp [List.length_take, hlt.le]
    simp only [measure_encoded_0, hpre, hlt, exists_prop, true_and, h1]
    have hih : ∀ y, encoded_spec (Slice.prefix ts (ts.val.length - 1)) y ↔
        y = byteCount (ts.val.take (ts.val.length - 1)) := by
      intro y
      rw [ih _ (by omega) _ y hpre]
      simp
    simp only [hih]
    simp [djinn_leaves, hn]
    conv_rhs => rw [split_last ts.val hn]
    simp

theorem encoded_unique : ∀ (a : Aeneas.Std.Slice Lz77.spec.Token) (v w : ℤ),
    encoded_spec a v → encoded_spec a w → v = w := by
  intro a v w hv hw
  rw [encoded_iff] at hv hw
  exact hv.trans hw.symm

/-! ## decode -/

@[simp] theorem Vec.deref_val {α : Type} (v : alloc.vec.Vec α) :
    (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref, Slice.from_val]

/-- What one token adds to the decoded prefix `p`, giving `s`. -/
def Step (t : Lz77.spec.Token) (p s : List U8) : Prop :=
  match t with
  | .Lit ch => s.length = p.length + 1 ∧ s.take p.length = p ∧ s[p.length]! = ch
  | .Match dist len => 1 ≤ dist.val ∧ dist.val ≤ p.length ∧ 1 ≤ len.val ∧
      s.length = p.length + len.val ∧ s.take p.length = p ∧
      ∀ k : ℤ, p.length ≤ k → k < s.length → s[k.toNat]! = s[(k - dist.val).toNat]!

/-- `decode` on the reversed token list (last token first). -/
def decodeR : List Lz77.spec.Token → List U8 → Prop
  | [], s => s = []
  | t :: rest, s => ∃ p : List U8, p.length ≤ Usize.max ∧ decodeR rest p ∧ Step t p s

theorem decode_3_iff {R : Aeneas.Std.Slice Lz77.spec.Token → alloc.vec.Vec U8 → Prop}
    (ts : Aeneas.Std.Slice Lz77.spec.Token) (s p : Aeneas.Std.Slice U8) :
    (∃ (sel_decode : (Aeneas.Std.Slice Lz77.spec.Token) → Result (alloc.vec.Vec U8)), Djinn.Vocab.Selects R sel_decode ∧ (Lz77.spec.djinn_leaf_decode_3 ⟨fun _ a0 => sel_decode (a0)⟩ () ts s p) = ok true)
    ↔ 1 ≤ ts.val.length ∧ ∃ y : alloc.vec.Vec U8, R (Slice.prefix ts (ts.val.length - 1)) y ∧ y.val = p.val := by
  constructor
  · rintro ⟨sel, hsel, h⟩
    simp [djinn_leaves, bind_ok_iff', Slice.from_take_eq_prefix] at h
    obtain ⟨h1, y, hy, hyp⟩ := h
    exact ⟨h1, y, hsel.1 _ _ hy, hyp⟩
  · rintro ⟨h1, y, hy, hyp⟩
    obtain ⟨sel, hsel, hs⟩ := (exists_sel_iff R _ y).2 hy
    refine ⟨sel, hsel, ?_⟩
    simp [djinn_leaves, bind_ok_iff', Slice.from_take_eq_prefix, hs, h1, hyp]

theorem reverse_eq_last_cons {α : Type} [Inhabited α] (l : List α) (h : l.length ≠ 0) :
    l.reverse = l[l.length - 1]! :: (l.take (l.length - 1)).reverse := by
  conv_lhs => rw [split_last l h]
  simp

theorem decode_spec_iff (ts : Aeneas.Std.Slice Lz77.spec.Token) (v : alloc.vec.Vec U8) :
    decode_spec ts v ↔ decodeR ts.val.reverse v.val := by
  induction hN : ts.val.length using Nat.strong_induction_on generalizing ts v with
  | _ N ih =>
  rw [decode_spec]
  simp only [decode_pre, true_and, true_implies]
  by_cases hn : ts.val.length = 0
  · have hnil : ts.val = [] := List.length_eq_zero_iff.mp hn
    simp [djinn_leaves, hn, hnil, decodeR]
  · simp only [decode_3_iff]
    have hlt : ts.val.length - 1 < ts.val.length := by omega
    have h1 : 1 ≤ ts.val.length := by omega
    have hpre : (Slice.prefix ts (ts.val.length - 1)).val.length = ts.val.length - 1 := by
      simp [List.length_take, hlt.le]
    have hih : ∀ y : alloc.vec.Vec U8,
        (∃ _ : Djinn.Vocab.measure (Lz77.spec.djinn_leaf_decode_0 (Slice.prefix ts (ts.val.length - 1))) <
            Djinn.Vocab.measure (Lz77.spec.djinn_leaf_decode_0 ts),
          decode_spec (Slice.prefix ts (ts.val.length - 1)) y) ↔
        decodeR (ts.val.take (ts.val.length - 1)).reverse y.val := by
      intro y
      simp only [measure_decode_0, hpre, hlt, exists_prop, true_and]
      rw [ih _ (by omega) _ y hpre]
      simp
    simp only [hih]
    rw [reverse_eq_last_cons ts.val hn]
    simp only [decodeR]
    simp only [Lz77.spec.djinn_leaf_decode_4, Lz77.spec.djinn_leaf_decode_7,
      Lz77.spec.djinn_leaf_decode_14, ghost_at_eq]
    simp [djinn_leaves, bind_ok_iff', hn, h1, spec.djinn_ghost_copies.Z]
    generalize (ts.val[ts.val.length - 1]?.getD default) = t
    constructor
    · rintro ⟨p, ⟨y, hy, hyp⟩, hmatch⟩
      refine ⟨p.val, p.property, by rw [← hyp]; exact hy, ?_⟩
      obtain ⟨-, hmatch⟩ := hmatch
      cases t with
      | Lit ch =>
        simp only [Step]
        simp only at hmatch
        obtain ⟨hl, -, htake, -, hch⟩ := hmatch
        simp only [List.getElem!_eq_getElem?_getD]
        exact ⟨by omega, htake, hch⟩
      | Match dist len =>
        simp only [Step]
        simp only at hmatch
        obtain ⟨hd1, hd2, hl1, hlen, -, htake, hk⟩ := hmatch
        refine ⟨by omega, by omega, by omega, by omega, htake, ?_⟩
        intro k hk1 hk2
        obtain ⟨-, -, hdk, -, e⟩ := hk k hk1 hk2
        have hidx : (k - (dist.val : ℤ)).toNat = k.toNat - dist.val := by omega
        simp only [List.getElem!_eq_getElem?_getD, hidx]
        exact e
    · rintro ⟨p, hp, hdec, hstep⟩
      refine ⟨Slice.from p hp, ⟨alloc.vec.Vec.from p hp, by simpa [alloc.vec.Vec.from_val] using hdec,
        by simp [Slice.from_val, alloc.vec.Vec.from_val]⟩, ?_⟩
      cases t with
      | Lit ch =>
        simp only [Step] at hstep
        simp only [Slice.from_val]
        obtain ⟨hl, htake, hch⟩ := hstep
        simp only [List.getElem!_eq_getElem?_getD] at hch
        exact ⟨by omega, by omega, by omega, htake, by omega, hch⟩
      | Match dist len =>
        simp only [Step] at hstep
        simp only [Slice.from_val]
        obtain ⟨hd1, hd2, hl1, hlen, htake, hk⟩ := hstep
        refine ⟨by omega, hd1, hd2, hl1, by omega, by omega, htake, ?_⟩
        intro k hk1 hk2
        have e := hk k hk1 hk2
        have hidx : (k - (dist.val : ℤ)).toNat = k.toNat - dist.val := by omega
        simp only [List.getElem!_eq_getElem?_getD, hidx] at e
        exact ⟨by omega, by omega, by omega, by omega, e⟩

/-! ## mincost -/

theorem mincost_pre_iff (n : ℤ) (s : Aeneas.Std.Slice U8) :
    mincost_pre n s ↔ 0 ≤ n ∧ n ≤ s.val.length := by
  simp [mincost_pre, djinn_leaves]

theorem mincost_4_iff {R : ℤ × Aeneas.Std.Slice U8 → ℤ → Prop}
    (hR : ∀ a v w, R a v → R a w → v = w) (n : ℤ) (s : Aeneas.Std.Slice U8) (k : ℤ) :
    (∃ (sel_mincost : ℤ × (Aeneas.Std.Slice U8) → Result ℤ), Djinn.Vocab.Selects R sel_mincost ∧ (Lz77.spec.djinn_leaf_mincost_4 ⟨fun _ a0 a1 => sel_mincost (a0, a1)⟩ () n s k) = ok true)
    ↔ ∃ a, R (n - 1, s) a ∧ k ≤ 1 + a := by
  rw [exists_sel_graph_iff hR]
  intro sel hsel
  simp [djinn_leaves, bind_ok_iff', hsel, spec.djinn_ghost_copies.Z]

theorem mincost_10_iff {R : ℤ × Aeneas.Std.Slice U8 → ℤ → Prop}
    (hR : ∀ a v w, R a v → R a w → v = w) (n : ℤ) (s : Aeneas.Std.Slice U8) (k : ℤ) :
    (∃ (sel_mincost : ℤ × (Aeneas.Std.Slice U8) → Result ℤ), Djinn.Vocab.Selects R sel_mincost ∧ (Lz77.spec.djinn_leaf_mincost_10 ⟨fun _ a0 a1 => sel_mincost (a0, a1)⟩ () n s k) = ok true)
    ↔ ∃ a, R (n - 1, s) a ∧ k = 1 + a := by
  rw [exists_sel_graph_iff hR]
  intro sel hsel
  simp [djinn_leaves, bind_ok_iff', hsel, spec.djinn_ghost_copies.Z]

theorem mincost_9_iff {R : ℤ × Aeneas.Std.Slice U8 → ℤ → Prop}
    (hR : ∀ a v w, R a v → R a w → v = w) (n : ℤ) (s : Aeneas.Std.Slice U8) (k l d : ℤ) :
    (∃ (sel_mincost : ℤ × (Aeneas.Std.Slice U8) → Result ℤ), Djinn.Vocab.Selects R sel_mincost ∧ (Lz77.spec.djinn_leaf_mincost_9 ⟨fun _ a0 a1 => sel_mincost (a0, a1)⟩ () n s k l d) = ok true)
    ↔ ∃ b, R (n - l, s) b ∧ k ≤ 1 + b := by
  rw [exists_sel_graph_iff hR]
  intro sel hsel
  simp [djinn_leaves, bind_ok_iff', hsel, spec.djinn_ghost_copies.Z]

theorem mincost_12_iff {R : ℤ × Aeneas.Std.Slice U8 → ℤ → Prop}
    (hR : ∀ a v w, R a v → R a w → v = w) (n : ℤ) (s : Aeneas.Std.Slice U8) (k l d : ℤ) :
    (∃ (sel_mincost : ℤ × (Aeneas.Std.Slice U8) → Result ℤ), Djinn.Vocab.Selects R sel_mincost ∧ (Lz77.spec.djinn_leaf_mincost_12 ⟨fun _ a0 a1 => sel_mincost (a0, a1)⟩ () n s k l d) = ok true)
    ↔ ∃ b, R (n - l, s) b ∧ k = 1 + b := by
  rw [exists_sel_graph_iff hR]
  intro sel hsel
  simp [djinn_leaves, bind_ok_iff', hsel, spec.djinn_ghost_copies.Z]

/-- `ismatch(s, s.len() - n, d, l)` as a condition. -/
theorem mincost_8_iff (n : ℤ) (s : Aeneas.Std.Slice U8) (k l d : ℤ) (X : Prop)
    (hn : 0 ≤ n ∧ n ≤ s.val.length) :
    (∃ (sel_ismatch : (Aeneas.Std.Slice U8) × ℤ × ℤ × ℤ → Result Bool), Djinn.Vocab.Selects (fun a_ v_ => ismatch_spec a_.1 a_.2.1 a_.2.2.1 a_.2.2.2 v_) sel_ismatch ∧ (∃ (b_4 : Bool), (Lz77.spec.djinn_leaf_mincost_8 ⟨fun _ a0 a1 a2 a3 => sel_ismatch (a0, a1, a2, a3)⟩ () n s k l d) = ok b_4 ∧ (b_4 = true → X)))
    ↔ (ismatchP s.val (s.val.length - n) d l → X) := by
  rw [exists_sel_graph_iff ismatch_unique]
  intro sel hsel
  simp only [Lz77.spec.djinn_leaf_mincost_8]
  simp [djinn_leaves, bind_ok_iff', hsel, ismatch_spec_iff, spec.djinn_ghost_copies.Z]
  simp only [hn.1, hn.2, true_and]
  tauto

/-- `ismatch(s, s.len() - n, d, l)` as a statement. -/
theorem mincost_11_iff (n : ℤ) (s : Aeneas.Std.Slice U8) (k l d : ℤ)
    (hn : 0 ≤ n ∧ n ≤ s.val.length) :
    (∃ (sel_ismatch : (Aeneas.Std.Slice U8) × ℤ × ℤ × ℤ → Result Bool), Djinn.Vocab.Selects (fun a_ v_ => ismatch_spec a_.1 a_.2.1 a_.2.2.1 a_.2.2.2 v_) sel_ismatch ∧ (Lz77.spec.djinn_leaf_mincost_11 ⟨fun _ a0 a1 a2 a3 => sel_ismatch (a0, a1, a2, a3)⟩ () n s k l d) = ok true)
    ↔ ismatchP s.val (s.val.length - n) d l := by
  rw [exists_sel_graph_iff ismatch_unique]
  intro sel hsel
  simp only [Lz77.spec.djinn_leaf_mincost_11]
  simp [djinn_leaves, bind_ok_iff', hsel, ismatch_spec_iff, spec.djinn_ghost_copies.Z]
  simp only [hn.1, hn.2, true_and]

/-- One unfolding of `mincost`, assuming uniqueness below `n` (proved by induction next). -/
theorem mincost_spec_iff_aux (n : ℤ) (s : Aeneas.Std.Slice U8) (k : ℤ)
    (huniq : ∀ m : ℤ, m.toNat < n.toNat → ∀ (s : Aeneas.Std.Slice U8) (v w : ℤ),
      mincost_spec m s v → mincost_spec m s w → v = w) :
    mincost_spec n s k ↔
      (0 ≤ n ∧ n ≤ s.val.length) ∧ (n = 0 → k = 0) ∧ (n ≠ 0 →
        (∃ a, mincost_spec (n - 1) s a ∧ k ≤ 1 + a) ∧
        (∀ l d : ℤ, ismatchP s.val (s.val.length - n) d l → ∃ b, mincost_spec (n - l) s b ∧ k ≤ 1 + b) ∧
        ((∃ a, mincost_spec (n - 1) s a ∧ k = 1 + a) ∨
         (∃ l d : ℤ, ismatchP s.val (s.val.length - n) d l ∧ ∃ b, mincost_spec (n - l) s b ∧ k = 1 + b))) := by
  rw [mincost_spec]
  rw [show (Lz77.spec.djinn_leaf_mincost_1 n s = ok true) ↔ mincost_pre n s from Iff.rfl, mincost_pre_iff]
  by_cases hpre : 0 ≤ n ∧ n ≤ s.val.length
  · simp only [hpre, true_and, true_implies]
    have hRu : ∀ (a : ℤ × Aeneas.Std.Slice U8) (v w : ℤ),
        (∃ _ : Djinn.Vocab.measure (Lz77.spec.djinn_leaf_mincost_0 a.1 a.2) < Djinn.Vocab.measure (Lz77.spec.djinn_leaf_mincost_0 n s), mincost_spec a.1 a.2 v) →
        (∃ _ : Djinn.Vocab.measure (Lz77.spec.djinn_leaf_mincost_0 a.1 a.2) < Djinn.Vocab.measure (Lz77.spec.djinn_leaf_mincost_0 n s), mincost_spec a.1 a.2 w) → v = w := by
      rintro a v w ⟨hm, hv⟩ ⟨-, hw⟩
      simp only [measure_mincost_0] at hm
      exact huniq a.1 hm a.2 v w hv hw
    simp only [mincost_4_iff hRu, mincost_9_iff hRu, mincost_10_iff hRu, mincost_12_iff hRu,
      mincost_8_iff _ _ _ _ _ _ hpre, mincost_11_iff _ _ _ _ _ hpre]
    by_cases hz : n = 0
    · subst hz
      simp [djinn_leaves]
    · simp only [measure_mincost_0]
      simp [djinn_leaves, hz, global_simps, spec.djinn_ghost_copies.Z]
      have hn0 : 0 < n := by omega
      simp only [hn0, true_and]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h1, ?_, ?_⟩
        · intro l d hm
          have hb := ismatchP_bounds hm
          exact (h2 l (by omega) (by omega) d (by omega) (by omega) hm).2
        · rcases h3 with h3 | ⟨l, ⟨d, hm⟩, -, hb⟩
          · exact Or.inl h3
          · exact Or.inr ⟨l, ⟨d, hm⟩, hb⟩
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h1, ?_, ?_⟩
        · intro l _ _ d _ _ hm
          have hb := ismatchP_bounds hm
          exact ⟨by omega, h2 l d hm⟩
        · rcases h3 with h3 | ⟨l, ⟨d, hm⟩, hb⟩
          · exact Or.inl h3
          · have hbd := ismatchP_bounds hm
            exact Or.inr ⟨l, ⟨d, hm⟩, by omega, hb⟩
  · simp [hpre]

theorem mincost_unique_aux : ∀ (n : ℤ) (s : Aeneas.Std.Slice U8) (v w : ℤ),
    mincost_spec n s v → mincost_spec n s w → v = w := by
  intro n
  induction n using (measure Int.toNat).wf.induction with
  | h n ih =>
  intro s v w hv hw
  have huniq : ∀ m : ℤ, m.toNat < n.toNat → ∀ (s : Aeneas.Std.Slice U8) (v w : ℤ),
      mincost_spec m s v → mincost_spec m s w → v = w :=
    fun m hm => ih m (by change m.toNat < n.toNat; exact hm)
  rw [mincost_spec_iff_aux n s v huniq] at hv
  rw [mincost_spec_iff_aux n s w huniq] at hw
  obtain ⟨hpre, hv0, hvn⟩ := hv
  obtain ⟨-, hw0, hwn⟩ := hw
  by_cases hz : n = 0
  · rw [hv0 hz, hw0 hz]
  · have hn1 : (n - 1).toNat < n.toNat := by omega
    have hnl : ∀ l : ℤ, 3 ≤ l → l ≤ n → (n - l).toNat < n.toNat := by intro l _ _; omega
    obtain ⟨⟨a, ha, hva⟩, hvall, hvcase⟩ := hvn hz
    obtain ⟨⟨a', ha', hwa⟩, hwall, hwcase⟩ := hwn hz
    have haa := huniq (n - 1) hn1 s a a' ha ha'
    subst haa
    -- v ≤ w
    have hvw : v ≤ w := by
      rcases hwcase with ⟨b, hb, hwb⟩ | ⟨l, d, hm, b, hb, hwb⟩
      · have := huniq (n - 1) hn1 s a b ha hb
        omega
      · have hbd := ismatchP_bounds hm
        obtain ⟨c, hc, hvc⟩ := hvall l d hm
        have := huniq (n - l) (hnl l (by omega) (by omega)) s b c hb hc
        omega
    have hwv : w ≤ v := by
      rcases hvcase with ⟨b, hb, hvb⟩ | ⟨l, d, hm, b, hb, hvb⟩
      · have := huniq (n - 1) hn1 s a b ha hb
        omega
      · have hbd := ismatchP_bounds hm
        obtain ⟨c, hc, hwc⟩ := hwall l d hm
        have := huniq (n - l) (hnl l (by omega) (by omega)) s b c hb hc
        omega
    omega

theorem mincost_unique : ∀ (a : ℤ × Aeneas.Std.Slice U8) (v w : ℤ),
    mincost_spec a.1 a.2 v → mincost_spec a.1 a.2 w → v = w :=
  fun a v w hv hw => mincost_unique_aux a.1 a.2 v w hv hw

theorem mincost_spec_iff (n : ℤ) (s : Aeneas.Std.Slice U8) (k : ℤ) :
    mincost_spec n s k ↔
      (0 ≤ n ∧ n ≤ s.val.length) ∧ (n = 0 → k = 0) ∧ (n ≠ 0 →
        (∃ a, mincost_spec (n - 1) s a ∧ k ≤ 1 + a) ∧
        (∀ l d : ℤ, ismatchP s.val (s.val.length - n) d l → ∃ b, mincost_spec (n - l) s b ∧ k ≤ 1 + b) ∧
        ((∃ a, mincost_spec (n - 1) s a ∧ k = 1 + a) ∨
         (∃ l d : ℤ, ismatchP s.val (s.val.length - n) d l ∧ ∃ b, mincost_spec (n - l) s b ∧ k = 1 + b))) :=
  mincost_spec_iff_aux n s k (fun m _ s v w => mincost_unique_aux m s v w)

theorem mincost_bounds : ∀ (n : ℤ) (s : Aeneas.Std.Slice U8) (k : ℤ),
    mincost_spec n s k → 0 ≤ k ∧ k ≤ n := by
  intro n
  induction n using (measure Int.toNat).wf.induction with
  | h n ih =>
  intro s k h
  rw [mincost_spec_iff] at h
  obtain ⟨hpre, h0, hn⟩ := h
  by_cases hz : n = 0
  · have := h0 hz; omega
  · have hn1 : (n - 1).toNat < n.toNat := by omega
    obtain ⟨⟨a, ha, hka⟩, -, hc⟩ := hn hz
    have hab := ih (n - 1) (by change (n - 1).toNat < n.toNat; exact hn1) s a ha
    refine ⟨?_, by omega⟩
    rcases hc with ⟨b, hb, he⟩ | ⟨l, d, hm, b, hb, he⟩
    · have := ih (n - 1) (by change (n - 1).toNat < n.toNat; exact hn1) s b hb
      omega
    · have hbd := ismatchP_bounds hm
      have hnl : (n - l).toNat < n.toNat := by omega
      have := ih (n - l) (by change (n - l).toNat < n.toNat; exact hnl) s b hb
      omega

theorem ismatch_exists (s : Aeneas.Std.Slice U8) (j d l : ℤ) (hpre : 0 ≤ j ∧ j ≤ s.val.length) :
    ∃ b, ismatch_spec s j d l b := by
  classical
  exact ⟨decide (ismatchP s.val j d l), by rw [ismatch_spec_iff]; simp [hpre]⟩

theorem exists_min_nat (P : ℕ → Prop) (h : ∃ m, P m) : ∃ k, P k ∧ ∀ m, P m → k ≤ m := by
  classical
  exact ⟨Nat.find h, Nat.find_spec h, fun m hm => Nat.find_min' h hm⟩

theorem mincost_exists : ∀ (n : ℤ) (s : Aeneas.Std.Slice U8), 0 ≤ n → n ≤ s.val.length →
    ∃ k, mincost_spec n s k := by
  intro n
  induction n using (measure Int.toNat).wf.induction with
  | h n ih =>
  intro s hn0 hnl
  by_cases hz : n = 0
  · subst hz
    exact ⟨0, by rw [mincost_spec_iff]; simp [hnl]⟩
  · have hn1 : (n - 1).toNat < n.toNat := by omega
    obtain ⟨a, ha⟩ := ih (n - 1) (by change (n - 1).toNat < n.toNat; exact hn1) s (by omega) (by omega)
    have ha0 := mincost_bounds _ _ _ ha
    have hP : ∃ m : ℕ,
        (∃ a, mincost_spec (n - 1) s a ∧ (m : ℤ) = 1 + a) ∨
        (∃ l d : ℤ, ismatchP s.val (s.val.length - n) d l ∧
          ∃ b, mincost_spec (n - l) s b ∧ (m : ℤ) = 1 + b) :=
      ⟨(1 + a).toNat, Or.inl ⟨a, ha, by omega⟩⟩
    obtain ⟨k, hspec, hmin⟩ := exists_min_nat _ hP
    refine ⟨k, ?_⟩
    rw [mincost_spec_iff]
    refine ⟨⟨hn0, hnl⟩, fun h => absurd h hz, fun _ => ⟨⟨a, ha, ?_⟩, ?_, ?_⟩⟩
    · have h1a : ((1 + a).toNat : ℤ) = 1 + a := by clear hP hspec hmin; omega
      have := hmin (1 + a).toNat (Or.inl ⟨a, ha, h1a⟩)
      clear hP hspec hmin
      omega
    · intro l d hm
      have hbd := ismatchP_bounds hm
      have hnl' : (n - l).toNat < n.toNat := by clear hP hspec hmin; omega
      obtain ⟨b, hb⟩ := ih (n - l) (by change (n - l).toNat < n.toNat; exact hnl') s
        (by clear hP hspec hmin; omega) (by clear hP hspec hmin; omega)
      have hb0 := mincost_bounds _ _ _ hb
      refine ⟨b, hb, ?_⟩
      have h1b : ((1 + b).toNat : ℤ) = 1 + b := by clear hP hspec hmin; omega
      have := hmin (1 + b).toNat (Or.inr ⟨l, d, hm, b, hb, h1b⟩)
      clear hP hspec hmin
      omega
    · rcases hspec with ⟨a', ha', he⟩ | ⟨l, d, hm, b, hb, he⟩
      · exact Or.inl ⟨a', ha', he⟩
      · exact Or.inr ⟨l, d, hm, b, hb, he⟩

/-! ## besttoken -/

theorem besttoken_pre_iff (n : ℤ) (s : Aeneas.Std.Slice U8) :
    besttoken_pre n s ↔ 1 ≤ n ∧ n ≤ s.val.length := by
  simp [besttoken_pre, djinn_leaves]

theorem besttoken_2_iff (n : ℤ) (s : Aeneas.Std.Slice U8) (t : Lz77.spec.Token) (ch_0 : U8) :
    (∃ (sel_mincost : ℤ × (Aeneas.Std.Slice U8) → Result ℤ), Djinn.Vocab.Selects (fun a_ v_ => mincost_spec a_.1 a_.2 v_) sel_mincost ∧ (Lz77.spec.djinn_leaf_besttoken_2 ⟨fun _ a0 a1 => sel_mincost (a0, a1)⟩ () n s t ch_0) = ok true)
    ↔ ∃ a, mincost_spec (n - 1) s a ∧ mincost_spec n s (1 + a) := by
  rw [exists_sel_graph_iff mincost_unique]
  intro sel hsel
  simp [djinn_leaves, bind_ok_iff', hsel, spec.djinn_ghost_copies.Z]

theorem besttoken_6_iff (n : ℤ) (s : Aeneas.Std.Slice U8) (t : Lz77.spec.Token) (ch_0 : U8) (l d : ℤ)
    (X : Prop) (hn : 0 ≤ n ∧ n ≤ s.val.length) :
    (∃ (sel_ismatch : (Aeneas.Std.Slice U8) × ℤ × ℤ × ℤ → Result Bool), Djinn.Vocab.Selects (fun a_ v_ => ismatch_spec a_.1 a_.2.1 a_.2.2.1 a_.2.2.2 v_) sel_ismatch ∧ (∃ (b_3 : Bool), (Lz77.spec.djinn_leaf_besttoken_6 ⟨fun _ a0 a1 a2 a3 => sel_ismatch (a0, a1, a2, a3)⟩ () n s t ch_0 l d) = ok b_3 ∧ (b_3 = true → X)))
    ↔ (ismatchP s.val (s.val.length - n) d l → X) := by
  rw [exists_sel_graph_iff ismatch_unique]
  intro sel hsel
  simp [djinn_leaves, bind_ok_iff', hsel, ismatch_spec_iff, spec.djinn_ghost_copies.Z]
  simp only [hn.1, hn.2, true_and]
  tauto

theorem besttoken_7_iff (n : ℤ) (s : Aeneas.Std.Slice U8) (t : Lz77.spec.Token) (ch_0 : U8) (l d : ℤ) :
    (∃ (sel_mincost : ℤ × (Aeneas.Std.Slice U8) → Result ℤ), Djinn.Vocab.Selects (fun a_ v_ => mincost_spec a_.1 a_.2 v_) sel_mincost ∧ (Lz77.spec.djinn_leaf_besttoken_7 ⟨fun _ a0 a1 => sel_mincost (a0, a1)⟩ () n s t ch_0 l d) = ok true)
    ↔ ∃ b, mincost_spec (n - l) s b ∧ ∃ c, mincost_spec n s c ∧ ¬ 1 + b = c := by
  rw [exists_sel_graph_iff mincost_unique]
  intro sel hsel
  simp [djinn_leaves, bind_ok_iff', hsel, spec.djinn_ghost_copies.Z]

theorem besttoken_8_iff (n : ℤ) (s : Aeneas.Std.Slice U8) (t : Lz77.spec.Token) (dist_0 len_1 : U32)
    (hn : 0 ≤ n ∧ n ≤ s.val.length) :
    (∃ (sel_ismatch : (Aeneas.Std.Slice U8) × ℤ × ℤ × ℤ → Result Bool), Djinn.Vocab.Selects (fun a_ v_ => ismatch_spec a_.1 a_.2.1 a_.2.2.1 a_.2.2.2 v_) sel_ismatch ∧ (Lz77.spec.djinn_leaf_besttoken_8 ⟨fun _ a0 a1 a2 a3 => sel_ismatch (a0, a1, a2, a3)⟩ () n s t dist_0 len_1) = ok true)
    ↔ ismatchP s.val (s.val.length - n) dist_0.val len_1.val := by
  rw [exists_sel_graph_iff ismatch_unique]
  intro sel hsel
  simp [djinn_leaves, bind_ok_iff', hsel, ismatch_spec_iff, spec.djinn_ghost_copies.Z]
  simp only [hn.1, hn.2, true_and]

theorem besttoken_9_iff (n : ℤ) (s : Aeneas.Std.Slice U8) (t : Lz77.spec.Token) (dist_0 len_1 : U32) :
    (∃ (sel_mincost : ℤ × (Aeneas.Std.Slice U8) → Result ℤ), Djinn.Vocab.Selects (fun a_ v_ => mincost_spec a_.1 a_.2 v_) sel_mincost ∧ (Lz77.spec.djinn_leaf_besttoken_9 ⟨fun _ a0 a1 => sel_mincost (a0, a1)⟩ () n s t dist_0 len_1) = ok true)
    ↔ ∃ a, mincost_spec (n - len_1.val) s a ∧ mincost_spec n s (1 + a) := by
  rw [exists_sel_graph_iff mincost_unique]
  intro sel hsel
  simp [djinn_leaves, bind_ok_iff', hsel, spec.djinn_ghost_copies.Z]

theorem besttoken_13_iff (n : ℤ) (s : Aeneas.Std.Slice U8) (t : Lz77.spec.Token) (dist_0 len_1 : U32)
    (l d : ℤ) (X : Prop) (hn : 0 ≤ n ∧ n ≤ s.val.length) :
    (∃ (sel_ismatch : (Aeneas.Std.Slice U8) × ℤ × ℤ × ℤ → Result Bool), Djinn.Vocab.Selects (fun a_ v_ => ismatch_spec a_.1 a_.2.1 a_.2.2.1 a_.2.2.2 v_) sel_ismatch ∧ (∃ (b_7 : Bool), (Lz77.spec.djinn_leaf_besttoken_13 ⟨fun _ a0 a1 a2 a3 => sel_ismatch (a0, a1, a2, a3)⟩ () n s t dist_0 len_1 l d) = ok b_7 ∧ (b_7 = true → X)))
    ↔ (ismatchP s.val (s.val.length - n) d l → X) := by
  rw [exists_sel_graph_iff ismatch_unique]
  intro sel hsel
  simp [djinn_leaves, bind_ok_iff', hsel, ismatch_spec_iff, spec.djinn_ghost_copies.Z]
  simp only [hn.1, hn.2, true_and]
  tauto

theorem besttoken_14_iff (n : ℤ) (s : Aeneas.Std.Slice U8) (t : Lz77.spec.Token) (dist_0 len_1 : U32)
    (l d : ℤ) :
    (∃ (sel_mincost : ℤ × (Aeneas.Std.Slice U8) → Result ℤ), Djinn.Vocab.Selects (fun a_ v_ => mincost_spec a_.1 a_.2 v_) sel_mincost ∧ (Lz77.spec.djinn_leaf_besttoken_14 ⟨fun _ a0 a1 => sel_mincost (a0, a1)⟩ () n s t dist_0 len_1 l d) = ok true)
    ↔ ∃ b, mincost_spec (n - l) s b ∧ ∃ c, mincost_spec n s c ∧ ¬ 1 + b = c := by
  rw [exists_sel_graph_iff mincost_unique]
  intro sel hsel
  simp [djinn_leaves, bind_ok_iff', hsel, spec.djinn_ghost_copies.Z]

theorem besttoken_15_iff (n : ℤ) (s : Aeneas.Std.Slice U8) (t : Lz77.spec.Token) (dist_0 len_1 : U32)
    (d : ℤ) (X : Prop) (hn : 0 ≤ n ∧ n ≤ s.val.length) :
    (∃ (sel_ismatch : (Aeneas.Std.Slice U8) × ℤ × ℤ × ℤ → Result Bool), Djinn.Vocab.Selects (fun a_ v_ => ismatch_spec a_.1 a_.2.1 a_.2.2.1 a_.2.2.2 v_) sel_ismatch ∧ (∃ (b_8 : Bool), (Lz77.spec.djinn_leaf_besttoken_15 ⟨fun _ a0 a1 a2 a3 => sel_ismatch (a0, a1, a2, a3)⟩ () n s t dist_0 len_1 d) = ok b_8 ∧ (b_8 = true → X)))
    ↔ (ismatchP s.val (s.val.length - n) d len_1.val → X) := by
  rw [exists_sel_graph_iff ismatch_unique]
  intro sel hsel
  simp [djinn_leaves, bind_ok_iff', hsel, ismatch_spec_iff, spec.djinn_ghost_copies.Z]
  simp only [hn.1, hn.2, true_and]
  tauto

theorem besttoken_16_iff (n : ℤ) (s : Aeneas.Std.Slice U8) (t : Lz77.spec.Token) (dist_0 len_1 : U32)
    (d : ℤ) :
    (∃ (sel_mincost : ℤ × (Aeneas.Std.Slice U8) → Result ℤ), Djinn.Vocab.Selects (fun a_ v_ => mincost_spec a_.1 a_.2 v_) sel_mincost ∧ (Lz77.spec.djinn_leaf_besttoken_16 ⟨fun _ a0 a1 => sel_mincost (a0, a1)⟩ () n s t dist_0 len_1 d) = ok true)
    ↔ ∃ b, mincost_spec (n - len_1.val) s b ∧ ∃ c, mincost_spec n s c ∧ ¬ 1 + b = c := by
  rw [exists_sel_graph_iff mincost_unique]
  intro sel hsel
  simp [djinn_leaves, bind_ok_iff', hsel, spec.djinn_ghost_copies.Z]

theorem besttoken_17_iff (n : ℤ) (s : Aeneas.Std.Slice U8) (t : Lz77.spec.Token) :
    (∃ (sel_toklen : Lz77.spec.Token → Result U32), Djinn.Vocab.Selects (fun a_ v_ => toklen_spec a_ v_) sel_toklen ∧ (Lz77.spec.djinn_leaf_besttoken_17 ⟨fun _ a0 => sel_toklen (a0)⟩ () n s t) = ok true)
    ↔ 1 ≤ ((tokenLength t).val : ℤ) ∧ ((tokenLength t).val : ℤ) ≤ n := by
  rw [exists_sel_graph_iff toklen_unique]
  intro sel hsel
  simp [djinn_leaves, bind_ok_iff', hsel, toklen_iff, spec.djinn_ghost_copies.Z]

theorem besttoken_18_iff (n : ℤ) (s : Aeneas.Std.Slice U8) (t : Lz77.spec.Token) :
    (∃ (sel_mincost : ℤ × (Aeneas.Std.Slice U8) → Result ℤ), Djinn.Vocab.Selects (fun a_ v_ => mincost_spec a_.1 a_.2 v_) sel_mincost ∧ (∃ (sel_toklen : Lz77.spec.Token → Result U32), Djinn.Vocab.Selects (fun a_ v_ => toklen_spec a_ v_) sel_toklen ∧ (Lz77.spec.djinn_leaf_besttoken_18 ⟨fun _ a0 a1 => sel_mincost (a0, a1)⟩ ⟨fun _ a0 => sel_toklen (a0)⟩ () () n s t) = ok true))
    ↔ ∃ a, mincost_spec (n - (tokenLength t).val) s a ∧ mincost_spec n s (1 + a) := by
  rw [exists_sel_graph_iff mincost_unique]
  intro sel hsel
  rw [exists_sel_graph_iff toklen_unique]
  intro sel_t hsel_t
  simp [djinn_leaves, bind_ok_iff', hsel, hsel_t, toklen_iff, spec.djinn_ghost_copies.Z]

/-- The plain form of `besttoken`. -/
def BestP (n : ℤ) (s : Aeneas.Std.Slice U8) (t : Lz77.spec.Token) : Prop :=
  (1 ≤ n ∧ n ≤ s.val.length) ∧
  match t with
  | .Lit ch => ch = s.val[(s.val.length - n).toNat]! ∧
      (∃ a, mincost_spec (n - 1) s a ∧ mincost_spec n s (1 + a)) ∧
      (∀ l : ℤ, 3 ≤ l → l < 259 → ∀ d : ℤ, 1 ≤ d → d < 32769 →
        ismatchP s.val (s.val.length - n) d l →
        ∃ b, mincost_spec (n - l) s b ∧ ∃ c, mincost_spec n s c ∧ ¬ 1 + b = c)
  | .Match dist len => ismatchP s.val (s.val.length - n) dist.val len.val ∧
      (∃ a, mincost_spec (n - len.val) s a ∧ mincost_spec n s (1 + a)) ∧
      (∀ l : ℤ, (len.val : ℤ) + 1 ≤ l → l < 259 → ∀ d : ℤ, 1 ≤ d → d < 32769 →
        ismatchP s.val (s.val.length - n) d l →
        ∃ b, mincost_spec (n - l) s b ∧ ∃ c, mincost_spec n s c ∧ ¬ 1 + b = c) ∧
      (∀ d : ℤ, 1 ≤ d → d < dist.val → ismatchP s.val (s.val.length - n) d len.val →
        ∃ b, mincost_spec (n - len.val) s b ∧ ∃ c, mincost_spec n s c ∧ ¬ 1 + b = c)

theorem besttoken_spec_iff (n : ℤ) (s : Aeneas.Std.Slice U8) (t : Lz77.spec.Token) :
    besttoken_spec n s t ↔ BestP n s t := by
  unfold besttoken_spec BestP
  rw [besttoken_pre_iff]
  by_cases hpre : 1 ≤ n ∧ n ≤ s.val.length
  · have hn : 0 ≤ n ∧ n ≤ s.val.length := by omega
    simp only [hpre, true_and]
    simp only [besttoken_2_iff, besttoken_6_iff _ _ _ _ _ _ _ hn, besttoken_7_iff,
      besttoken_8_iff _ _ _ _ _ hn, besttoken_9_iff, besttoken_13_iff _ _ _ _ _ _ _ _ hn,
      besttoken_14_iff, besttoken_15_iff _ _ _ _ _ _ _ hn, besttoken_16_iff]
    cases t with
    | Lit ch =>
      simp only [Lz77.spec.djinn_leaf_besttoken_1, ghost_at_eq]
      have h0 : 0 ≤ (s.val.length : ℤ) - n ∧ ((s.val.length : ℤ) - n).toNat < s.val.length := by omega
      simp [djinn_leaves, bind_ok_iff', h0, hn.1, hn.2, hpre.1, hpre.2, global_simps,
        spec.djinn_ghost_copies.Z]
    | Match dist len =>
      simp [djinn_leaves, bind_ok_iff', global_simps, spec.djinn_ghost_copies.Z]
  · simp [hpre]

theorem besttoken_unique : ∀ (a : ℤ × Aeneas.Std.Slice U8) (v w : Lz77.spec.Token),
    besttoken_spec a.1 a.2 v → besttoken_spec a.1 a.2 w → v = w := by
  rintro ⟨n, s⟩ a b ha hb
  simp only at ha hb
  rw [besttoken_spec_iff] at ha hb
  have excl : ∀ {r : ℤ},
      (∃ x, mincost_spec r s x ∧ mincost_spec n s (1 + x)) →
      (∃ y, mincost_spec r s y ∧ ∃ z, mincost_spec n s z ∧ ¬ 1 + y = z) → False := by
    rintro r ⟨x, hx, hnx⟩ ⟨y, hy, z, hz, hne⟩
    have := mincost_unique_aux _ _ _ _ hx hy
    have := mincost_unique_aux _ _ _ _ hnx hz
    omega
  cases a with
  | Lit ca =>
    cases b with
    | Lit cb => rw [ha.2.1, hb.2.1]
    | Match db lb =>
      have hbd := ismatchP_bounds hb.2.1
      exact False.elim (excl hb.2.2.1
        (ha.2.2.2 lb.val (by omega) (by omega) db.val (by omega) (by omega) hb.2.1))
  | Match da la =>
    cases b with
    | Lit cb =>
      have hbd := ismatchP_bounds ha.2.1
      exact False.elim (excl ha.2.2.1
        (hb.2.2.2 la.val (by omega) (by omega) da.val (by omega) (by omega) ha.2.1))
    | Match db lb =>
      have hbda := ismatchP_bounds ha.2.1
      have hbdb := ismatchP_bounds hb.2.1
      have hl : la = lb := by
        apply UScalar.eq_of_val_eq
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact excl hb.2.2.1
            (ha.2.2.2.1 lb.val (by omega) (by omega) db.val (by omega) (by omega) hb.2.1)
        · exact excl ha.2.2.1
            (hb.2.2.2.1 la.val (by omega) (by omega) da.val (by omega) (by omega) ha.2.1)
      subst hl
      have hd : da = db := by
        apply UScalar.eq_of_val_eq
        by_contra hne
        have hda := (ismatchP_bounds ha.2.1).1
        have hdb := (ismatchP_bounds hb.2.1).1
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact excl ha.2.2.1 (hb.2.2.2.2 da.val (by omega) (by omega) ha.2.1)
        · exact excl hb.2.2.1 (ha.2.2.2.2 db.val (by omega) (by omega) hb.2.1)
      subst hd
      rfl

/-! ## compress -/

theorem compress_0_iff (s : Aeneas.Std.Slice U8) (ts : Aeneas.Std.Slice Lz77.spec.Token) :
    (∃ (sel_encoded : (Aeneas.Std.Slice Lz77.spec.Token) → Result ℤ), Djinn.Vocab.Selects (fun a_ v_ => encoded_spec a_ v_) sel_encoded ∧ (Lz77.spec.djinn_leaf_compress_0 ⟨fun _ a0 => sel_encoded (a0)⟩ () s ts) = ok true)
    ↔ byteCount ts.val = s.val.length := by
  rw [exists_sel_graph_iff encoded_unique]
  intro sel hsel
  simp [djinn_leaves, bind_ok_iff', hsel, encoded_iff, spec.djinn_ghost_copies.Z]

theorem compress_2_iff (s : Aeneas.Std.Slice U8) (ts : Aeneas.Std.Slice Lz77.spec.Token) (i : ℤ) :
    (∃ (sel_besttoken : ℤ × (Aeneas.Std.Slice U8) → Result Lz77.spec.Token), Djinn.Vocab.Selects (fun a_ v_ => besttoken_spec a_.1 a_.2 v_) sel_besttoken ∧ (∃ (sel_encoded : (Aeneas.Std.Slice Lz77.spec.Token) → Result ℤ), Djinn.Vocab.Selects (fun a_ v_ => encoded_spec a_ v_) sel_encoded ∧ (Lz77.spec.djinn_leaf_compress_2 ⟨fun _ a0 a1 => sel_besttoken (a0, a1)⟩ ⟨fun _ a0 => sel_encoded (a0)⟩ () () s ts i) = ok true))
    ↔ 0 ≤ i ∧ i.toNat < ts.val.length ∧
        besttoken_spec (s.val.length - byteCount (ts.val.take i.toNat)) s ts.val[i.toNat]! := by
  rw [exists_sel_graph_iff besttoken_unique]
  intro sel_b hsel_b
  rw [exists_sel_graph_iff encoded_unique]
  intro sel_e hsel_e
  simp only [Lz77.spec.djinn_leaf_compress_2, ghost_at_eq]
  simp [djinn_leaves, bind_ok_iff', hsel_b, hsel_e, encoded_iff, spec.djinn_ghost_copies.Z]
  intro h0
  constructor
  · rintro ⟨-, hb, -, hlt⟩; exact ⟨hlt, hb⟩
  · rintro ⟨hlt, hb⟩; exact ⟨by omega, hb, h0, hlt⟩

theorem compress_3_iff (s : Aeneas.Std.Slice U8) (ts : Aeneas.Std.Slice Lz77.spec.Token) :
    (∃ (sel_decode : (Aeneas.Std.Slice Lz77.spec.Token) → Result (alloc.vec.Vec U8)), Djinn.Vocab.Selects (fun a_ v_ => decode_spec a_ v_) sel_decode ∧ (Lz77.spec.djinn_leaf_compress_3 ⟨fun _ a0 => sel_decode (a0)⟩ () s ts) = ok true)
    ↔ ∃ v, decode_spec ts v ∧ v.val = s.val := by
  constructor
  · rintro ⟨sel, hsel, h⟩
    simp [djinn_leaves, bind_ok_iff'] at h
    obtain ⟨y, hy, hys⟩ := h
    exact ⟨y, hsel.1 _ _ hy, hys⟩
  · rintro ⟨y, hy, hys⟩
    obtain ⟨sel, hsel, hs⟩ := (exists_sel_iff (fun a_ v_ => decode_spec a_ v_) ts y).2 hy
    refine ⟨sel, hsel, ?_⟩
    simp [djinn_leaves, bind_ok_iff', hs, hys]

theorem compress_4_iff (s : Aeneas.Std.Slice U8) (ts : Aeneas.Std.Slice Lz77.spec.Token) :
    (∃ (sel_mincost : ℤ × (Aeneas.Std.Slice U8) → Result ℤ), Djinn.Vocab.Selects (fun a_ v_ => mincost_spec a_.1 a_.2 v_) sel_mincost ∧ (Lz77.spec.djinn_leaf_compress_4 ⟨fun _ a0 a1 => sel_mincost (a0, a1)⟩ () s ts) = ok true)
    ↔ mincost_spec s.val.length s ts.val.length := by
  rw [exists_sel_graph_iff mincost_unique]
  intro sel hsel
  simp [djinn_leaves, bind_ok_iff', hsel, spec.djinn_ghost_copies.Z]

/-- The plain form of `compress`. -/
def CompressP (s : Aeneas.Std.Slice U8) (ts : List Lz77.spec.Token) : Prop :=
  byteCount ts = s.val.length ∧
  ∀ i : ℕ, i < ts.length → besttoken_spec (s.val.length - byteCount (ts.take i)) s ts[i]!

theorem compress_spec_iff (s : Aeneas.Std.Slice U8) (ts : alloc.vec.Vec Lz77.spec.Token) :
    compress_spec s ts ↔ CompressP s ts.val := by
  unfold compress_spec CompressP
  simp only [compress_pre, true_and, compress_0_iff, compress_2_iff, Vec.deref_val]
  simp [djinn_leaves]
  intro _
  constructor
  · intro h i hi
    have := h i (by omega) (by omega)
    simpa using this.2.2
  · intro h i hi0 hi
    refine ⟨hi0, by omega, ?_⟩
    have := h i.toNat (by omega)
    simpa using this

end Lz77.Proofs
