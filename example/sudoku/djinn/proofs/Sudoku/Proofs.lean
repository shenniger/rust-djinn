/-  Proofs.lean — the implementer's file. Written once by `cargo djinn
    translate`, never overwritten. Replace every `sorry`; add any helper
    lemmas you need (loop invariants, bridging lemmas) in this file.

    Organization: `Proofs/Bridge.lean` restates every relation of `Spec.lean`
    in first-order form over `List` views (`f_spec_old`) and proves the two
    forms equivalent (`f_spec_iff`); `Proofs/Solver.lean` proves the
    backtracking search correct against those forms. This file proves the
    obligations: the structural ones (`unambiguous`, `ens`, `impl_correct`)
    cross the bridge once, the `wf` ones read the leaves directly. -/
import Aeneas
import Sudoku.Spec
import Sudoku.Code.Funs
import Sudoku.Proofs.Bridge
import Sudoku.Proofs.Solver

open Aeneas Std Result
open Sudoku.Spec
open Djinn.Vocab
open scoped Classical

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Sudoku.Proofs

/-! ## Existence of outputs (used by the `wf` obligations at call sites) -/

theorem sameunit_exists (i j : ℤ) (hi : 0 ≤ i) (hi81 : i < 81) (hj : 0 ≤ j) (hj81 : j < 81) :
    ∃ b, sameunit_spec i j b := by
  refine ⟨decide (((i / 9) = (j / 9) ∨ (i % 9) = (j % 9)) ∨ ((i / 27) = (j / 27) ∧ ((i % 9) / 3) = ((j % 9) / 3))), ?_⟩
  rw [sameunit_spec_iff]
  exact ⟨⟨⟨⟨hi, hi81⟩, hj⟩, hj81⟩, by simp⟩

theorem prefixthen_exists (g c : Aeneas.Std.Slice U8) (i d : ℤ)
    (hg : g.val.length = 81) (hc : c.val.length = 81)
    (hi : 0 ≤ i) (hi81 : i < 81) (hd0 : 0 ≤ d) (hd255 : d ≤ 255) :
    ∃ h : alloc.vec.Vec U8, prefixthen_spec g c i d h := by
  obtain ⟨h, hp⟩ := prefix_witness (g := g.val) (c := c.val) (i := i) (d := d) hg hc hi hi81 hd0 hd255
  obtain ⟨v, hv⟩ := exists_vec_of_list h (small_le_usize_max _ (by have := hp.2.1; omega))
  refine ⟨v, ?_⟩
  rw [prefixthen_spec_iff, hv]
  exact hp

/-! ## sameunit -/

theorem sameunit.wf :
    ∀ (i : ℤ) (j : ℤ) (b : Bool),
      sameunit_spec i j b →
      ∃ r_, (Sudoku.spec.djinn_leaf_sameunit_1 i j b) = ok r_ :=
  fun _ _ _ h => ⟨true, h.2⟩

/-! ## completion -/

theorem completion.wf :
    ∀ (g : Aeneas.Std.Slice U8) (c : alloc.vec.Vec U8),
      completion_spec g c →
      ((Sudoku.spec.djinn_leaf_completion_1 g (alloc.vec.Vec.deref c)) = ok true → ∀ i : ℤ, (0 : ℤ) ≤ i → i < (81 : ℤ) → ∃ r_, (Sudoku.spec.djinn_leaf_completion_2 g (alloc.vec.Vec.deref c) i) = ok r_) ∧
      ((Sudoku.spec.djinn_leaf_completion_1 g (alloc.vec.Vec.deref c)) = ok true → ∀ i : ℤ, (0 : ℤ) ≤ i → i < (81 : ℤ) → (Sudoku.spec.djinn_leaf_completion_2 g (alloc.vec.Vec.deref c) i) = ok true → ∃ r_, (Sudoku.spec.djinn_leaf_completion_3 g (alloc.vec.Vec.deref c) i) = ok r_) ∧
      ((Sudoku.spec.djinn_leaf_completion_1 g (alloc.vec.Vec.deref c)) = ok true → ∀ i : ℤ, (0 : ℤ) ≤ i → i < (81 : ℤ) → (Sudoku.spec.djinn_leaf_completion_2 g (alloc.vec.Vec.deref c) i) = ok true → ∀ b_0 : Bool, (Sudoku.spec.djinn_leaf_completion_3 g (alloc.vec.Vec.deref c) i) = ok b_0 → b_0 = true → ∃ r_, (Sudoku.spec.djinn_leaf_completion_4 g (alloc.vec.Vec.deref c) i) = ok r_) ∧
      ((Sudoku.spec.djinn_leaf_completion_1 g (alloc.vec.Vec.deref c)) = ok true → (∀ i : ℤ, (0 : ℤ) ≤ i → i < (81 : ℤ) → ((Sudoku.spec.djinn_leaf_completion_2 g (alloc.vec.Vec.deref c) i) = ok true ∧ (∃ (b_0 : Bool), (Sudoku.spec.djinn_leaf_completion_3 g (alloc.vec.Vec.deref c) i) = ok b_0 ∧ (b_0 = true → (Sudoku.spec.djinn_leaf_completion_4 g (alloc.vec.Vec.deref c) i) = ok true)))) → ∀ i : ℤ, (0 : ℤ) ≤ i → i < (81 : ℤ) → ∀ j : ℤ, (0 : ℤ) ≤ j → j < (81 : ℤ) → ∀ sel_sameunit : ℤ × ℤ → Result Bool, Djinn.Vocab.Selects (fun a_ v_ => sameunit_spec a_.1 a_.2 v_) sel_sameunit → ∃ r_, (Sudoku.spec.djinn_leaf_completion_5 ⟨fun _ a0 a1 => sel_sameunit (a0, a1)⟩ () g (alloc.vec.Vec.deref c) i j) = ok r_) ∧
      ((Sudoku.spec.djinn_leaf_completion_1 g (alloc.vec.Vec.deref c)) = ok true → (∀ i : ℤ, (0 : ℤ) ≤ i → i < (81 : ℤ) → ((Sudoku.spec.djinn_leaf_completion_2 g (alloc.vec.Vec.deref c) i) = ok true ∧ (∃ (b_0 : Bool), (Sudoku.spec.djinn_leaf_completion_3 g (alloc.vec.Vec.deref c) i) = ok b_0 ∧ (b_0 = true → (Sudoku.spec.djinn_leaf_completion_4 g (alloc.vec.Vec.deref c) i) = ok true)))) → ∀ i : ℤ, (0 : ℤ) ≤ i → i < (81 : ℤ) → ∀ j : ℤ, (0 : ℤ) ≤ j → j < (81 : ℤ) → ∀ sel_sameunit : ℤ × ℤ → Result Bool, Djinn.Vocab.Selects (fun a_ v_ => sameunit_spec a_.1 a_.2 v_) sel_sameunit → ∀ b_1 : Bool, (Sudoku.spec.djinn_leaf_completion_5 ⟨fun _ a0 a1 => sel_sameunit (a0, a1)⟩ () g (alloc.vec.Vec.deref c) i j) = ok b_1 → b_1 = true → ∃ r_, (Sudoku.spec.djinn_leaf_completion_6 g (alloc.vec.Vec.deref c) i j) = ok r_) := by
  intro g c h
  have hg : g.val.length = 81 := by
    have := (completion_pre_iff g).mp h.1
    unfold completion_pre_old at this; omega
  have hc : c.val.length = 81 := by
    have := (leaf_completion_1_iff g _).mp h.2.1
    simp at this; omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro _ i hi hi81
    rw [leaf_completion_2_eq g _ i hi (by simp; omega)]
    exact ⟨_, rfl⟩
  · intro _ i hi hi81 _
    rw [leaf_completion_3_eq g _ i hi (by omega)]
    exact ⟨_, rfl⟩
  · intro _ i hi hi81 _ _ _ _
    rw [leaf_completion_4_eq g _ i hi (by omega) (by simp; omega)]
    exact ⟨_, rfl⟩
  · intro _ _ i hi hi81 j hj hj81 sel hsel
    rw [leaf_completion_5_eq]
    split_ifs
    · exact ⟨_, rfl⟩
    · exact hsel.2 (i, j) (sameunit_exists i j hi hi81 hj hj81)
  · intro _ _ i hi hi81 j hj hj81 _ _ _ _ _
    rw [leaf_completion_6_eq g _ i j hi hj (by simp; omega) (by simp; omega)]
    exact ⟨_, rfl⟩

/-! ## prefixthen -/

theorem prefixthen.wf :
    ∀ (g : Aeneas.Std.Slice U8) (c : Aeneas.Std.Slice U8) (i : ℤ) (d : ℤ) (h : alloc.vec.Vec U8),
      prefixthen_spec g c i d h →
      ((Sudoku.spec.djinn_leaf_prefixthen_1 g c i d (alloc.vec.Vec.deref h)) = ok true → ∀ j : ℤ, (0 : ℤ) ≤ j → j < i → ∃ r_, (Sudoku.spec.djinn_leaf_prefixthen_2 g c i d (alloc.vec.Vec.deref h) j) = ok r_) ∧
      ((Sudoku.spec.djinn_leaf_prefixthen_1 g c i d (alloc.vec.Vec.deref h)) = ok true → (∀ j : ℤ, (0 : ℤ) ≤ j → j < i → (Sudoku.spec.djinn_leaf_prefixthen_2 g c i d (alloc.vec.Vec.deref h) j) = ok true) → ∃ r_, (Sudoku.spec.djinn_leaf_prefixthen_3 g c i d (alloc.vec.Vec.deref h)) = ok r_) ∧
      ((Sudoku.spec.djinn_leaf_prefixthen_1 g c i d (alloc.vec.Vec.deref h)) = ok true → (∀ j : ℤ, (0 : ℤ) ≤ j → j < i → (Sudoku.spec.djinn_leaf_prefixthen_2 g c i d (alloc.vec.Vec.deref h) j) = ok true) → (Sudoku.spec.djinn_leaf_prefixthen_3 g c i d (alloc.vec.Vec.deref h)) = ok true → ∀ v_0 : ℤ, (Sudoku.spec.djinn_leaf_prefixthen_4 g c i d (alloc.vec.Vec.deref h)) = ok v_0 → ∀ j : ℤ, v_0 ≤ j → j < (81 : ℤ) → ∃ r_, (Sudoku.spec.djinn_leaf_prefixthen_5 g c i d (alloc.vec.Vec.deref h) j) = ok r_) := by
  intro g c i d h hs
  obtain ⟨⟨⟨hg, hc⟩, hi⟩, hi81⟩ := (prefixthen_pre_iff g c i d).mp hs.1
  have hh : h.val.length = 81 := by
    have := (leaf_prefixthen_1_iff g c i d _).mp hs.2.1
    simp at this; omega
  refine ⟨?_, ?_, ?_⟩
  · intro _ j hj hji
    rw [leaf_prefixthen_2_eq g c i d _ j hj (by simp; omega) (by omega)]
    exact ⟨_, rfl⟩
  · intro _ _
    rw [leaf_prefixthen_3_eq g c i d _ hi (by simp; omega)]
    exact ⟨_, rfl⟩
  · intro _ _ _ v_0 hv j hj hj81
    rw [leaf_prefixthen_4_eq] at hv
    simp only [ok.injEq] at hv
    subst hv
    rw [leaf_prefixthen_5_eq g c i d _ j (by omega) (by simp; omega) (by omega)]
    exact ⟨_, rfl⟩

/-! ## solve: the old-form arguments -/

-- A completion transfers to a prefix puzzle when it agrees with that prefix.
theorem complete_prefix (g c x h : List U8) (i : ℤ)
    (hx : completion_spec_old g x)
    (hp : prefixthen_spec_old g c i ((x[i.toNat]!).val : ℤ) h)
    (he : ∀ j : ℤ, 0 ≤ j → j < i → x[j.toNat]! = c[j.toNat]!) :
    completion_spec_old h x := by
  refine ⟨hp.2.1, hx.2.1, ?_, hx.2.2.2⟩
  intro j hj hj81
  refine ⟨(hx.2.2.1 j hj hj81).1, ?_⟩
  intro hn
  by_cases hji : j < i
  · exact (he j hj hji).trans (hp.2.2.1 j hj hji).symm
  · by_cases hji2 : j = i
    · subst j
      apply UScalar.eq_of_val_eq
      have hv := hp.2.2.2.1
      omega
    · have hh := hp.2.2.2.2 j (by omega) hj81
      rw [hh] at hn ⊢
      exact (hx.2.2.1 j hj hj81).2 hn

theorem least_unique (g x y : List U8)
    (hx : completion_spec_old g x) (hy : completion_spec_old g y)
    (mx : ∀ i : ℤ, 0 ≤ i → i < 81 → ((g[i.toNat]!).val : ℤ) = 0 →
      ∀ d : ℤ, 1 ≤ d → d < ((x[i.toNat]!).val : ℤ) →
      ¬ (∃ h, prefixthen_spec_old g x i d h ∧ completion_pre_old h ∧ ∃ c, completion_spec_old h c))
    (my : ∀ i : ℤ, 0 ≤ i → i < 81 → ((g[i.toNat]!).val : ℤ) = 0 →
      ∀ d : ℤ, 1 ≤ d → d < ((y[i.toNat]!).val : ℤ) →
      ¬ (∃ h, prefixthen_spec_old g y i d h ∧ completion_pre_old h ∧ ∃ c, completion_spec_old h c)) :
    x = y := by
  have point : ∀ n : Nat, n < 81 → x[n]! = y[n]! := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      have hxn := hx.2.2.1 n (by omega) (by omega)
      have hyn := hy.2.2.1 n (by omega) (by omega)
      simp only [Int.toNat_natCast] at hxn hyn
      by_cases hg : ((g[n]!).val : ℤ) = 0
      · have hpref : ∀ j : ℤ, 0 ≤ j → j < (n : ℤ) → x[j.toNat]! = y[j.toNat]! := by
          intro j hj hjn
          exact ih j.toNat (by omega) (by omega)
        have notlt : ¬ ((x[n]!).val : ℤ) < ((y[n]!).val : ℤ) := by
          intro hlt
          have hno := my n (by omega) (by omega) (by simpa using hg) _ hxn.1.1 (by simpa using hlt)
          obtain ⟨h, hp⟩ := prefix_witness (g := g) (c := y) (i := n)
            (d := ((x[n]!).val : ℤ))
            (by have := hx.1; unfold completion_pre_old at this; omega)
            (by have := hy.2.1; omega) (by omega) (by omega) (by omega) (by omega)
          have hc := complete_prefix g y x h n hx (by simpa using hp) hpref
          exact hno ⟨h, hp, hc.1, x, hc⟩
        have notgt : ¬ ((y[n]!).val : ℤ) < ((x[n]!).val : ℤ) := by
          intro hlt
          have hno := mx n (by omega) (by omega) (by simpa using hg) _ hyn.1.1 (by simpa using hlt)
          obtain ⟨h, hp⟩ := prefix_witness (g := g) (c := x) (i := n)
            (d := ((y[n]!).val : ℤ))
            (by have := hy.1; unfold completion_pre_old at this; omega)
            (by have := hx.2.1; omega) (by omega) (by omega) (by omega) (by omega)
          have hc := complete_prefix g x y h n hy (by simpa using hp) (fun j hj hjn => (hpref j hj hjn).symm)
          exact hno ⟨h, hp, hc.1, y, hc⟩
        apply UScalar.eq_of_val_eq
        omega
      · exact (hxn.2 hg).trans (hyn.2 hg).symm
  apply List.ext_getElem
  · have := hx.2.1; have := hy.2.1; omega
  · intro i hi hj
    have hl := hx.2.1
    simpa [getElem!_pos, hi, hj] using point i (by omega)

theorem solve_old_unique (g : List U8) (a b : Option (List U8))
    (ha : solve_spec_old g a) (hb : solve_spec_old g b) : a = b := by
  by_cases hd : completion_pre_old g ∧ ∃ c, completion_spec_old g c
  · obtain ⟨ha1, ha2, ha3⟩ := ha.2.1 hd
    obtain ⟨hb1, hb2, hb3⟩ := hb.2.1 hd
    have he := least_unique g a.get! b.get! ha2 hb2 ha3 hb3
    cases a <;> cases b <;> simp_all
  · exact (ha.2.2 hd).trans (hb.2.2 hd).symm

theorem solve_old_ens_0 (g : List U8) (a : Option (List U8)) (h : solve_spec_old g a) :
    (a.isSome = true ↔ (completion_pre_old g ∧ ∃ (o0 : List U8), completion_spec_old g o0)) := by
  by_cases hd : completion_pre_old g ∧ ∃ c, completion_spec_old g c
  · exact ⟨fun _ => hd, fun _ => (h.2.1 hd).1⟩
  · have ha := h.2.2 hd
    simp [ha, hd]

theorem solve_old_ens_1 (g : List U8) (a : Option (List U8)) (h : solve_spec_old g a) :
    (a.isSome = true → completion_spec_old g a.get!) := by
  intro ha
  by_cases hd : completion_pre_old g ∧ ∃ c, completion_spec_old g c
  · exact (h.2.1 hd).2.1
  · have := h.2.2 hd
    simp_all

/-! ## solve: the obligations -/

theorem solve.unambiguous :
    ∀ (g : Aeneas.Std.Slice U8) («o₁» : Option (alloc.vec.Vec U8)) («o₂» : Option (alloc.vec.Vec U8)),
      solve_spec g «o₁» → solve_spec g «o₂» → o₁ = o₂ := by
  intro g a b ha hb
  rw [solve_spec_iff] at ha hb
  have := solve_old_unique _ _ _ ha hb
  exact Option.map_injective (fun v w h => vec_ext h) this

theorem solve.ens_0 :
    ∀ (g : Aeneas.Std.Slice U8) (a : Option (alloc.vec.Vec U8)),
      solve_spec g a → (∃ (q_6 : Bool), ok (decide (∃ v_, completion_spec g v_)) = ok q_6 ∧ (Sudoku.spec.djinn_leaf_solve_9 g a q_6) = ok true) := by
  intro g a h
  rw [solve_spec_iff] at h
  have he := solve_old_ens_0 _ _ h
  simp only [Option.isSome_map] at he
  refine ⟨_, rfl, ?_⟩
  simp only [djinn_leaves, bind_tc_ok, bind_ok, ok.injEq, decide_eq_true_eq]
  rw [completion_exists_iff, eq_decide_iff]
  exact he

theorem solve.ens_1 :
    ∀ (g : Aeneas.Std.Slice U8) (a : Option (alloc.vec.Vec U8)),
      solve_spec g a → (∃ (sel_completion : (Aeneas.Std.Slice U8) → Result (alloc.vec.Vec U8)), Djinn.Vocab.Selects (fun a_ v_ => completion_spec a_ v_) sel_completion ∧ (Sudoku.spec.djinn_leaf_solve_10 ⟨fun _ a0 => sel_completion (a0)⟩ () g a) = ok true) := by
  intro g a h
  rw [solve_spec_iff] at h
  have he := solve_old_ens_1 _ _ h
  cases a with
  | none =>
    simp [djinn_leaves]
    exact exists_selects _
  | some c =>
    simp only [Option.isSome_map, Option.isSome_some, Option.map_some, Option.get!_some, forall_const] at he
    simp only [djinn_leaves, bind_tc_eq, bind_ok_iff, bind_ok_iff', ok.injEq, exists_eq_left',
      decide_eq_true_eq, vec_deref_val, Option.isSome_some, ite_true]
    rw [exists_sel_call_iff]
    exact ⟨c, (completion_spec_iff g c).mpr he, rfl⟩

theorem solve.wf :
    ∀ (g : Aeneas.Std.Slice U8) (a : Option (alloc.vec.Vec U8)),
      solve_spec g a →
      (∀ q_0 : Bool, ok (decide (∃ v_, completion_spec g v_)) = ok q_0 → ∀ b_1 : Bool, (Sudoku.spec.djinn_leaf_solve_1 g a q_0) = ok b_1 → b_1 = true → (Sudoku.spec.djinn_leaf_solve_2 g a q_0) = ok true → ∀ sel_completion : (Aeneas.Std.Slice U8) → Result (alloc.vec.Vec U8), Djinn.Vocab.Selects (fun a_ v_ => completion_spec a_ v_) sel_completion → ∃ r_, (Sudoku.spec.djinn_leaf_solve_3 ⟨fun _ a0 => sel_completion (a0)⟩ () g a q_0) = ok r_) ∧
      (∀ q_0 : Bool, ok (decide (∃ v_, completion_spec g v_)) = ok q_0 → ∀ b_1 : Bool, (Sudoku.spec.djinn_leaf_solve_1 g a q_0) = ok b_1 → b_1 = true → (Sudoku.spec.djinn_leaf_solve_2 g a q_0) = ok true → (∃ (sel_completion : (Aeneas.Std.Slice U8) → Result (alloc.vec.Vec U8)), Djinn.Vocab.Selects (fun a_ v_ => completion_spec a_ v_) sel_completion ∧ (Sudoku.spec.djinn_leaf_solve_3 ⟨fun _ a0 => sel_completion (a0)⟩ () g a q_0) = ok true) → ∀ i : ℤ, (0 : ℤ) ≤ i → i < (81 : ℤ) → ∃ r_, (Sudoku.spec.djinn_leaf_solve_4 g a q_0 i) = ok r_) ∧
      (∀ q_0 : Bool, ok (decide (∃ v_, completion_spec g v_)) = ok q_0 → ∀ b_1 : Bool, (Sudoku.spec.djinn_leaf_solve_1 g a q_0) = ok b_1 → b_1 = true → (Sudoku.spec.djinn_leaf_solve_2 g a q_0) = ok true → (∃ (sel_completion : (Aeneas.Std.Slice U8) → Result (alloc.vec.Vec U8)), Djinn.Vocab.Selects (fun a_ v_ => completion_spec a_ v_) sel_completion ∧ (Sudoku.spec.djinn_leaf_solve_3 ⟨fun _ a0 => sel_completion (a0)⟩ () g a q_0) = ok true) → ∀ i : ℤ, (0 : ℤ) ≤ i → i < (81 : ℤ) → ∀ b_2 : Bool, (Sudoku.spec.djinn_leaf_solve_4 g a q_0 i) = ok b_2 → b_2 = true → ∃ r_, (Sudoku.spec.djinn_leaf_solve_5 g a q_0 i) = ok r_) ∧
      (∀ q_0 : Bool, ok (decide (∃ v_, completion_spec g v_)) = ok q_0 → ∀ b_1 : Bool, (Sudoku.spec.djinn_leaf_solve_1 g a q_0) = ok b_1 → b_1 = true → (Sudoku.spec.djinn_leaf_solve_2 g a q_0) = ok true → (∃ (sel_completion : (Aeneas.Std.Slice U8) → Result (alloc.vec.Vec U8)), Djinn.Vocab.Selects (fun a_ v_ => completion_spec a_ v_) sel_completion ∧ (Sudoku.spec.djinn_leaf_solve_3 ⟨fun _ a0 => sel_completion (a0)⟩ () g a q_0) = ok true) → ∀ i : ℤ, (0 : ℤ) ≤ i → i < (81 : ℤ) → ∀ b_2 : Bool, (Sudoku.spec.djinn_leaf_solve_4 g a q_0 i) = ok b_2 → b_2 = true → ∀ v_3 : ℤ, (Sudoku.spec.djinn_leaf_solve_5 g a q_0 i) = ok v_3 → ∀ d : ℤ, (1 : ℤ) ≤ d → d < v_3 → ∀ sel_prefixthen : (Aeneas.Std.Slice U8) × (Aeneas.Std.Slice U8) × ℤ × ℤ → Result (alloc.vec.Vec U8), Djinn.Vocab.Selects (fun a_ v_ => prefixthen_spec a_.1 a_.2.1 a_.2.2.1 a_.2.2.2 v_) sel_prefixthen → ∃ r_, (Sudoku.spec.djinn_leaf_solve_6 ⟨fun _ a0 a1 a2 a3 => sel_prefixthen (a0, a1, a2, a3)⟩ () g a q_0 i d) = ok r_) ∧
      (∀ q_0 : Bool, ok (decide (∃ v_, completion_spec g v_)) = ok q_0 → ∀ b_1 : Bool, (Sudoku.spec.djinn_leaf_solve_1 g a q_0) = ok b_1 → b_1 = false → ∃ r_, (Sudoku.spec.djinn_leaf_solve_8 g a q_0) = ok r_) ∧
      (∀ sel_completion : (Aeneas.Std.Slice U8) → Result (alloc.vec.Vec U8), Djinn.Vocab.Selects (fun a_ v_ => completion_spec a_ v_) sel_completion → ∃ r_, (Sudoku.spec.djinn_leaf_solve_10 ⟨fun _ a0 => sel_completion (a0)⟩ () g a) = ok r_) := by
  intro g a h
  have hg : g.val.length = 81 := by
    have := (solve_pre_iff g).mp h.1
    unfold solve_pre_old at this; omega
  have hold := (solve_spec_iff g a).mp h
  have hens0 := solve_old_ens_0 _ _ hold
  simp only [Option.isSome_map] at hens0
  have hens1 := solve_old_ens_1 _ _ hold
  simp only [Option.isSome_map] at hens1
  -- a `Some` answer is a completion
  have hsome : ∀ c, a = some c → completion_spec g c := by
    intro c hc
    subst hc
    simp only [Option.isSome_some, Option.map_some, Option.get!_some, forall_const] at hens1
    exact (completion_spec_iff g c).mpr hens1
  have hE : a.isSome = true → ∃ v_, completion_spec g v_ := by
    intro hs
    rw [completion_exists_iff]
    exact hens0.mp hs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q_0 _ b_1 hb1 hbt h2 sel hsel
    rw [leaf_solve_2_eq] at h2
    simp only [ok.injEq] at h2
    obtain ⟨v, hv⟩ := hsel.2 g (hE h2)
    cases a with
    | none => simp at h2
    | some c =>
      simp [djinn_leaves, bind_tc_eq, hv]
  · intro q_0 _ b_1 _ _ _ _ i hi hi81
    rw [leaf_solve_4_eq g a q_0 i hi (by omega)]
    exact ⟨_, rfl⟩
  · intro q_0 _ b_1 _ _ h2 _ i hi hi81 _ _ _
    rw [leaf_solve_2_eq] at h2
    simp only [ok.injEq] at h2
    cases a with
    | none => simp at h2
    | some c =>
      have hc : c.val.length = 81 := by
        have := ((completion_spec_iff g c).mp (hsome c rfl)).2.1
        omega
      rw [leaf_solve_5_eq g c q_0 i hi (by omega)]
      exact ⟨_, rfl⟩
  · intro q_0 _ b_1 _ _ h2 _ i hi hi81 _ _ _ v_3 hv3 d hd1 hdlt sel hsel
    rw [leaf_solve_2_eq] at h2
    simp only [ok.injEq] at h2
    cases a with
    | none => simp at h2
    | some c =>
      have hc : c.val.length = 81 := by
        have := ((completion_spec_iff g c).mp (hsome c rfl)).2.1
        omega
      rw [leaf_solve_5_eq g c q_0 i hi (by omega)] at hv3
      simp only [ok.injEq] at hv3
      subst hv3
      have h255 : ((c.val[i.toNat]!).val : ℤ) ≤ 255 := by
        have := (c.val[i.toNat]!).hmax
        scalar_tac
      obtain ⟨v1, hv1⟩ := hsel.2 (g, alloc.vec.Vec.deref c, i, d)
        (prefixthen_exists g (alloc.vec.Vec.deref c) i d hg (by simpa using hc) hi hi81 (by omega) (by omega))
      simp [djinn_leaves, bind_tc_eq, hv1]
  · intro q_0 _ b_1 _ _
    rw [leaf_solve_8_eq]
    exact ⟨_, rfl⟩
  · intro sel hsel
    cases a with
    | none => simp [djinn_leaves]
    | some c =>
      obtain ⟨v, hv⟩ := hsel.2 g (hE rfl)
      simp [djinn_leaves, bind_tc_eq, hv]

/-! ## digitof -/

theorem digitof_old_unique (ch x y : U8) (hx : digitof_spec_old ch x) (hy : digitof_spec_old ch y) : x = y := by
  apply UScalar.eq_of_val_eq
  have := hx.2.trans hy.2.symm
  omega

theorem digitof.unambiguous :
    ∀ (ch : U8) («o₁» : U8) («o₂» : U8),
      digitof_spec ch «o₁» → digitof_spec ch «o₂» → o₁ = o₂ := by
  intro ch x y hx hy
  rw [digitof_spec_iff] at hx hy
  exact digitof_old_unique ch x y hx hy

theorem leaf_digitof_1_iff (ch d : U8) :
    Sudoku.spec.djinn_leaf_digitof_1 ch d = ok true ↔ (0 ≤ (d.val : ℤ) ∧ (d.val : ℤ) ≤ 9) := by
  simp [djinn_leaves]

theorem digitof.ens_0 :
    ∀ (ch : U8) (d : U8),
      digitof_spec ch d → (Sudoku.spec.djinn_leaf_digitof_1 ch d) = ok true := by
  intro ch d h
  rw [digitof_spec_iff] at h
  rw [leaf_digitof_1_iff]
  have he := h.2
  split_ifs at he <;> omega

/-! ## parsepuzzle -/

theorem parsepuzzle_old_unique (s x y : List U8)
    (hx : parsepuzzle_spec_old s x) (hy : parsepuzzle_spec_old s y) : x = y := by
  apply List.ext_getElem
  · have := hx.2.1; have := hy.2.1; omega
  · intro i hi hj
    have hxlen := hx.2.1
    have hi81 : (i : ℤ) < 81 := by omega
    have he := digitof_old_unique _ _ _ (hx.2.2 i (by omega) hi81) (hy.2.2 i (by omega) hi81)
    simpa [getElem!_pos, hi, hj] using he

theorem parsepuzzle.unambiguous :
    ∀ (s : Aeneas.Std.Slice U8) («o₁» : alloc.vec.Vec U8) («o₂» : alloc.vec.Vec U8),
      parsepuzzle_spec s «o₁» → parsepuzzle_spec s «o₂» → o₁ = o₂ := by
  intro s x y hx hy
  rw [parsepuzzle_spec_iff] at hx hy
  exact vec_ext (parsepuzzle_old_unique _ _ _ hx hy)

theorem leaf_parsepuzzle_3_iff (s g : Aeneas.Std.Slice U8) :
    Sudoku.spec.djinn_leaf_parsepuzzle_3 s g = ok true ↔ (g.val.length : ℤ) = 81 := by
  simp [djinn_leaves]

theorem parsepuzzle.ens_0 :
    ∀ (s : Aeneas.Std.Slice U8) (g : alloc.vec.Vec U8),
      parsepuzzle_spec s g → (Sudoku.spec.djinn_leaf_parsepuzzle_3 s (alloc.vec.Vec.deref g)) = ok true := by
  intro s g h
  rw [leaf_parsepuzzle_3_iff]
  exact (leaf_parsepuzzle_1_iff s _).mp h.2.1

/-! ## digitchar -/

theorem digitchar_old_unique (d x y : U8) (hx : digitchar_spec_old d x) (hy : digitchar_spec_old d y) : x = y := by
  apply UScalar.eq_of_val_eq
  have := hx.2.trans hy.2.symm
  omega

theorem digitchar.unambiguous :
    ∀ (d : U8) («o₁» : U8) («o₂» : U8),
      digitchar_spec d «o₁» → digitchar_spec d «o₂» → o₁ = o₂ := by
  intro d x y hx hy
  rw [digitchar_spec_iff] at hx hy
  exact digitchar_old_unique d x y hx hy

/-! ## showgrid -/

theorem showgrid_old_unique (c x y : List U8)
    (hx : showgrid_spec_old c x) (hy : showgrid_spec_old c y) : x = y := by
  apply List.ext_getElem
  · have := hx.2.1; have := hy.2.1; omega
  · intro i hi hj
    have hxlen := hx.2.1
    by_cases hic : i < c.length
    · have he := digitchar_old_unique _ _ _ (hx.2.2.1 i (by omega) (by omega)) (hy.2.2.1 i (by omega) (by omega))
      simpa [getElem!_pos, hi, hj] using he
    · have hie : i = c.length := by omega
      subst hie
      apply UScalar.eq_of_val_eq
      have h1 := hx.2.2.2; have h2 := hy.2.2.2
      rw [getElem!_pos x c.length hi] at h1
      rw [getElem!_pos y c.length hj] at h2
      omega

theorem showgrid.unambiguous :
    ∀ (c : Aeneas.Std.Slice U8) («o₁» : alloc.vec.Vec U8) («o₂» : alloc.vec.Vec U8),
      showgrid_spec c «o₁» → showgrid_spec c «o₂» → o₁ = o₂ := by
  intro c x y hx hy
  rw [showgrid_spec_iff] at hx hy
  exact vec_ext (showgrid_old_unique _ _ _ hx hy)

theorem leaf_showgrid_5_iff (c s : Aeneas.Std.Slice U8) :
    Sudoku.spec.djinn_leaf_showgrid_5 c s = ok true ↔ (s.val.length : ℤ) = ((c.val.length : ℤ) + 1) := by
  simp [djinn_leaves]

theorem showgrid.ens_0 :
    ∀ (c : Aeneas.Std.Slice U8) (s : alloc.vec.Vec U8),
      showgrid_spec c s → (Sudoku.spec.djinn_leaf_showgrid_5 c (alloc.vec.Vec.deref s)) = ok true := by
  intro c s h
  rw [leaf_showgrid_5_iff]
  exact (leaf_showgrid_1_iff c _).mp h.2.1

/-! ## nosolutiontext -/

theorem nosolutiontext.wf :
    ∀  (s : alloc.vec.Vec U8),
      nosolutiontext_spec  s →
      ((Sudoku.spec.djinn_leaf_nosolutiontext_0 (alloc.vec.Vec.deref s)) = ok true → ∃ r_, (Sudoku.spec.djinn_leaf_nosolutiontext_1 (alloc.vec.Vec.deref s)) = ok r_) ∧
      ((Sudoku.spec.djinn_leaf_nosolutiontext_0 (alloc.vec.Vec.deref s)) = ok true → (Sudoku.spec.djinn_leaf_nosolutiontext_1 (alloc.vec.Vec.deref s)) = ok true → ∃ r_, (Sudoku.spec.djinn_leaf_nosolutiontext_2 (alloc.vec.Vec.deref s)) = ok r_) ∧
      ((Sudoku.spec.djinn_leaf_nosolutiontext_0 (alloc.vec.Vec.deref s)) = ok true → (Sudoku.spec.djinn_leaf_nosolutiontext_1 (alloc.vec.Vec.deref s)) = ok true → (Sudoku.spec.djinn_leaf_nosolutiontext_2 (alloc.vec.Vec.deref s)) = ok true → ∃ r_, (Sudoku.spec.djinn_leaf_nosolutiontext_3 (alloc.vec.Vec.deref s)) = ok r_) ∧
      ((Sudoku.spec.djinn_leaf_nosolutiontext_0 (alloc.vec.Vec.deref s)) = ok true → (Sudoku.spec.djinn_leaf_nosolutiontext_1 (alloc.vec.Vec.deref s)) = ok true → (Sudoku.spec.djinn_leaf_nosolutiontext_2 (alloc.vec.Vec.deref s)) = ok true → (Sudoku.spec.djinn_leaf_nosolutiontext_3 (alloc.vec.Vec.deref s)) = ok true → ∃ r_, (Sudoku.spec.djinn_leaf_nosolutiontext_4 (alloc.vec.Vec.deref s)) = ok r_) ∧
      ((Sudoku.spec.djinn_leaf_nosolutiontext_0 (alloc.vec.Vec.deref s)) = ok true → (Sudoku.spec.djinn_leaf_nosolutiontext_1 (alloc.vec.Vec.deref s)) = ok true → (Sudoku.spec.djinn_leaf_nosolutiontext_2 (alloc.vec.Vec.deref s)) = ok true → (Sudoku.spec.djinn_leaf_nosolutiontext_3 (alloc.vec.Vec.deref s)) = ok true → (Sudoku.spec.djinn_leaf_nosolutiontext_4 (alloc.vec.Vec.deref s)) = ok true → ∃ r_, (Sudoku.spec.djinn_leaf_nosolutiontext_5 (alloc.vec.Vec.deref s)) = ok r_) ∧
      ((Sudoku.spec.djinn_leaf_nosolutiontext_0 (alloc.vec.Vec.deref s)) = ok true → (Sudoku.spec.djinn_leaf_nosolutiontext_1 (alloc.vec.Vec.deref s)) = ok true → (Sudoku.spec.djinn_leaf_nosolutiontext_2 (alloc.vec.Vec.deref s)) = ok true → (Sudoku.spec.djinn_leaf_nosolutiontext_3 (alloc.vec.Vec.deref s)) = ok true → (Sudoku.spec.djinn_leaf_nosolutiontext_4 (alloc.vec.Vec.deref s)) = ok true → (Sudoku.spec.djinn_leaf_nosolutiontext_5 (alloc.vec.Vec.deref s)) = ok true → ∃ r_, (Sudoku.spec.djinn_leaf_nosolutiontext_6 (alloc.vec.Vec.deref s)) = ok r_) ∧
      ((Sudoku.spec.djinn_leaf_nosolutiontext_0 (alloc.vec.Vec.deref s)) = ok true → (Sudoku.spec.djinn_leaf_nosolutiontext_1 (alloc.vec.Vec.deref s)) = ok true → (Sudoku.spec.djinn_leaf_nosolutiontext_2 (alloc.vec.Vec.deref s)) = ok true → (Sudoku.spec.djinn_leaf_nosolutiontext_3 (alloc.vec.Vec.deref s)) = ok true → (Sudoku.spec.djinn_leaf_nosolutiontext_4 (alloc.vec.Vec.deref s)) = ok true → (Sudoku.spec.djinn_leaf_nosolutiontext_5 (alloc.vec.Vec.deref s)) = ok true → (Sudoku.spec.djinn_leaf_nosolutiontext_6 (alloc.vec.Vec.deref s)) = ok true → ∃ r_, (Sudoku.spec.djinn_leaf_nosolutiontext_7 (alloc.vec.Vec.deref s)) = ok r_) ∧
      ((Sudoku.spec.djinn_leaf_nosolutiontext_0 (alloc.vec.Vec.deref s)) = ok true → (Sudoku.spec.djinn_leaf_nosolutiontext_1 (alloc.vec.Vec.deref s)) = ok true → (Sudoku.spec.djinn_leaf_nosolutiontext_2 (alloc.vec.Vec.deref s)) = ok true → (Sudoku.spec.djinn_leaf_nosolutiontext_3 (alloc.vec.Vec.deref s)) = ok true → (Sudoku.spec.djinn_leaf_nosolutiontext_4 (alloc.vec.Vec.deref s)) = ok true → (Sudoku.spec.djinn_leaf_nosolutiontext_5 (alloc.vec.Vec.deref s)) = ok true → (Sudoku.spec.djinn_leaf_nosolutiontext_6 (alloc.vec.Vec.deref s)) = ok true → (Sudoku.spec.djinn_leaf_nosolutiontext_7 (alloc.vec.Vec.deref s)) = ok true → ∃ r_, (Sudoku.spec.djinn_leaf_nosolutiontext_8 (alloc.vec.Vec.deref s)) = ok r_) ∧
      ((Sudoku.spec.djinn_leaf_nosolutiontext_0 (alloc.vec.Vec.deref s)) = ok true → (Sudoku.spec.djinn_leaf_nosolutiontext_1 (alloc.vec.Vec.deref s)) = ok true → (Sudoku.spec.djinn_leaf_nosolutiontext_2 (alloc.vec.Vec.deref s)) = ok true → (Sudoku.spec.djinn_leaf_nosolutiontext_3 (alloc.vec.Vec.deref s)) = ok true → (Sudoku.spec.djinn_leaf_nosolutiontext_4 (alloc.vec.Vec.deref s)) = ok true → (Sudoku.spec.djinn_leaf_nosolutiontext_5 (alloc.vec.Vec.deref s)) = ok true → (Sudoku.spec.djinn_leaf_nosolutiontext_6 (alloc.vec.Vec.deref s)) = ok true → (Sudoku.spec.djinn_leaf_nosolutiontext_7 (alloc.vec.Vec.deref s)) = ok true → (Sudoku.spec.djinn_leaf_nosolutiontext_8 (alloc.vec.Vec.deref s)) = ok true → ∃ r_, (Sudoku.spec.djinn_leaf_nosolutiontext_9 (alloc.vec.Vec.deref s)) = ok r_) ∧
      ((Sudoku.spec.djinn_leaf_nosolutiontext_0 (alloc.vec.Vec.deref s)) = ok true → (Sudoku.spec.djinn_leaf_nosolutiontext_1 (alloc.vec.Vec.deref s)) = ok true → (Sudoku.spec.djinn_leaf_nosolutiontext_2 (alloc.vec.Vec.deref s)) = ok true → (Sudoku.spec.djinn_leaf_nosolutiontext_3 (alloc.vec.Vec.deref s)) = ok true → (Sudoku.spec.djinn_leaf_nosolutiontext_4 (alloc.vec.Vec.deref s)) = ok true → (Sudoku.spec.djinn_leaf_nosolutiontext_5 (alloc.vec.Vec.deref s)) = ok true → (Sudoku.spec.djinn_leaf_nosolutiontext_6 (alloc.vec.Vec.deref s)) = ok true → (Sudoku.spec.djinn_leaf_nosolutiontext_7 (alloc.vec.Vec.deref s)) = ok true → (Sudoku.spec.djinn_leaf_nosolutiontext_8 (alloc.vec.Vec.deref s)) = ok true → (Sudoku.spec.djinn_leaf_nosolutiontext_9 (alloc.vec.Vec.deref s)) = ok true → ∃ r_, (Sudoku.spec.djinn_leaf_nosolutiontext_10 (alloc.vec.Vec.deref s)) = ok r_) ∧
      ((Sudoku.spec.djinn_leaf_nosolutiontext_0 (alloc.vec.Vec.deref s)) = ok true → (Sudoku.spec.djinn_leaf_nosolutiontext_1 (alloc.vec.Vec.deref s)) = ok true → (Sudoku.spec.djinn_leaf_nosolutiontext_2 (alloc.vec.Vec.deref s)) = ok true → (Sudoku.spec.djinn_leaf_nosolutiontext_3 (alloc.vec.Vec.deref s)) = ok true → (Sudoku.spec.djinn_leaf_nosolutiontext_4 (alloc.vec.Vec.deref s)) = ok true → (Sudoku.spec.djinn_leaf_nosolutiontext_5 (alloc.vec.Vec.deref s)) = ok true → (Sudoku.spec.djinn_leaf_nosolutiontext_6 (alloc.vec.Vec.deref s)) = ok true → (Sudoku.spec.djinn_leaf_nosolutiontext_7 (alloc.vec.Vec.deref s)) = ok true → (Sudoku.spec.djinn_leaf_nosolutiontext_8 (alloc.vec.Vec.deref s)) = ok true → (Sudoku.spec.djinn_leaf_nosolutiontext_9 (alloc.vec.Vec.deref s)) = ok true → (Sudoku.spec.djinn_leaf_nosolutiontext_10 (alloc.vec.Vec.deref s)) = ok true → ∃ r_, (Sudoku.spec.djinn_leaf_nosolutiontext_11 (alloc.vec.Vec.deref s)) = ok r_) ∧
      ((Sudoku.spec.djinn_leaf_nosolutiontext_0 (alloc.vec.Vec.deref s)) = ok true → (Sudoku.spec.djinn_leaf_nosolutiontext_1 (alloc.vec.Vec.deref s)) = ok true → (Sudoku.spec.djinn_leaf_nosolutiontext_2 (alloc.vec.Vec.deref s)) = ok true → (Sudoku.spec.djinn_leaf_nosolutiontext_3 (alloc.vec.Vec.deref s)) = ok true → (Sudoku.spec.djinn_leaf_nosolutiontext_4 (alloc.vec.Vec.deref s)) = ok true → (Sudoku.spec.djinn_leaf_nosolutiontext_5 (alloc.vec.Vec.deref s)) = ok true → (Sudoku.spec.djinn_leaf_nosolutiontext_6 (alloc.vec.Vec.deref s)) = ok true → (Sudoku.spec.djinn_leaf_nosolutiontext_7 (alloc.vec.Vec.deref s)) = ok true → (Sudoku.spec.djinn_leaf_nosolutiontext_8 (alloc.vec.Vec.deref s)) = ok true → (Sudoku.spec.djinn_leaf_nosolutiontext_9 (alloc.vec.Vec.deref s)) = ok true → (Sudoku.spec.djinn_leaf_nosolutiontext_10 (alloc.vec.Vec.deref s)) = ok true → (Sudoku.spec.djinn_leaf_nosolutiontext_11 (alloc.vec.Vec.deref s)) = ok true → ∃ r_, (Sudoku.spec.djinn_leaf_nosolutiontext_12 (alloc.vec.Vec.deref s)) = ok r_) := by
  intro s h
  have hl : s.val.length = 12 := by
    have := (leaf_nosolutiontext_0_iff _).mp h.2.1
    simp at this; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp [djinn_leaves, hl]

theorem nosolutiontext.exists :
    nosolutiontext_pre  → ∃ s, nosolutiontext_spec  s := by
  intro _
  obtain ⟨v, hv⟩ := exists_vec_of_list
    [110#u8, 111#u8, 32#u8, 115#u8, 111#u8, 108#u8, 117#u8, 116#u8, 105#u8, 111#u8, 110#u8, 10#u8]
    (small_le_usize_max _ (by simp))
  refine ⟨v, ?_⟩
  rw [nosolutiontext_spec_iff, hv]
  norm_num [nosolutiontext_spec_old]

theorem nosolutiontext_old_unique (x y : List U8)
    (hx : nosolutiontext_spec_old x) (hy : nosolutiontext_spec_old y) : x = y := by
  apply List.ext_getElem
  · have := hx.2.1; have := hy.2.1; omega
  · intro i hi hj
    have hl := hx.2.1
    have hib : i < 12 := by omega
    apply UScalar.eq_of_val_eq
    unfold nosolutiontext_spec_old at hx hy
    have cases_i : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
    rcases cases_i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all [getElem!_pos] <;> omega

/-! ## showanswer -/

theorem showanswer.unambiguous :
    ∀ (a : Option (alloc.vec.Vec U8)) («o₁» : alloc.vec.Vec U8) («o₂» : alloc.vec.Vec U8),
      showanswer_spec a «o₁» → showanswer_spec a «o₂» → o₁ = o₂ := by
  intro a x y hx hy
  rw [showanswer_spec_iff] at hx hy
  apply vec_ext
  cases a with
  | none => exact nosolutiontext_old_unique _ _ hx.2 hy.2
  | some c => exact showgrid_old_unique _ _ _ hx.2 hy.2

/-! ## The implementation: digitof, digitchar -/

@[step] theorem digitof_code (ch : U8) :
    Sudoku.solution.digitof ch ⦃ d => digitof_spec ch d ⦄ := by
  unfold Sudoku.solution.digitof
  step* <;> simp_all [digitof_spec_iff, digitof_spec_old]

@[step] theorem digitchar_code (d : U8) :
    Sudoku.solution.digitchar d ⦃ ch => digitchar_spec d ch ⦄ := by
  unfold Sudoku.solution.digitchar
  step* <;> simp_all [digitchar_spec_iff, digitchar_spec_old]

theorem digitof.impl_correct :
    ∀ (ch : U8), digitof_pre ch →
      Sudoku.spec.digitof ch ⦃ d => digitof_spec ch d ⦄ := by
  intro ch _; exact digitof_code ch

theorem digitchar.impl_correct :
    ∀ (d : U8), digitchar_pre d →
      Sudoku.spec.digitchar d ⦃ ch => digitchar_spec d ch ⦄ := by
  intro d _; exact digitchar_code d

theorem digitof_exists (ch : U8) : ∃ d, digitof_spec ch d := by
  have h := digitof_code ch
  rw [Aeneas.Std.WP.spec_equiv_exists] at h
  obtain ⟨d, _, hd⟩ := h
  exact ⟨d, hd⟩

theorem digitchar_exists (d : U8) : ∃ ch, digitchar_spec d ch := by
  have h := digitchar_code d
  rw [Aeneas.Std.WP.spec_equiv_exists] at h
  obtain ⟨ch, _, hc⟩ := h
  exact ⟨ch, hc⟩

/-! ## parsepuzzle, showgrid: the remaining spec obligations -/

theorem parsepuzzle.wf :
    ∀ (s : Aeneas.Std.Slice U8) (g : alloc.vec.Vec U8),
      parsepuzzle_spec s g →
      (Sudoku.spec.djinn_leaf_parsepuzzle_1 s (alloc.vec.Vec.deref g)) = ok true → ∀ i : ℤ, (0 : ℤ) ≤ i → i < (81 : ℤ) → ∀ sel_digitof : U8 → Result U8, Djinn.Vocab.Selects (fun a_ v_ => digitof_spec a_ v_) sel_digitof → ∃ r_, (Sudoku.spec.djinn_leaf_parsepuzzle_2 ⟨fun _ a0 => sel_digitof (a0)⟩ () s (alloc.vec.Vec.deref g) i) = ok r_ := by
  intro s g h _ i hi hi81 sel hsel
  have hs : s.val.length = 81 := by
    have := (parsepuzzle_pre_iff s).mp h.1
    unfold parsepuzzle_pre_old at this; omega
  have hg : g.val.length = 81 := by
    have := (leaf_parsepuzzle_1_iff s _).mp h.2.1
    simp at this; omega
  have hsi : i.toNat < s.val.length := by omega
  have hgi : i.toNat < g.val.length := by omega
  obtain ⟨v, hv⟩ := hsel.2 (s.val[i.toNat]'hsi) (digitof_exists _)
  simp [djinn_leaves, bind_tc_eq, hi, hsi, hgi, hv]

theorem showgrid.wf :
    ∀ (c : Aeneas.Std.Slice U8) (s : alloc.vec.Vec U8),
      showgrid_spec c s →
      ((Sudoku.spec.djinn_leaf_showgrid_1 c (alloc.vec.Vec.deref s)) = ok true → ∀ v_0 : ℤ, (Sudoku.spec.djinn_leaf_showgrid_2 c (alloc.vec.Vec.deref s)) = ok v_0 → ∀ i : ℤ, (0 : ℤ) ≤ i → i < v_0 → ∀ sel_digitchar : U8 → Result U8, Djinn.Vocab.Selects (fun a_ v_ => digitchar_spec a_ v_) sel_digitchar → ∃ r_, (Sudoku.spec.djinn_leaf_showgrid_3 ⟨fun _ a0 => sel_digitchar (a0)⟩ () c (alloc.vec.Vec.deref s) i) = ok r_) ∧
      ((Sudoku.spec.djinn_leaf_showgrid_1 c (alloc.vec.Vec.deref s)) = ok true → (∃ (v_0 : ℤ), (Sudoku.spec.djinn_leaf_showgrid_2 c (alloc.vec.Vec.deref s)) = ok v_0 ∧ (∀ i : ℤ, (0 : ℤ) ≤ i → i < v_0 → (∃ (sel_digitchar : U8 → Result U8), Djinn.Vocab.Selects (fun a_ v_ => digitchar_spec a_ v_) sel_digitchar ∧ (Sudoku.spec.djinn_leaf_showgrid_3 ⟨fun _ a0 => sel_digitchar (a0)⟩ () c (alloc.vec.Vec.deref s) i) = ok true))) → ∃ r_, (Sudoku.spec.djinn_leaf_showgrid_4 c (alloc.vec.Vec.deref s)) = ok r_) := by
  intro c s h
  have hs : s.val.length = c.val.length + 1 := by
    have := (leaf_showgrid_1_iff c _).mp h.2.1
    simp at this; omega
  constructor
  · intro _ v_0 hv i hi hiv sel hsel
    rw [leaf_showgrid_2_eq] at hv
    simp only [ok.injEq] at hv
    subst hv
    have hci : i.toNat < c.val.length := by omega
    have hsi : i.toNat < s.val.length := by omega
    obtain ⟨v, hv⟩ := hsel.2 (c.val[i.toNat]'hci) (digitchar_exists _)
    simp [djinn_leaves, bind_tc_eq, hi, hci, hsi, hv]
  · intro _ _
    rw [leaf_showgrid_4_eq c _ (by simp; omega)]
    exact ⟨_, rfl⟩

/-! ## The implementation: parsepuzzle, showgrid, showanswer -/

def MapInv (f : U8 → U8 → Prop) (s out : List U8) (i : Nat) : Prop :=
  out.length = i ∧ i ≤ s.length ∧ ∀ j : Nat, j < i → f s[j]! out[j]!

theorem map_push (f : U8 → U8 → Prop) (s out : List U8) (i : Nat) (x : U8)
    (h : MapInv f s out i) (hi : i < s.length) (hx : f s[i]! x) :
    MapInv f s (out ++ [x]) (i + 1) := by
  refine ⟨by simp [h.1], by omega, ?_⟩
  intro j hj
  by_cases he : j = i
  · subst j
    simpa [← h.1] using hx
  · have hji : j < i := by omega
    have hjout : j < out.length := by have := h.1; omega
    have hjnew : j < (out ++ [x]).length := by simp; omega
    simpa only [List.getElem!_append_left out [x] j hjout] using h.2.2 j hji

theorem parsepuzzle_body (s : Aeneas.Std.Slice U8) (out : alloc.vec.Vec U8) (i : Usize)
    (hs : s.val.length = 81) (h : MapInv digitof_spec s.val out.val i.val) :
    Sudoku.solution.parsepuzzle_loop.body s out i ⦃ r =>
      match r with
      | .done out1 => MapInv digitof_spec s.val out1.val 81
      | .cont st => MapInv digitof_spec s.val st.1.val st.2.val ∧ 81 - st.2.val < 81 - i.val ⦄ := by
  have hi : i.val ≤ 81 := by have := h.2.1; omega
  have hl : out.val.length = i.val := h.1
  unfold Sudoku.solution.parsepuzzle_loop.body
  dsimp only
  split
  · rename_i hlt
    step as ⟨x, hx⟩
    step as ⟨d, hd⟩
    step as ⟨out1, hout⟩
    step as ⟨i1, hi1⟩
    have hir : i.val < s.val.length := by scalar_tac
    have hx1 : digitof_spec s.val[i.val]! d := by simpa [hx, getElem!_pos, hir] using hd
    have hm := map_push digitof_spec s.val out.val i.val d h hir hx1
    constructor
    · simpa [hout, hi1] using hm
    · omega
  · rename_i hge
    have hie : i.val = 81 := by scalar_tac
    simpa [hie] using h

@[step] theorem parsepuzzle_loop_code (s : Aeneas.Std.Slice U8) (out : alloc.vec.Vec U8) (i : Usize)
    (hs : s.val.length = 81) (h : MapInv digitof_spec s.val out.val i.val) :
    Sudoku.solution.parsepuzzle_loop s out i ⦃ out1 => MapInv digitof_spec s.val out1.val 81 ⦄ := by
  unfold Sudoku.solution.parsepuzzle_loop
  apply loop.spec_decr_nat (fun st => 81 - st.2.val)
    (fun st => MapInv digitof_spec s.val st.1.val st.2.val)
  · rintro ⟨out1, i1⟩ hinv
    apply Aeneas.Std.WP.spec_mono (parsepuzzle_body s out1 i1 hs hinv)
    intro r hr; cases r <;> exact hr
  · exact h

theorem showgrid_body (s : Aeneas.Std.Slice U8) (out : alloc.vec.Vec U8) (i : Usize)
    (hs : s.val.length = 81) (h : MapInv digitchar_spec s.val out.val i.val) :
    Sudoku.solution.showgrid_loop.body s out i ⦃ r =>
      match r with
      | .done out1 => MapInv digitchar_spec s.val out1.val 81
      | .cont st => MapInv digitchar_spec s.val st.1.val st.2.val ∧ 81 - st.2.val < 81 - i.val ⦄ := by
  have hi : i.val ≤ 81 := by have := h.2.1; omega
  have hl : out.val.length = i.val := h.1
  unfold Sudoku.solution.showgrid_loop.body
  dsimp only
  split
  · rename_i hlt
    step as ⟨x, hx⟩
    step as ⟨d, hd⟩
    step as ⟨out1, hout⟩
    step as ⟨i1, hi1⟩
    have hir : i.val < s.val.length := by scalar_tac
    have hx1 : digitchar_spec s.val[i.val]! d := by simpa [hx, getElem!_pos, hir] using hd
    have hm := map_push digitchar_spec s.val out.val i.val d h hir hx1
    constructor
    · simpa [hout, hi1] using hm
    · omega
  · rename_i hge
    have hie : i.val = 81 := by scalar_tac
    simpa [hie] using h

@[step] theorem showgrid_loop_code (s : Aeneas.Std.Slice U8) (out : alloc.vec.Vec U8) (i : Usize)
    (hs : s.val.length = 81) (h : MapInv digitchar_spec s.val out.val i.val) :
    Sudoku.solution.showgrid_loop s out i ⦃ out1 => MapInv digitchar_spec s.val out1.val 81 ⦄ := by
  unfold Sudoku.solution.showgrid_loop
  apply loop.spec_decr_nat (fun st => 81 - st.2.val)
    (fun st => MapInv digitchar_spec s.val st.1.val st.2.val)
  · rintro ⟨out1, i1⟩ hinv
    apply Aeneas.Std.WP.spec_mono (showgrid_body s out1 i1 hs hinv)
    intro r hr; cases r <;> exact hr
  · exact h

theorem parsepuzzle.impl_correct :
    ∀ (s : Aeneas.Std.Slice U8), parsepuzzle_pre s →
      Sudoku.spec.parsepuzzle s ⦃ g => parsepuzzle_spec s g ⦄ := by
  intro s hs
  have hs' := (parsepuzzle_pre_iff s).mp hs
  have hlen : s.val.length = 81 := by unfold parsepuzzle_pre_old at hs'; omega
  unfold Sudoku.spec.parsepuzzle Sudoku.solution.parsepuzzle
  have hi : MapInv digitof_spec s.val (alloc.vec.Vec.new U8).val (0#usize).val := by
    simp [MapInv]
  step as ⟨out, hout⟩
  rw [parsepuzzle_spec_iff]
  refine ⟨hs', by exact_mod_cast hout.1, ?_⟩
  intro i hi hi81
  exact (digitof_spec_iff _ _).mp (hout.2.2 i.toNat (by omega))

@[step] theorem showgrid_code (c : Aeneas.Std.Slice U8) (hc : showgrid_pre c) :
    Sudoku.solution.showgrid c ⦃ s => showgrid_spec c s ⦄ := by
  have hc' := (showgrid_pre_iff c).mp hc
  have hlen : c.val.length = 81 := by unfold showgrid_pre_old at hc'; omega
  have hi : MapInv digitchar_spec c.val (alloc.vec.Vec.new U8).val (0#usize).val := by
    simp [MapInv]
  unfold Sudoku.solution.showgrid
  step as ⟨out, hout⟩
  step as ⟨out1, hout1⟩
  have hl := hout.1
  rw [showgrid_spec_iff]
  refine ⟨hc', ?_, ?_, ?_⟩
  · simp [hout1, hl, hlen]
  · intro i hi hi81
    have hj : i.toNat < out.val.length := by omega
    rw [hout1, List.getElem!_append_left _ _ _ hj]
    exact (digitchar_spec_iff _ _).mp (hout.2.2 i.toNat (by omega))
  · simp [hout1, hlen, ← hl]

theorem showgrid.impl_correct :
    ∀ (c : Aeneas.Std.Slice U8), showgrid_pre c →
      Sudoku.spec.showgrid c ⦃ s => showgrid_spec c s ⦄ := by
  intro c hc; exact showgrid_code c hc

theorem showanswer.wf :
    ∀ (a : Option (alloc.vec.Vec U8)) (s : alloc.vec.Vec U8),
      showanswer_spec a s →
      (∃ r_, (Sudoku.spec.djinn_leaf_showanswer_0 a) = ok r_) ∧
      (∀ b_0 : Bool, (Sudoku.spec.djinn_leaf_showanswer_1 a (alloc.vec.Vec.deref s)) = ok b_0 → b_0 = true → ∀ sel_showgrid : (Aeneas.Std.Slice U8) → Result (alloc.vec.Vec U8), Djinn.Vocab.Selects (fun a_ v_ => showgrid_spec a_ v_) sel_showgrid → ∃ r_, (Sudoku.spec.djinn_leaf_showanswer_2 ⟨fun _ a0 => sel_showgrid (a0)⟩ () a (alloc.vec.Vec.deref s)) = ok r_) ∧
      (∀ b_0 : Bool, (Sudoku.spec.djinn_leaf_showanswer_1 a (alloc.vec.Vec.deref s)) = ok b_0 → b_0 = false → ∀ sel_nosolutiontext : _root_.Unit → Result (alloc.vec.Vec U8), Djinn.Vocab.Selects (fun (_ : _root_.Unit) v_ => nosolutiontext_spec  v_) sel_nosolutiontext → ∃ r_, (Sudoku.spec.djinn_leaf_showanswer_3 ⟨fun _ => sel_nosolutiontext ()⟩ () a (alloc.vec.Vec.deref s)) = ok r_) := by
  intro a s h
  refine ⟨?_, ?_, ?_⟩
  · cases a <;> simp [djinn_leaves]
  · intro b_0 hb hbt sel hsel
    cases a with
    | none => simp [djinn_leaves] at hb; simp_all
    | some c =>
      have hc : showgrid_pre (alloc.vec.Vec.deref c) := by
        have := (showanswer_pre_iff _).mp h.1
        simp only [showanswer_pre_old] at this
        rw [showgrid_pre_iff]
        simpa [showgrid_pre_old] using this
      obtain ⟨v, hv⟩ := hsel.2 (alloc.vec.Vec.deref c) (by
        have hh := showgrid_code (alloc.vec.Vec.deref c) hc
        rw [Aeneas.Std.WP.spec_equiv_exists] at hh
        obtain ⟨v, _, hv⟩ := hh
        exact ⟨v, hv⟩)
      simp [djinn_leaves, bind_tc_eq, hv]
  · intro b_0 hb hbf sel hsel
    obtain ⟨v, hv⟩ := hsel.2 () (nosolutiontext.exists trivial)
    simp [djinn_leaves, bind_tc_eq, hv]

theorem showanswer.impl_correct :
    ∀ (a : Option (alloc.vec.Vec U8)), showanswer_pre a →
      Sudoku.spec.showanswer a ⦃ s => showanswer_spec a s ⦄ := by
  intro a ha
  have ha' := (showanswer_pre_iff a).mp ha
  unfold Sudoku.spec.showanswer Sudoku.solution.showanswer
  cases a with
  | none =>
    step* <;> (try rw [showanswer_spec_iff]) <;> simp_all [showanswer_spec_old, nosolutiontext_spec_old] <;> scalar_tac
  | some c =>
    have hc : showgrid_pre (alloc.vec.Vec.deref c) := by
      rw [showgrid_pre_iff]
      simpa [showanswer_pre_old, showgrid_pre_old] using ha'
    step as ⟨out, hout⟩
    rw [showanswer_spec_iff]
    refine ⟨ha', ?_⟩
    simpa using (showgrid_spec_iff _ _).mp hout

/-! ## The implementation: solve -/

theorem solve.impl_correct :
    ∀ (g : Aeneas.Std.Slice U8), solve_pre g →
      Sudoku.spec.solve g ⦃ a => solve_spec g a ⦄ := by
  intro g hg
  have hg' := (solve_pre_iff g).mp hg
  have hgl : g.val.length = 81 := by unfold solve_pre_old at hg'; omega
  have hinit : InitInv (alloc.vec.Vec.new U8) 0#i32 := by simp [InitInv]
  unfold Sudoku.spec.solve Sudoku.solution.solve
  step as ⟨c, hc⟩
  have hv : Valid g.val c.val (0#usize).val := by simp [Valid, hgl, hc]
  step as ⟨b, out, hout⟩
  have hcall : ∀ x, completion_spec_old g.val x → Candidate g.val c.val 0 1 x := by
    intro x hx
    exact ⟨hx, by simp [PrefixEq], fun _ => (completion_digit hx (by omega : 0 < 81)).1⟩
  split
  · rename_i hb
    have hr : SearchPost g.val c.val 0 1 true out.val := by simpa [hb] using hout
    apply (WP.spec_ok _).mpr
    rw [solve_spec_iff]
    simpa using least_solve_spec hr.2.2.1.1 (fun x hx => hr.2.2.2 x (hcall x hx))
  · rename_i hb
    have hr : SearchPost g.val c.val 0 1 false out.val := by simpa [show b = false by simp_all] using hout
    apply (WP.spec_ok _).mpr
    rw [solve_spec_iff]
    refine ⟨hg', ?_, fun _ => rfl⟩
    rintro ⟨_, x, hx⟩
    exact False.elim (hr.2.2 ⟨x, hcall x hx⟩)

end Sudoku.Proofs
