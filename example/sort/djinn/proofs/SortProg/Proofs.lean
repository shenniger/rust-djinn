/-  Proofs.lean — the implementer's file. Written once by `cargo djinn
    translate`, never overwritten. Replace every `sorry`; add any helper
    lemmas you need (loop invariants, bridging lemmas) in this file. -/
import Aeneas
import SortProg.Spec
import SortProg.Vocab
import SortProg.Code.Funs

open Aeneas Std Result
open SortProg.Spec
open Djinn.Vocab

namespace SortProg.Proofs

/-! ## Bridge lemmas: each relation as a plain proposition -/

/-- Counting by value is counting the element (`I32` equality is value equality). -/
theorem countP_val_eq_count (x : I32) (l : List I32) :
    l.countP (fun y => decide (y.val = x.val)) = l.count x := by
  rw [List.count_eq_countP]
  congr 1
  funext y
  apply Bool.eq_iff_iff.mpr
  simp [IScalar.eq_equiv]

theorem perm_spec_iff (list : Aeneas.Std.Slice I32) (t : alloc.vec.Vec I32) :
    perm_spec list t ↔ t.val.Perm list.val := by
  simp [perm_spec, perm_pre, djinn_leaves, countM_ok', alloc.vec.Vec.deref, countP_val_eq_count]
  constructor
  · rintro ⟨_, h, h'⟩
    apply List.perm_iff_count.mpr
    intro x
    by_cases hx : x ∈ list.val
    · exact h x hx
    · by_cases hy : x ∈ t.val
      · exact h' x hy
      · simp [List.count_eq_zero.mpr hx, List.count_eq_zero.mpr hy]
  · intro h
    exact ⟨h.length_eq, fun x _ => h.count_eq x, fun x _ => h.count_eq x⟩

theorem sort_spec_iff (v_old v : alloc.vec.Vec I32) :
    sort_spec v_old v ↔ v.val.Perm v_old.val ∧ v.val.SortedLE := by
  simp [sort_spec, sort_pre, djinn_leaves, alloc.vec.Vec.deref, bind_ok_iff']
  rw [exists_sel_call_iff]
  refine and_congr ?_ ?_
  · constructor
    · rintro ⟨y, hy, he⟩
      rw [perm_spec_iff, Slice.from_val] at hy
      rwa [he] at hy
    · intro h
      exact ⟨v, (perm_spec_iff _ _).mpr (by simpa using h), rfl⟩
  · rw [List.sortedLE_iff_isChain, List.isChain_iff_getElem]
    constructor
    · intro h i hi
      have hi' : (i : ℤ) < (v.val.length : ℤ) - 1 := by omega
      obtain ⟨y, hy, y1, hy1, hle⟩ := h i (Int.natCast_nonneg i) hi'
      split at hy
      · split at hy1
        · simp only [ok.injEq] at hy hy1
          subst hy hy1
          rw [IScalar.le_equiv]
          simpa [show ((i : ℤ) + 1).toNat = i + 1 by omega] using hle
        · simp at hy1
      · simp at hy
    · intro h i h0 hi
      have hn : i.toNat + 1 < v.val.length := by omega
      have h0' : (0 : ℤ) ≤ i + 1 := by omega
      refine ⟨_, dif_pos ⟨h0, by omega⟩, _, dif_pos ⟨h0', by omega⟩, ?_⟩
      have := h i.toNat hn
      rw [IScalar.le_equiv] at this
      simpa [show (i + 1).toNat = i.toNat + 1 by omega] using this

theorem max_pre_iff (list : Aeneas.Std.Slice I32) : max_pre list ↔ 1 ≤ list.val.length := by
  simp [max_pre, djinn_leaves]

theorem max_spec_iff (list : Aeneas.Std.Slice I32) (r : I32) :
    max_spec list r ↔ 1 ≤ list.val.length ∧ r ∈ list.val ∧ ∀ x ∈ list.val, x.val ≤ r.val := by
  simp [max_spec, max_pre, djinn_leaves]

/-! ## perm -/

theorem perm.exists :
    ∀ (list : Aeneas.Std.Slice I32), perm_pre list → ∃ t, perm_spec list t := by
  intro list _
  exact ⟨⟨list⟩, (perm_spec_iff _ _).mpr (.refl _)⟩

/-! ## permsuperset -/

theorem permsuperset.exists :
    ∀ (list : Aeneas.Std.Slice I32), permsuperset_pre list → ∃ t, permsuperset_spec list t := by
  intro list _
  refine ⟨⟨list⟩, ?_⟩
  simp [permsuperset_spec, permsuperset_pre, djinn_leaves, countM_ok', alloc.vec.Vec.deref,
    alloc.vec.Vec.val]

/-! ## sort -/

theorem sort.unambiguous :
    ∀ (v_old : alloc.vec.Vec I32) («o₁» : alloc.vec.Vec I32) («o₂» : alloc.vec.Vec I32),
      sort_spec v_old «o₁» → sort_spec v_old «o₂» → o₁ = o₂ := by
  intro v a b ha hb
  rw [sort_spec_iff] at ha hb
  exact alloc.vec.Vec.ext _ _ (List.Perm.eq_of_sortedLE ha.2 hb.2 (ha.1.trans hb.1.symm))

theorem sort.wf :
    ∀ (v_old : alloc.vec.Vec I32) (v : alloc.vec.Vec I32),
      sort_spec v_old v →
      (∀ sel_perm : (Aeneas.Std.Slice I32) → Result (alloc.vec.Vec I32), Djinn.Vocab.Selects (fun a_ v_ => perm_spec a_ v_) sel_perm → ∃ r_, (SortProg.spec.djinn_leaf_sort_0 ⟨fun _ a0 => sel_perm (a0)⟩ () (alloc.vec.Vec.deref v_old) (alloc.vec.Vec.deref v)) = ok r_) ∧
      ((∃ (sel_perm : (Aeneas.Std.Slice I32) → Result (alloc.vec.Vec I32)), Djinn.Vocab.Selects (fun a_ v_ => perm_spec a_ v_) sel_perm ∧ (SortProg.spec.djinn_leaf_sort_0 ⟨fun _ a0 => sel_perm (a0)⟩ () (alloc.vec.Vec.deref v_old) (alloc.vec.Vec.deref v)) = ok true) → ∀ v_0 : ℤ, (SortProg.spec.djinn_leaf_sort_1 (alloc.vec.Vec.deref v_old) (alloc.vec.Vec.deref v)) = ok v_0 → ∀ i : ℤ, (0 : ℤ) ≤ i → i < v_0 → ∃ r_, (SortProg.spec.djinn_leaf_sort_2 (alloc.vec.Vec.deref v_old) (alloc.vec.Vec.deref v) i) = ok r_) := by
  intro v_old v _
  constructor
  · intro sel hsel
    obtain ⟨t, ht⟩ := hsel.2 (alloc.vec.Vec.deref v_old)
      ⟨v_old, (perm_spec_iff _ _).mpr (by simp [alloc.vec.Vec.deref])⟩
    refine ⟨decide ((alloc.vec.Vec.deref t).val = (alloc.vec.Vec.deref v).val), ?_⟩
    simp [djinn_leaves, ht]
  · intro _ v_0 h0 i hi hlt
    simp [djinn_leaves, alloc.vec.Vec.deref] at h0
    subst h0
    have h1 : 0 ≤ i ∧ i.toNat < v.val.length := ⟨hi, by omega⟩
    have h2 : 0 ≤ i + 1 ∧ (i + 1).toNat < v.val.length := ⟨by omega, by omega⟩
    simp [djinn_leaves, bind_ok_iff', alloc.vec.Vec.deref, h1, h2]

/-! ## max -/

theorem max.unambiguous :
    ∀ (list : Aeneas.Std.Slice I32) («o₁» : I32) («o₂» : I32),
      max_spec list «o₁» → max_spec list «o₂» → o₁ = o₂ := by
  intro list a b ha hb
  rw [max_spec_iff] at ha hb
  apply (IScalar.eq_equiv _ _).mpr
  have := ha.2.2 b hb.2.1
  have := hb.2.2 a ha.2.1
  omega

theorem max.ens_0 :
    ∀ (list : Aeneas.Std.Slice I32) (r : I32),
      max_spec list r → (SortProg.spec.djinn_leaf_max_3 list r) = ok true := by
  intro list r h
  rw [max_spec_iff] at h
  simp [djinn_leaves, h.2.1]

/-! ## The recursive helpers of the implementation -/

@[step]
theorem insert_correct (list : Aeneas.Std.Slice I32) (n : Usize) (x : I32)
    (hb : n.val ≤ list.val.length) (hcap : n.val < Usize.max)
    (hs : (list.val.take n.val).Pairwise (fun a b => a.val ≤ b.val)) :
    solution.insert list n x ⦃ v =>
      v.val.Perm (list.val.take n.val ++ [x]) ∧
      v.val.Pairwise (fun a b => a.val ≤ b.val) ⦄ := by
  generalize he : n.val = size
  induction size using Nat.strong_induction_on generalizing n x with
  | h size ih =>
    unfold solution.insert
    step*
    · have hz : size = 0 := by scalar_tac
      simp [v_post, hz, alloc.vec.Vec.new]
    · have ht : list.val.take size = list.val.take k.val ++ [y] := by
        rw [show size = k.val + 1 by omega, List.take_succ_eq_append_getElem (by omega)]
        rw [y_post]
      rw [he, ht, List.pairwise_append] at hs
      have hsmall := hs.1
      have hlast : ∀ z ∈ list.val.take k.val, z.val ≤ y.val := by
        intro z hz; exact hs.2.2 z hz y (by simp)
      split
      · step*
        · have hl := out_post.length_eq
          simp only [List.length_append, List.length_take, List.length_singleton] at hl
          omega
        · rw [v_post, ht]
          constructor
          · simpa only [k_post] using out_post.append_right [x]
          · rw [List.pairwise_append]
            refine ⟨out_post1, by simp, ?_⟩
            intro z hz b hb
            simp only [List.mem_singleton] at hb
            subst b
            have hz := out_post.mem_iff.mp hz
            simp only [List.mem_append, List.mem_singleton] at hz
            rcases hz with hz | rfl
            · have := hlast z (by simpa [k_post] using hz)
              scalar_tac
            · scalar_tac
      · step*
        · have hl := out_post.length_eq
          simp only [List.length_append, List.length_take, List.length_singleton] at hl
          omega
        · rw [v_post, ht]
          constructor
          · apply (out_post.append_right [y]).trans
            simp only [← k_post, List.append_assoc]
            exact List.Perm.append_left _ (List.Perm.swap _ _ [])
          · rw [List.pairwise_append]
            refine ⟨out_post1, by simp, ?_⟩
            intro z hz b hb
            simp only [List.mem_singleton] at hb
            subst b
            have hz := out_post.mem_iff.mp hz
            simp only [List.mem_append, List.mem_singleton] at hz
            rcases hz with hz | rfl
            · exact hlast z (by simpa [k_post] using hz)
            · scalar_tac

@[step]
theorem sort_prefix_correct (list : Aeneas.Std.Slice I32) (n : Usize)
    (hb : n.val ≤ list.val.length) :
    solution.sort_prefix list n ⦃ v =>
      v.val.Perm (list.val.take n.val) ∧
      v.val.Pairwise (fun a b => a.val ≤ b.val) ⦄ := by
  generalize he : n.val = size
  induction size using Nat.strong_induction_on generalizing n with
  | h size ih =>
    unfold solution.sort_prefix
    step*
    · have hz : size = 0 := by scalar_tac
      simp [hz, alloc.vec.Vec.new]
    · have hl := sorted_post.length_eq
      simp only [List.length_take] at hl
      simp [alloc.vec.Vec.deref] 
      omega
    · simp [alloc.vec.Vec.deref]
      exact sorted_post1.sublist (List.take_sublist _ _)
    · have hl : k.val = sorted.val.length := by
        have hh := sorted_post.length_eq
        simp only [List.length_take] at hh
        omega
      simp [alloc.vec.Vec.deref] at v_post
      change v.val.Perm (sorted.val.take k.val ++ [x]) at v_post
      rw [hl, List.take_length] at v_post
      refine ⟨?_, v_post1⟩
      have ht : list.val.take size = list.val.take (n.val - 1) ++ [x] := by
        rw [show size = k.val + 1 by omega, List.take_succ_eq_append_getElem (by omega)]
        simp_all
      rw [ht]
      exact v_post.trans (sorted_post.append_right [x])

@[step]
theorem max_prefix_correct (list : Aeneas.Std.Slice I32) (n : Usize)
    (hn : 0 < n.val) (hb : n.val ≤ list.val.length) :
    solution.max_prefix list n ⦃ r => r ∈ list.val.take n.val ∧
      ∀ x ∈ list.val.take n.val, x.val ≤ r.val ⦄ := by
  generalize he : n.val = size
  induction size using Nat.strong_induction_on generalizing n with
  | h size ih =>
    unfold solution.max_prefix
    step*
    · have hm : size = 1 := by scalar_tac
      rw [hm]
      subst r
      rw [List.take_succ_eq_append_getElem (by omega : 0 < list.val.length)]
      simp
    · have ht : list.val.take size = list.val.take (n.val - 1) ++ [x] := by
        rw [show size = k.val + 1 by omega, List.take_succ_eq_append_getElem (by omega)]
        simp_all
      rw [ht]
      simp only [List.mem_append, List.mem_singleton]
      refine ⟨Or.inr trivial, ?_⟩
      intro z hz
      rcases hz with hz | rfl
      · have := m_post1 z hz; scalar_tac
      · omega
    · have ht : list.val.take size = list.val.take (n.val - 1) ++ [x] := by
        rw [show size = k.val + 1 by omega, List.take_succ_eq_append_getElem (by omega)]
        simp_all
      rw [ht]
      simp only [List.mem_append, List.mem_singleton]
      refine ⟨Or.inl m_post, ?_⟩
      intro z hz
      rcases hz with hz | rfl
      · exact m_post1 z hz
      · scalar_tac



theorem sort.impl_correct :
    ∀ (v : alloc.vec.Vec I32), sort_pre v →
      SortProg.spec.sort v ⦃ v' => sort_spec v v' ⦄ := by
  intro v _
  show SortProg.spec.sort v ⦃ w => sort_spec v w ⦄
  unfold spec.sort solution.sort
  step*
  · simp [alloc.vec.Vec.deref]
  · simp only [alloc.vec.Vec.len_val] at w_post
    simp [alloc.vec.Vec.deref] at w_post
    rw [sort_spec_iff]
    refine ⟨w_post, ?_⟩
    apply List.sortedLE_iff_pairwise.mpr
    simpa only [IScalar.le_equiv] using w_post1

theorem max.impl_correct :
    ∀ (list : Aeneas.Std.Slice I32), max_pre list →
      SortProg.spec.max list ⦃ r => max_spec list r ⦄ := by
  intro list h
  rw [max_pre_iff] at h
  unfold spec.max solution.max
  step*
  simp only [Slice.len_val, List.take_length] at *
  rw [max_spec_iff]
  exact ⟨h, r_post, r_post1⟩

end SortProg.Proofs
