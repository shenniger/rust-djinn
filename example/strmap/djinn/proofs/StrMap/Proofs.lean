import Aeneas
import StrMap.Spec
import StrMap.Vocab
import StrMap.Code.Funs

open Aeneas Std Result
open StrMap.Spec
open Djinn.Vocab

namespace StrMap.Proofs

/-! ## Bridge lemmas: each relation as the plain proposition its leaf states.
    Every `f_pre` is the `length ≤ Usize.max` bound of its `String`/`HashMap`
    parameter, kept as a conjunct. `mapGet` in the ghost models is read under
    `Classical`, so these are too. -/

theorem byte_len_spec_iff (s : String) (r : Usize) :
    byte_len_spec s r ↔ s.utf8ByteSize ≤ Usize.max ∧ r.val = s.utf8ByteSize := by
  simp [byte_len_spec, byte_len_pre, djinn_leaves]

open scoped Classical in
theorem has_key_spec_iff
    (m : std.collections.hash.map.HashMap U32 U64 std.hash.random.RandomState alloc.alloc.Global)
    (k : U32) (r : Bool) :
    has_key_spec m k r ↔
      m.entries.length ≤ Usize.max ∧ r = (Djinn.Vocab.mapGet m.entries k).isSome := by
  simp [has_key_spec, has_key_pre, djinn_leaves]
  intro _; constructor <;> intro h <;> rw [h] <;> congr

open scoped Classical in
theorem lookup_spec_iff
    (m : std.collections.hash.map.HashMap U32 U64 std.hash.random.RandomState alloc.alloc.Global)
    (k : U32) (r : Option U64) :
    lookup_spec m k r ↔
      m.entries.length ≤ Usize.max ∧ r = Djinn.Vocab.mapGet m.entries k := by
  simp [lookup_spec, lookup_pre, djinn_leaves]
  intro _; constructor <;> intro h <;> rw [h] <;> congr

/-- The ambient function, as a relation: one result, with its value. -/
theorem bump_spec (k : U32) :
    ∃ z, StrMap.spec.bump k = ok z ∧ (z.val = if k.val < 1000000 then k.val + 1 else k.val) := by
  unfold StrMap.spec.bump
  split
  · rename_i hlt
    have h := UScalar.add_spec (x := k) (y := 1#u32) (by scalar_tac)
    rw [Aeneas.Std.WP.spec_equiv_exists] at h
    obtain ⟨z, hz, hzv⟩ := h
    refine ⟨z, hz, ?_⟩
    simp at hzv
    have : k.val < 1000000 := by scalar_tac
    simp [this, hzv]
  · rename_i hge
    refine ⟨k, rfl, ?_⟩
    have : ¬ k.val < 1000000 := by scalar_tac
    simp [this]

open scoped Classical in
theorem lookup_next_spec_iff
    (m : std.collections.hash.map.HashMap U32 U64 std.hash.random.RandomState alloc.alloc.Global)
    (k : U32) (r : Option U64) (z : U32) (hz : StrMap.spec.bump k = ok z) :
    lookup_next_spec m k r ↔
      m.entries.length ≤ Usize.max ∧ r = Djinn.Vocab.mapGet m.entries z := by
  simp [lookup_next_spec, lookup_next_pre, djinn_leaves, hz]
  intro _; constructor <;> intro h <;> rw [h] <;> congr

/-! ## byte_len -/

theorem byte_len.unambiguous :
    ∀ (s : String) (o₁ : Usize) (o₂ : Usize),
      byte_len_spec s o₁ → byte_len_spec s o₂ → o₁ = o₂ := by
  intro s o₁ o₂ h1 h2
  rw [byte_len_spec_iff] at h1 h2
  apply UScalar.eq_of_val_eq; omega

theorem byte_len.impl_correct :
    ∀ (s : String), byte_len_pre s →
      StrMap.spec.byte_len s ⦃ r => byte_len_spec s r ⦄ := by
  intro s hpre
  have hb : s.utf8ByteSize ≤ Usize.max := by
    simp only [byte_len_pre, Djinn.Vocab.length_bytes] at hpre
    omega
  unfold StrMap.spec.byte_len StrMap.solution.byte_len alloc.string.String.len
  split
  · simp [byte_len_spec_iff, hb]
  · exfalso
    omega

/-! ## has_key -/

theorem has_key.unambiguous :
    ∀ (m : std.collections.hash.map.HashMap U32 U64 std.hash.random.RandomState alloc.alloc.Global)
      (k : U32) (o₁ : Bool) (o₂ : Bool),
      has_key_spec m k o₁ → has_key_spec m k o₂ → o₁ = o₂ := by
  intro m k o₁ o₂ h1 h2
  rw [has_key_spec_iff] at h1 h2
  rw [h1.2, h2.2]

theorem has_key.impl_correct :
    ∀ (m : std.collections.hash.map.HashMap U32 U64 std.hash.random.RandomState alloc.alloc.Global)
      (k : U32), has_key_pre m k →
      StrMap.spec.has_key m k ⦃ r => has_key_spec m k r ⦄ := by
  intro m k hpre
  have hl : m.entries.length ≤ Usize.max := by
    simp only [has_key_pre] at hpre; omega
  unfold StrMap.spec.has_key StrMap.solution.has_key std.collections.hash.map.HashMap.contains_key
  rw [Djinn.Vocab.find_eq _ _ (by intro x; rfl) (by intro a b; rfl)]
  simp [has_key_spec_iff, Djinn.Vocab.mapGet, hl]

/-! ## lookup -/

theorem lookup.unambiguous :
    ∀ (m : std.collections.hash.map.HashMap U32 U64 std.hash.random.RandomState alloc.alloc.Global)
      (k : U32) (o₁ : Option U64) (o₂ : Option U64),
      lookup_spec m k o₁ → lookup_spec m k o₂ → o₁ = o₂ := by
  intro m k o₁ o₂ h1 h2
  rw [lookup_spec_iff] at h1 h2
  rw [h1.2, h2.2]

theorem lookup.impl_correct :
    ∀ (m : std.collections.hash.map.HashMap U32 U64 std.hash.random.RandomState alloc.alloc.Global)
      (k : U32), lookup_pre m k →
      StrMap.spec.lookup m k ⦃ r => lookup_spec m k r ⦄ := by
  intro m k hpre
  have hl : m.entries.length ≤ Usize.max := by
    simp only [lookup_pre] at hpre; omega
  unfold StrMap.spec.lookup StrMap.solution.lookup std.collections.hash.map.HashMap.get
    core.option.OptionShared0T.copied
  rw [Djinn.Vocab.find_eq _ _ (by intro x; rfl) (by intro a b; rfl)]
  simp [lookup_spec_iff, Djinn.Vocab.mapGet, hl]

/-! ## lookup_next -/

theorem lookup_next.unambiguous :
    ∀ (m : std.collections.hash.map.HashMap U32 U64 std.hash.random.RandomState alloc.alloc.Global)
      (k : U32) (o₁ : Option U64) (o₂ : Option U64),
      lookup_next_spec m k o₁ → lookup_next_spec m k o₂ → o₁ = o₂ := by
  intro m k o₁ o₂ h1 h2
  obtain ⟨z, hz, _⟩ := bump_spec k
  rw [lookup_next_spec_iff m k _ z hz] at h1 h2
  rw [h1.2, h2.2]

theorem lookup_next.wf :
    ∀ (m : std.collections.hash.map.HashMap U32 U64 std.hash.random.RandomState alloc.alloc.Global)
      (k : U32) (r : Option U64),
      lookup_next_spec m k r →
      ∃ r_, (StrMap.spec.djinn_leaf_lookup_next_0 m k r) = ok r_ := by
  intro m k r h
  exact ⟨true, h.2⟩

theorem lookup_next.impl_correct :
    ∀ (m : std.collections.hash.map.HashMap U32 U64 std.hash.random.RandomState alloc.alloc.Global)
      (k : U32), lookup_next_pre m k →
      StrMap.spec.lookup_next m k ⦃ r => lookup_next_spec m k r ⦄ := by
  intro m k hpre
  have hl : m.entries.length ≤ Usize.max := by
    simp only [lookup_next_pre] at hpre; omega
  obtain ⟨z, hz, _⟩ := bump_spec k
  unfold StrMap.spec.lookup_next StrMap.solution.lookup_next
  simp only [hz, bind_ok]
  unfold std.collections.hash.map.HashMap.get core.option.OptionShared0T.copied
  rw [Djinn.Vocab.find_eq _ _ (by intro x; rfl) (by intro a b; rfl)]
  simp [lookup_next_spec_iff m k _ z hz, Djinn.Vocab.mapGet, hl]

end StrMap.Proofs
