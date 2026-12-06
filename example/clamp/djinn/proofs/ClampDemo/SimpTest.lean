import ClampDemo.Spec
open Aeneas Std Result ClampDemo.Spec
example (a b r : I32) : min_spec a b r ↔ r.val ≤ a.val ∧ r.val ≤ b.val ∧ (r = a ∨ r = b) := by
  simp [min_spec, min_pre, djinn_leaves, IScalar.eq_equiv]
  by_cases h : r.val = a.val <;> simp [h]
