-- Written by `cargo djinn` from its model library (DESIGN.md §6): trusted Lean models
-- of standard-library items Aeneas has no model for. Regenerated on every verify.
module
public import Aeneas
public import SortProg.Code.Types
public import SortProg.Vocab
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false
set_option linter.style.whitespace false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option maxHeartbeats 1000000

open SortProg
open scoped Classical

/-- ghost `Z::eq` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_perm.Z.eq : spec.djinn_ghost_perm.Z → spec.djinn_ghost_perm.Z → Result Bool :=
  fun a b => ok (decide (a = b))

/-- ghost `len` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_perm.len {T : Type _} : Slice T → Result spec.djinn_ghost_perm.Z :=
  fun s => ok (s.val.length : Int)

/-- ghost `Z::of_i32` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_perm.Z.of_i32 : Std.I32 → Result spec.djinn_ghost_perm.Z :=
  fun x => ok x.val

/-- ghost `Z::ge` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_perm.Z.ge : spec.djinn_ghost_perm.Z → spec.djinn_ghost_perm.Z → Result Bool :=
  fun a b => ok (decide (a ≥ b))

/-- ghost `seq_eq` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_perm.seq_eq {T : Type _} : Slice T → Slice T → Result Bool :=
  fun a b => ok (decide (a.val = b.val))

/-- ghost `as_slice` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_perm.as_slice {T : Type _} : alloc.vec.Vec T → Result (Slice T) :=
  fun v => ok (alloc.vec.Vec.deref v)

/-- ghost `Z::sub` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_perm.Z.sub :
  spec.djinn_ghost_perm.Z → spec.djinn_ghost_perm.Z → Result
    spec.djinn_ghost_perm.Z :=
  fun a b => ok (a - b)

/-- ghost `Z::lit` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_perm.Z.lit : Std.I128 → Result spec.djinn_ghost_perm.Z :=
  fun x => ok x.val

/-- ghost `Z::le` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_perm.Z.le : spec.djinn_ghost_perm.Z → spec.djinn_ghost_perm.Z → Result Bool :=
  fun a b => ok (decide (a ≤ b))

/-- ghost `Z::add` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_perm.Z.add :
  spec.djinn_ghost_perm.Z → spec.djinn_ghost_perm.Z → Result
    spec.djinn_ghost_perm.Z :=
  fun a b => ok (a + b)

/-- ghost `at` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_perm.at {T : Type _} : Slice T → spec.djinn_ghost_perm.Z → Result T :=
  fun s i => if h : 0 ≤ i ∧ i.toNat < s.val.length then ok (s.val[i.toNat]'h.2) else fail .panic

/-- ghost `contains` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_perm.contains {T : Type _} : Slice T → T → Result Bool :=
  fun s x => ok (decide (x ∈ s.val))

