-- Written by `cargo djinn` from its model library (DESIGN.md §6): trusted Lean models
-- of standard-library items Aeneas has no model for. Regenerated on every verify.
module
public import Aeneas
public import CheckedCall.Code.Types
public import CheckedCall.Vocab
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false
set_option linter.style.whitespace false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option maxHeartbeats 1000000

open CheckedCall
open scoped Classical

/-- ghost `Z::le` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_clamp.Z.le : spec.djinn_ghost_clamp.Z → spec.djinn_ghost_clamp.Z → Result Bool :=
  fun a b => ok (decide (a ≤ b))

/-- ghost `Z::of_i32` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_clamp.Z.of_i32 : Std.I32 → Result spec.djinn_ghost_clamp.Z :=
  fun x => ok x.val

/-- ghost `Z::lt` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_clamp.Z.lt : spec.djinn_ghost_clamp.Z → spec.djinn_ghost_clamp.Z → Result Bool :=
  fun a b => ok (decide (a < b))

/-- ghost `Z::eq` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_clamp.Z.eq : spec.djinn_ghost_clamp.Z → spec.djinn_ghost_clamp.Z → Result Bool :=
  fun a b => ok (decide (a = b))

/-- ghost `Z::gt` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_clamp.Z.gt : spec.djinn_ghost_clamp.Z → spec.djinn_ghost_clamp.Z → Result Bool :=
  fun a b => ok (decide (a > b))

/-- ghost `Z::lit` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_clamp.Z.lit : Std.I128 → Result spec.djinn_ghost_clamp.Z :=
  fun x => ok x.val

/-- ghost `Z::of_u32` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_clamp.Z.of_u32 : Std.U32 → Result spec.djinn_ghost_clamp.Z :=
  fun x => ok x.val

/-- ghost `Z::div` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_clamp.Z.div :
  spec.djinn_ghost_clamp.Z → spec.djinn_ghost_clamp.Z → Result
    spec.djinn_ghost_clamp.Z :=
  fun a b => if b = 0 then fail .panic else ok (a / b)

