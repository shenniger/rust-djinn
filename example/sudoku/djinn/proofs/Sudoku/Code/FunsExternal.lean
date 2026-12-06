-- Written by `cargo djinn` from its model library (DESIGN.md §6): trusted Lean models
-- of standard-library items Aeneas has no model for. Regenerated on every verify.
module
public import Aeneas
public import Sudoku.Code.Types
public import Sudoku.Vocab
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false
set_option linter.style.whitespace false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option maxHeartbeats 1000000

open Sudoku
open scoped Classical

/-- ghost `Z::lt` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_sameunit.Z.lt : spec.djinn_ghost_sameunit.Z → spec.djinn_ghost_sameunit.Z → Result Bool :=
  fun a b => ok (decide (a < b))

/-- ghost `Z::le` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_sameunit.Z.le : spec.djinn_ghost_sameunit.Z → spec.djinn_ghost_sameunit.Z → Result Bool :=
  fun a b => ok (decide (a ≤ b))

/-- ghost `Z::lit` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_sameunit.Z.lit : Std.I128 → Result spec.djinn_ghost_sameunit.Z :=
  fun x => ok x.val

/-- ghost `Z::rem` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_sameunit.Z.rem :
  spec.djinn_ghost_sameunit.Z → spec.djinn_ghost_sameunit.Z → Result
    spec.djinn_ghost_sameunit.Z :=
  fun a b => if b = 0 then fail .panic else ok (a % b)

/-- ghost `Z::eq` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_sameunit.Z.eq : spec.djinn_ghost_sameunit.Z → spec.djinn_ghost_sameunit.Z → Result Bool :=
  fun a b => ok (decide (a = b))

/-- ghost `Z::div` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_sameunit.Z.div :
  spec.djinn_ghost_sameunit.Z → spec.djinn_ghost_sameunit.Z → Result
    spec.djinn_ghost_sameunit.Z :=
  fun a b => if b = 0 then fail .panic else ok (a / b)

/-- ghost `len` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_sameunit.len {T : Type _} : Slice T → Result spec.djinn_ghost_sameunit.Z :=
  fun s => ok (s.val.length : Int)

/-- ghost `Z::of_u8` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_sameunit.Z.of_u8 : Std.U8 → Result spec.djinn_ghost_sameunit.Z :=
  fun x => ok x.val

/-- ghost `at` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_sameunit.at {T : Type _} : Slice T → spec.djinn_ghost_sameunit.Z → Result T :=
  fun s i => if h : 0 ≤ i ∧ i.toNat < s.val.length then ok (s.val[i.toNat]'h.2) else fail .panic

/-- ghost `Z::add` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_sameunit.Z.add :
  spec.djinn_ghost_sameunit.Z → spec.djinn_ghost_sameunit.Z → Result
    spec.djinn_ghost_sameunit.Z :=
  fun a b => ok (a + b)

/-- ghost `is_some` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_sameunit.is_some {T : Type _} : Option T → Result Bool :=
  fun o => ok o.isSome

/-- ghost `seq_eq` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_sameunit.seq_eq {T : Type _} : Slice T → Slice T → Result Bool :=
  fun a b => ok (decide (a.val = b.val))

/-- ghost `unwrap` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_sameunit.unwrap {T : Type _} : Option T → Result T :=
  fun o => match o with | some v => ok v | none => fail .panic

/-- ghost `as_slice` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_sameunit.as_slice {T : Type _} : alloc.vec.Vec T → Result (Slice T) :=
  fun v => ok (alloc.vec.Vec.deref v)

/-- ghost `to_vec` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_sameunit.to_vec {T : Type _} : Slice T → Result (alloc.vec.Vec T) :=
  fun s => ok ⟨s⟩

/-- ghost `is_none` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_sameunit.is_none {T : Type _} : Option T → Result Bool :=
  fun o => ok o.isNone

/-- ghost `Z::sub` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_sameunit.Z.sub :
  spec.djinn_ghost_sameunit.Z → spec.djinn_ghost_sameunit.Z → Result
    spec.djinn_ghost_sameunit.Z :=
  fun a b => ok (a - b)

