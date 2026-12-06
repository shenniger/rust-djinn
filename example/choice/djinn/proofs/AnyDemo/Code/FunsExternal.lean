-- Written by `cargo djinn` from its model library (DESIGN.md §6): trusted Lean models
-- of standard-library items Aeneas has no model for. Regenerated on every verify.
module
public import Aeneas
public import AnyDemo.Code.Types
public import AnyDemo.Vocab
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false
set_option linter.style.whitespace false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option maxHeartbeats 1000000

open AnyDemo
open scoped Classical

def alloc.string.String.Insts.CoreConvertFromShared0Str.from (t : Str) : Result String :=
  match Djinn.Vocab.ofBytes t.val with
  | some u => ok u
  | none => fail .panic

/-- ghost `Z::eq` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_checked_div.Z.eq :
  spec.djinn_ghost_checked_div.Z → spec.djinn_ghost_checked_div.Z → Result Bool :=
  fun a b => ok (decide (a = b))

/-- ghost `Z::lit` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_checked_div.Z.lit : Std.I128 → Result spec.djinn_ghost_checked_div.Z :=
  fun x => ok x.val

/-- ghost `Z::of_u32` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_checked_div.Z.of_u32 : Std.U32 → Result spec.djinn_ghost_checked_div.Z :=
  fun x => ok x.val

/-- ghost `Z::ge` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_checked_div.Z.ge :
  spec.djinn_ghost_checked_div.Z → spec.djinn_ghost_checked_div.Z → Result Bool :=
  fun a b => ok (decide (a ≥ b))

/-- ghost `str_len` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_checked_div.str_len : String → Result spec.djinn_ghost_checked_div.Z :=
  fun s => ok ((Djinn.Vocab.bytes s).length : Int)

/-- ghost `eq` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_checked_div.eq {T : Type _} : T → T → Result Bool :=
  fun a b => ok (decide (a = b))

/-- ghost `unwrap_err` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_checked_div.unwrap_err {T : Type _} {E : Type _} : core.result.Result T E → Result E :=
  fun r => match r with | .Ok _ => fail .panic | .Err e => ok e

/-- ghost `is_err` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_checked_div.is_err {T : Type _} {E : Type _} : core.result.Result T E → Result Bool :=
  fun r => ok (match r with | .Ok _ => false | .Err _ => true)

/-- ghost `Z::div` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_checked_div.Z.div :
  spec.djinn_ghost_checked_div.Z → spec.djinn_ghost_checked_div.Z → Result
    spec.djinn_ghost_checked_div.Z :=
  fun a b => if b = 0 then fail .panic else ok (a / b)

/-- ghost `unwrap_ok` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_checked_div.unwrap_ok {T : Type _} {E : Type _} : core.result.Result T E → Result T :=
  fun r => match r with | .Ok v => ok v | .Err _ => fail .panic

/-- ghost `is_ok` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_checked_div.is_ok {T : Type _} {E : Type _} : core.result.Result T E → Result Bool :=
  fun r => ok (match r with | .Ok _ => true | .Err _ => false)

/-- ghost `len` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_checked_div.len {T : Type _} : Slice T → Result spec.djinn_ghost_checked_div.Z :=
  fun s => ok (s.val.length : Int)

/-- ghost `Z::le` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_checked_div.Z.le :
  spec.djinn_ghost_checked_div.Z → spec.djinn_ghost_checked_div.Z → Result Bool :=
  fun a b => ok (decide (a ≤ b))

/-- ghost `at` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_checked_div.at {T : Type _} : Slice T → spec.djinn_ghost_checked_div.Z → Result T :=
  fun s i => if h : 0 ≤ i ∧ i.toNat < s.val.length then ok (s.val[i.toNat]'h.2) else fail .panic

/-- ghost `Z::of_u8` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_checked_div.Z.of_u8 : Std.U8 → Result spec.djinn_ghost_checked_div.Z :=
  fun x => ok x.val

/-- ghost `Z::le` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_pick.Z.le : spec.djinn_ghost_pick.Z → spec.djinn_ghost_pick.Z → Result Bool :=
  fun a b => ok (decide (a ≤ b))

/-- ghost `Z::of_i32` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_pick.Z.of_i32 : Std.I32 → Result spec.djinn_ghost_pick.Z :=
  fun x => ok x.val

/-- ghost `Z::eq` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_pick.Z.eq : spec.djinn_ghost_pick.Z → spec.djinn_ghost_pick.Z → Result Bool :=
  fun a b => ok (decide (a = b))

/-- ghost `Z::sub` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_pick.Z.sub :
  spec.djinn_ghost_pick.Z → spec.djinn_ghost_pick.Z → Result
    spec.djinn_ghost_pick.Z :=
  fun a b => ok (a - b)

/-- ghost `Z::add` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_pick.Z.add :
  spec.djinn_ghost_pick.Z → spec.djinn_ghost_pick.Z → Result
    spec.djinn_ghost_pick.Z :=
  fun a b => ok (a + b)

/-- ghost `Z::ge` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_pick.Z.ge : spec.djinn_ghost_pick.Z → spec.djinn_ghost_pick.Z → Result Bool :=
  fun a b => ok (decide (a ≥ b))

