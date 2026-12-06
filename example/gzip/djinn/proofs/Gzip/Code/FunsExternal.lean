-- Written by `cargo djinn` from its model library (DESIGN.md §6): trusted Lean models
-- of standard-library items Aeneas has no model for. Regenerated on every verify.
module
public import Aeneas
public import Gzip.Code.Types
public import Gzip.Vocab
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false
set_option linter.style.whitespace false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option maxHeartbeats 1000000

open Gzip
open scoped Classical

/-- ghost `Z::lt` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_bit.Z.lt : spec.djinn_ghost_bit.Z → spec.djinn_ghost_bit.Z → Result Bool :=
  fun a b => ok (decide (a < b))

/-- ghost `Z::mul` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_bit.Z.mul :
  spec.djinn_ghost_bit.Z → spec.djinn_ghost_bit.Z → Result
    spec.djinn_ghost_bit.Z :=
  fun a b => ok (a * b)

/-- ghost `len` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_bit.len {T : Type _} : Slice T → Result spec.djinn_ghost_bit.Z :=
  fun s => ok (s.val.length : Int)

/-- ghost `Z::le` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_bit.Z.le : spec.djinn_ghost_bit.Z → spec.djinn_ghost_bit.Z → Result Bool :=
  fun a b => ok (decide (a ≤ b))

/-- ghost `Z::lit` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_bit.Z.lit : Std.I128 → Result spec.djinn_ghost_bit.Z :=
  fun x => ok x.val

/-- ghost `Z::eq` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_bit.Z.eq : spec.djinn_ghost_bit.Z → spec.djinn_ghost_bit.Z → Result Bool :=
  fun a b => ok (decide (a = b))

/-- ghost `Z::pow` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_bit.Z.pow :
  spec.djinn_ghost_bit.Z → spec.djinn_ghost_bit.Z → Result
    spec.djinn_ghost_bit.Z :=
  fun a e => if e < 0 then fail .panic else ok (a ^ e.toNat)

/-- ghost `Z::rem` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_bit.Z.rem :
  spec.djinn_ghost_bit.Z → spec.djinn_ghost_bit.Z → Result
    spec.djinn_ghost_bit.Z :=
  fun a b => if b = 0 then fail .panic else ok (a % b)

/-- ghost `Z::of_u8` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_bit.Z.of_u8 : Std.U8 → Result spec.djinn_ghost_bit.Z :=
  fun x => ok x.val

/-- ghost `at` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_bit.at {T : Type _} : Slice T → spec.djinn_ghost_bit.Z → Result T :=
  fun s i => if h : 0 ≤ i ∧ i.toNat < s.val.length then ok (s.val[i.toNat]'h.2) else fail .panic

/-- ghost `Z::div` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_bit.Z.div :
  spec.djinn_ghost_bit.Z → spec.djinn_ghost_bit.Z → Result
    spec.djinn_ghost_bit.Z :=
  fun a b => if b = 0 then fail .panic else ok (a / b)

/-- ghost `Z::sub` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_bit.Z.sub :
  spec.djinn_ghost_bit.Z → spec.djinn_ghost_bit.Z → Result
    spec.djinn_ghost_bit.Z :=
  fun a b => ok (a - b)

/-- ghost `Z::add` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_bit.Z.add :
  spec.djinn_ghost_bit.Z → spec.djinn_ghost_bit.Z → Result
    spec.djinn_ghost_bit.Z :=
  fun a b => ok (a + b)

/-- ghost `seq_eq` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_bit.seq_eq {T : Type _} : Slice T → Slice T → Result Bool :=
  fun a b => ok (decide (a.val = b.val))

/-- ghost `slice` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_bit.slice {T : Type _} :
  Slice T → spec.djinn_ghost_bit.Z → spec.djinn_ghost_bit.Z → Result (Slice T) :=
  fun s lo hi => if 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ (s.val.length : Int) then ok (Aeneas.Std.Slice.from ((s.val.drop lo.toNat).take (hi - lo).toNat) (by have := s.property; simp only [List.length_take, List.length_drop]; omega)) else fail .panic

/-- ghost `as_slice` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_bit.as_slice {T : Type _} : alloc.vec.Vec T → Result (Slice T) :=
  fun v => ok (alloc.vec.Vec.deref v)

/-- ghost `Z::of_u32` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_bit.Z.of_u32 : Std.U32 → Result spec.djinn_ghost_bit.Z :=
  fun x => ok x.val

/-- ghost `Z::of_usize` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_bit.Z.of_usize : Std.Usize → Result spec.djinn_ghost_bit.Z :=
  fun x => ok x.val

/-- ghost `is_some` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_bit.is_some {T : Type _} : Option T → Result Bool :=
  fun o => ok o.isSome

/-- ghost `unwrap` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_bit.unwrap {T : Type _} : Option T → Result T :=
  fun o => match o with | some v => ok v | none => fail .panic

/-- ghost `Z::ge` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_bit.Z.ge : spec.djinn_ghost_bit.Z → spec.djinn_ghost_bit.Z → Result Bool :=
  fun a b => ok (decide (a ≥ b))

