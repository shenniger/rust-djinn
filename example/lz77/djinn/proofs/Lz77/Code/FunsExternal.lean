-- Written by `cargo djinn` from its model library (DESIGN.md §6): trusted Lean models
-- of standard-library items Aeneas has no model for. Regenerated on every verify.
module
public import Aeneas
public import Lz77.Code.Types
public import Lz77.Vocab
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false
set_option linter.style.whitespace false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option maxHeartbeats 1000000

open Lz77
open scoped Classical

/-- ghost `len` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_copies.len {T : Type _} : Slice T → Result spec.djinn_ghost_copies.Z :=
  fun s => ok (s.val.length : Int)

/-- ghost `Z::add` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_copies.Z.add :
  spec.djinn_ghost_copies.Z → spec.djinn_ghost_copies.Z → Result
    spec.djinn_ghost_copies.Z :=
  fun a b => ok (a + b)

/-- ghost `Z::le` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_copies.Z.le : spec.djinn_ghost_copies.Z → spec.djinn_ghost_copies.Z → Result Bool :=
  fun a b => ok (decide (a ≤ b))

/-- ghost `Z::lit` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_copies.Z.lit : Std.I128 → Result spec.djinn_ghost_copies.Z :=
  fun x => ok x.val

/-- ghost `Z::sub` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_copies.Z.sub :
  spec.djinn_ghost_copies.Z → spec.djinn_ghost_copies.Z → Result
    spec.djinn_ghost_copies.Z :=
  fun a b => ok (a - b)

/-- ghost `Z::of_u8` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_copies.Z.of_u8 : Std.U8 → Result spec.djinn_ghost_copies.Z :=
  fun x => ok x.val

/-- ghost `at` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_copies.at {T : Type _} : Slice T → spec.djinn_ghost_copies.Z → Result T :=
  fun s i => if h : 0 ≤ i ∧ i.toNat < s.val.length then ok (s.val[i.toNat]'h.2) else fail .panic

/-- ghost `Z::eq` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_copies.Z.eq : spec.djinn_ghost_copies.Z → spec.djinn_ghost_copies.Z → Result Bool :=
  fun a b => ok (decide (a = b))

/-- ghost `Z::of_u32` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_copies.Z.of_u32 : Std.U32 → Result spec.djinn_ghost_copies.Z :=
  fun x => ok x.val

/-- ghost `slice` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_copies.slice {T : Type _} :
  Slice T → spec.djinn_ghost_copies.Z → spec.djinn_ghost_copies.Z → Result
    (Slice T) :=
  fun s lo hi => if 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ (s.val.length : Int) then ok (Aeneas.Std.Slice.from ((s.val.drop lo.toNat).take (hi - lo).toNat) (by have := s.property; simp only [List.length_take, List.length_drop]; omega)) else fail .panic

/-- ghost `seq_eq` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_copies.seq_eq {T : Type _} : Slice T → Slice T → Result Bool :=
  fun a b => ok (decide (a.val = b.val))

/-- ghost `as_slice` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_copies.as_slice {T : Type _} : alloc.vec.Vec T → Result (Slice T) :=
  fun v => ok (alloc.vec.Vec.deref v)

/-- ghost `own` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_copies.own {T : Type _} : T → Result T :=
  fun x => ok x

/-- ghost `eq` -/
@[djinn_leaves] noncomputable def spec.djinn_ghost_copies.eq {T : Type _} : T → T → Result Bool :=
  fun a b => ok (decide (a = b))

