-- Written by `cargo djinn` from its model library (DESIGN.md §6): trusted Lean models
-- of standard-library items Aeneas has no model for. Regenerated on every verify.
module
public import Aeneas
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

/-- the ghost `Z`: mathematical integers -/
@[djinn_leaves] abbrev spec.djinn_ghost_checked_div.Z : Type := _root_.Int

/-- the ghost `Z`: mathematical integers -/
@[djinn_leaves] abbrev spec.djinn_ghost_pick.Z : Type := _root_.Int

