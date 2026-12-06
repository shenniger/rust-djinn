import Lake
open Lake DSL

require aeneas from "../../../../tools/aeneas/backends/lean"

package «checked-call» {}

@[default_target] lean_lib «CheckedCall» {}
