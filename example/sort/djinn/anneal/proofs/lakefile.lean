import Lake
open Lake DSL

require aeneas from "../../../../../tools/aeneas/backends/lean"
require anneal from ".lake/anneal"

package «sortprog» {}

@[default_target] lean_lib «SortProg» {}
