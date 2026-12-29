import Lake
open Lake DSL

require aeneas from "../../../../../tools/aeneas/backends/lean"
require anneal from ".lake/anneal"

package «clampdemo» {}

@[default_target] lean_lib «ClampDemo» {}
