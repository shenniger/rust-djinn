# `cargo djinn optimize`

`optimize` hill-climbs on a workload under the verifier. Each round an agent
works on a copy of the crate (a jail), and the harness verifies its files and
measures them against the current state. A round that verifies and is better
by the acceptance rule becomes the new checkpoint. Anything else is reverted.
[FIRST_STEPS.md](FIRST_STEPS.md#measuring-and-optimising) walks through a
first run. This page is the reference. It covers the acceptance rules, the
statistics, and the interface an outside scheduler drives: one round at a
time, held for its decision, with JSON reports.

## Running it

```sh
cargo djinn optimize --cycles 5 --limit 20 --agent claude
```

`--cycles` and `--limit` count over the whole history in
`.djinnscratch/optimize.json`, so a restart resumes and never overspends. The
crate as it is (it must verify) is re-measured at every start. Ctrl-C stops
the agent and restores the checkpoint (`.djinnscratch/optimize/checkpoint/`).
A round that Ctrl-C cuts short before its verdict (while the agent runs, or
while its files are verified or measured) is recorded as `interrupted`
(exit 14 with `--round`), gets no post-mortem, returns its idea to the bank,
and does not count toward `--cycles`. A failed verify or measurement after a
Ctrl-C is never taken for a rejection.

Each start first confirms the crate with a full `verify`, unless the crate is
exactly the checkpoint that a verify already PASSed.
`.djinnscratch/optimize/verified.json` records such a PASS when the
checkpoint is written or restored. A later start skips the confirming verify
only when all of these are unchanged: the checkpoint's files, the report (its
evidence fingerprint and time), the specification and the sources the
verifier reads (`Cargo.toml`, `src/`, the solution, the specification files,
the Djinn dependencies' specifications), the toolchain, build flags and
workload, and the `cargo-djinn` binary. Any difference, or a missing or
unreadable record, verifies as before, and the start says why. The first
start of a history always verifies. Under `--paired` the baseline is itself
paired: the checkpoint against itself, through the same bench backend as the
rounds (a wrapper may serve paired jobs only), keeping the yardstick's side. A
start that skips the verify also skips that baseline: the checkpoint's latest
measurement stands in for it. That is the yardstick side of the last paired round, or the
candidate's side of the round that became the checkpoint. The verdict
compares the two sides of the round's paired measurement, so the baseline
only serves the prompt's timing.

| Option | |
|---|---|
| `--min-time S`, `--batches K`, `--jobs J` | how long each point is timed (default 5 s in 5 batches), and how many points at a time |
| `--threshold PCT` | the bar a round must clear (default 3%) |
| `--judge default\|weighted` | the acceptance rule (below) |
| `--weights FILE` | point classes and weights for the statistics (default: `bench-weights.tsv` in the crate, if present) |
| `--class-slack PCT` | `--judge weighted`: how much slower a class may be with confidence (default 1%) |
| `--agent codex\|claude\|omp\|agy`, `--model M`, `--effort E`, `--args "..."` | the agent |
| `--agent-cmd "CMD ARGS"` | a custom agent (see [Agents](#agents-and-credentials)) |
| `--agent-env KEY=VALUE`, `--agent-env-file FILE` | the agent's credentials and configuration |
| `--prompt TEXT`, `--prompt-file F` | extra instructions in every round's prompt |
| `--prompt-extra FILE` | notes appended to each round's prompt, re-read at the start of every round |
| `--bench-wrapper "CMD ARGS"` | the bench backend (see [Bench backends](#bench-backends)) |
| `--postmortem-agent`, `--ideator-agent`, ... | the post-mortem writer and the ideator (see `cargo djinn` usage) |
| `--paired`, `--rounds N` | measure each round against the checkpoint's runner, interleaved on pinned CPUs (see [Paired measurement](#paired-measurement)) |
| `--unpinned POINTS`, `--unpinned-rounds N`, `--unpinned-warmup W` | with `--paired`: also run these points without CPU pinning, reported apart (see [Unpinned runs](#unpinned-runs)) |
| `--max-minutes N` | the agent's time limit per round (fractions allowed); a round over it is interrupted and resumable |
| `--prompt-template FILE`, `--no-history` | replace the built-in round prompt; leave out the history (see [Prompt control](#prompt-control)) |
| `--round`, `--defer`, `--json` | one round, held for a decision, reported as JSON (see [Driving optimize from a scheduler](#driving-optimize-from-a-scheduler)) |
| `--round --resume` | continue a round a usage limit or the time limit cut short (see [Resuming a round](#resuming-a-round)) |

Numbers are parsed strictly: a value that does not parse or is out of range
is a usage error (exit 2), never a silent default. `--rounds`,
`--unpinned-rounds`, `--batches` and `--jobs` need at least 1,
`--unpinned-warmup` and `--cycles` 0 or more, `--threshold` and
`--class-slack` a non-negative percentage (`3` or `3%`). `--rounds` without
`--paired`, and `--weights` on an unpaired `bench`, are ignored with a
warning.

## Acceptance

A round must first verify: its files are synced into the crate and the full
`verify` runs. Then the workload is measured, and the judge compares the new
measurement against the current one.

**`--judge default`** applies one of three rules:

- **One timed workload:** at least `--threshold` faster. When the batches'
  spread (the interquartile range over the median) is larger than the
  threshold, the spread is the bar instead.
- **Several points without sizes,** or with all sizes equal: the summed time
  of the points improves by the bar. No single point may run more than 15%
  slower, or more than its noise if that is larger.
- **Points with sizes:** the trade-off curve must improve. This is the lower
  convex hull of (size, time). The new curve may be nowhere above the old
  one, and must be better at some point: faster at a matched size, or
  smaller at a matched time.

**`--judge weighted`** decides on the statistics below. It needs at least 3
samples per side (batches; paired: rounds), so a single batch never decides.
The lower bound of the overall gain must be at least `--threshold`. No class
may be slower with confidence by more than `--class-slack`, meaning even the
upper bound of its gain is below minus the slack. Without weights, every
point is its own class. Sizes may not grow at any point.

Use `--judge weighted` with `--paired`. Without it, the old side is the
run's baseline, measured at another time, and drift of the machine between
the two measurements is not in the interval. The verdict is then advisory:
the round's `advice` carries `"advisory": true` and a `note`, and the run
warns at its start.

With either judge, a result that might clear the bar on a longer measurement
is measured again with twice the batches (paired: twice the rounds) before
the verdict. Under the default judge that means it beats the threshold but
not the noise. Under the weighted judge it means the interval contains the
bar, or there were too few samples and the estimate clears it. The second
measurement is pooled with the first (their samples together), not put in
its place. Under the weighted judge the pooled result is judged at 97.5%
instead of 95%, so that the two looks together keep a false accept near 5%
(about 6% by simulation for a true gain exactly at the bar, against 8.5% for
two looks at 95%). The advice's `note` says when a result was pooled.

## Statistics

Every round prints these figures and records them, whichever judge decides.

- **Per point.** The gain is `1 - new median / old median`, with a one-sided
  95% interval.
- **Overall, summed** (no weights file): `1 - Σ new / Σ old`, the gain in the
  summed time. Long points count for more.
- **Overall, weighted** (with a weights file): `1 - exp(Σ w ln(new/old))`, a
  weighted geometric mean of the ratios. Every class has the same total
  weight, split equally among its points. A point's own weight overrides its
  share, in the same units (one class = 1). The weights are then normalised.
  The JSON also reports a gain and interval for every class.

The weights file has one line per point:
`point<TAB>class[<TAB>weight]`. Lines starting with `#`, and a header line
starting with `point`, are ignored. Points the file does not name are classes
of their own. A point listed twice is an error. A class whose points' own
weights add up to more than 1 draws a warning: its other points get nothing,
and the class weighs more than the others.

The intervals are Student-t intervals on a bootstrap standard error. Each
point's samples (batches; paired: rounds) are resampled per side, 2000 times,
from a fixed seed, so the same measurements always give the same interval.
The standard deviation of the resampled statistic (in ln ratio), times
`sqrt(n / (n - 1))` to undo the bootstrap's shrinkage of a small sample's
spread, is the standard error. The bounds are the estimate minus and plus the
95% quantile of Student's t with `n - 1` degrees of freedom, where `n` is the
fewest samples of any part of the statistic (`stats.samples`). A plain
percentile bootstrap of 3 rounds is far too narrow: at a true gain exactly
at the bar it cleared the bar about 15% of the time. `stats.interval` is
`"t"` for these intervals.

Unpaired, the two sides are timed separately. The interval therefore
reflects batch-to-batch noise, not drift of the machine between the two
measurements. On a loaded machine, use [paired measurement](#paired-measurement).

**Paired statistics** (`--paired`). Each round of each point gives a ratio,
candidate over yardstick. A point's estimate is the mean of the ln ratios
over its rounds. With several machine types (a wrapper reported them), it is
the mean over the types, which count equally. The bootstrap resamples rounds
within each point and type. The point's `old_ns` is the yardstick's median,
and its `new_ns` that times the estimated ratio. The summed and weighted
gains are formed from these as above. Under `--judge default`, the yardstick
side counts as the current timing with no spread, and the candidate side as
the yardstick's median times each round's ratio. The bar is then the
threshold, or the spread of the ratios if that is larger.

## Paired measurement

`--paired` (on `optimize` and `bench`) measures the candidate against a
yardstick runner instead of on its own:

- In `optimize`, the yardstick is the checkpoint's solution.
- In `bench --paired --against checkpoint|DIR`, it is the checkpoint's
  solution, or DIR (a solution directory, or a crate or jail holding one).

`bench --points 3,7` (paired or not) measures only those of the crate's
`bench_points`, for a quick look; `optimize` always measures every point.
Unpaired, the list is the runner's fourth argument (a bench wrapper receives
it after `<jobs>`); paired, it is the job's `points`.

Both runners are built from one build slot (`.djinnscratch/bench/slot`) with
their paths remapped, so the same code gives the same binary. The slot holds
the whole crate as the unpaired build sees it, `build.rs` and data files read
by `include_bytes!` or `include_str!` outside `src/` included. Left out are
`target/` and `.djinnscratch/` at the top, `.git/`, `.lake/` and
`node_modules/` at any depth. The manifest is the jail's (absolute paths),
`bench-data` is a link, and the solution is the runner's own. Files are
copied only when they changed, so cargo's fingerprints survive. Yardstick
runners are cached under `.djinnscratch/bench/yardsticks/<key>`. The key
covers the solution, everything the slot copies of the crate (`Cargo.toml`,
`Cargo.lock`, `build.rs`, `src/`, data files), and the parts of the held
round's toolchain fingerprint (see [Stale measurements](#driving-optimize-from-a-scheduler)):
`rustc -vV`, `cargo -V`, `RUSTFLAGS`, the release profile, the workload,
`--features` and `--no-default-features`, the runner's templates and
cargo-djinn's version, and the verifier's toolchain. A cached runner is
therefore never staler than `accept` allows. The protocol is `abba/1`:

- per point, on its own pinned physical core (with `taskset`; SMT siblings
  left idle; `--jobs` points at a time);
- `--rounds N` rounds (default 3) of yardstick, candidate, candidate,
  yardstick;
- each run lasts `--min-time` seconds in `--batches` batches, and its time
  is the median of those batches;
- each side's time in a round is the faster of its two runs, and the round's
  ratio is candidate over yardstick.

Machine drift between rounds cancels in the ratio. Each run reports its
output's size and hash; when a side's runs disagree for a point (over all
rounds and both runs of the side), a warning names the values and the point
carries `unstable_output: true`, with the first round's size and hash. A
difference in hash between the yardstick and the candidate is reported
(`hash`, `yard_hash`; `old_hash`, `new_hash` in the statistics) but not
judged: a faster encoder may produce other bytes. Only sizes are judged.
When a run fails at one
point, no further points are started, the other points stop after their
current run, and the job returns the error once every worker has finished.

### Unpinned runs

`--unpinned 3,7` (with `--paired`, on `optimize` and `bench`) also runs
points 3 and 7 without CPU pinning, after the pinned rounds, one point at a
time:

- `--unpinned-warmup W` rounds first, dropped (default 1);
- then `--unpinned-rounds N` rounds of yardstick, candidate, candidate,
  yardstick (default 5), timed as the pinned rounds are.

The rounds are reported per point under `unpinned` (machine type `local`),
apart from the pinned rounds. They are not part of `ratios`, the statistics
or the judge's verdict: a scheduler that keeps its own gate on unpinned
performance (a workload that scales with the machine, say) computes it from
them. The request travels in the paired job (`unpinned`), so a bench wrapper
can run those points on other machines. The re-measure of a borderline
result runs them again.

## Quality (lossy workloads)

A lossy workload trades output quality against size and time. Optimize
still judges time and size only, but every measurement reports each point's
quality, so a scheduler can gate on it. A workload with points reports
quality in one of two ways:

- its module defines `pub fn quality(id: usize) -> f64` (higher is better),
  which the generated runner calls;
- or the workload itself reads `DJINN_BENCH_METRICS` and, when it is set,
  prints a line `djinn-metric POINT NAME VALUE [size BYTES]` per point on
  standard output (`djinn-metric 12 psnr 38.4012 size 52113`). This suits a
  workload that computes the metric anyway, in a first-call check.

Both, like `pub fn output_hash`, are found in the workload module's code
with its comments removed: a mention in a comment turns nothing on.

Each runner (in paired mode, both) is then run once more, on this machine,
with `DJINN_BENCH_METRICS=1`: one untimed call per point, `--jobs` points
at a time. Quality is a function of the output, which does not depend on the
machine. When a line names a size, it must match the size the timed run
measured, or the figure is dropped with a warning. The yardstick's figures
are cached beside its runner. A paired bench wrapper may report the figures
itself (`quality`, `yard_quality` per point); only the missing ones are
measured here.

## The held-out set

`bench_heldout = "bench::workload_heldout"` names the same workload over inputs that no bench point uses;
`cargo djinn bench --heldout` measures it from the real crate (never from a jail), and `optimize` never does. Keep
everything the held-out workload alone reads out of the agent's reach with `heldout_paths` (relative to the crate):

```toml
[package.metadata.djinn]
bench_heldout = "bench::workload_heldout"
heldout_paths = ["heldout", "bench-data/heldout", "bench-data/heldout.tsv"]
```

A jail gets none of these paths: they are left out of its copy of `src/`, and its `bench-data` becomes a tree of
links to the rest of the crate's `bench-data` instead of one link to the whole. Put the held-out workload's code (its
input tables, file lists, paths) in a file outside `src/`, compiled only under `--cfg djinn_heldout`, which
`bench --heldout` adds to `RUSTFLAGS`:

```rust
// src/bench.rs
#[cfg(djinn_heldout)]
#[path = "../heldout/workload.rs"]
mod heldout;
#[cfg(djinn_heldout)]
pub use heldout::workload_heldout;
```

(`heldout/workload.rs` is a child module of `bench`: it reaches `bench`'s private items through `super::`.) A file
that mixes bench and held-out rows (a manifest) has to be split, so that the held-out rows live under a held-out path.
The jail only hides; an agent that can read the real crate by its absolute path can still read the held-out data,
which an operating-system sandbox around the agent (another user, bubblewrap) closes.

## Agents and credentials

`--agent claude|codex|omp|agy` runs that CLI in the jail with the verifier as an
MCP tool. `--agent-cmd "CMD ARGS"` (which implies `--agent custom`) runs any
command instead. The command:

- runs in the jail with the prompt on its standard input;
- edits the solution and proofs there (only those are taken back);
- writes its transcript to standard output, which goes to `agent.log`.

A custom agent gets no MCP server, post-mortem or ideator calls. Use it for a
scheduler's own agent wrapper, or for a deterministic stub in tests.

`--agent-env KEY=VALUE` (repeatable) and `--agent-env-file FILE` set
variables in the agent's environment. Use them for an API key, a token, or a
configuration directory such as `CLAUDE_CONFIG_DIR` or `CODEX_HOME`. The file
holds `KEY=VALUE` lines, with optional `export ` and quotes. The values are
never written to `run.sh`, the job record or any log. Prefer the file, since
command-line arguments are visible to other users in `ps`.

`--prompt-extra FILE` appends the file to each round's prompt, under
"Notes for this round". `optimize` re-reads the file at the start of every
round, so a scheduler can rewrite it between rounds. For `implement`, it is
appended to the task prompt.

## Bench backends

By default the generated runner runs on this machine.
`--bench-wrapper "CMD ARGS"` (or `DJINN_BENCH_WRAPPER`) runs it as
`CMD ARGS <runner> <min_time> <batches> <jobs>` instead. Examples:

- `taskset -c 3` pins the runner to a CPU;
- `ssh bench-host` runs it elsewhere (the runner is a self-contained release
  binary);
- a script that submits the runner to a pool of machines.

The last line of the wrapper's standard output must be the runner's JSON
report. The command-line flag applies to this process only. The environment
variable also reaches the agent's `./bench` in the jail.

### The paired wrapper contract

With `--paired`, the wrapper runs a whole paired measurement as one job:
`CMD ARGS --djinn-paired-job JOB.json`. The job file:

```json
{ "protocol": "abba/1",
  "yardstick": "/abs/path/yardstick-runner", "candidate": "/abs/path/candidate-runner",
  "min_time": 5.0, "batches": 5, "rounds": 3, "jobs": 4, "points": [1, 2, 3],
  "unpinned": { "points": [3], "rounds": 5, "warmup": 1 } }
```

`unpinned` is present only with `--unpinned`. A wrapper that does not
support it ignores it and reports no unpinned rounds.

Both runners are self-contained release executables that take
`<min_time> <batches> <jobs> <point>`. Each prints one JSON line:
`{"points":[{"id","iters","ns_per_iter":[...],"size","hash"}],"total_secs"}`.

The last line of the wrapper's standard output must be the result:

```json
{ "points": [
  { "id": 1,
    "yard_ns": [102.1, 101.7, 103.0], "cand_ns": [91.0, 90.8, 92.2],
    "types": { "c7i": { "yard_ns": [...], "cand_ns": [...] },
               "c7a": { "yard_ns": [...], "cand_ns": [...] } },
    "size": 1234, "yard_size": 1250,
    "hash": "00ab...16 hex", "yard_hash": "00ab...",
    "iters": 4096,
    "quality": 38.4, "yard_quality": 38.6,
    "unpinned": { "c7i": { "yard_ns": [...], "cand_ns": [...] } } } ] }
```

In the result:

- `yard_ns` and `cand_ns` hold one entry per round, matched by position.
- With machine types, give `types` instead (or as well). Then `yard_ns` and
  `cand_ns` may be empty.
- `size`, `hash` and `iters` are optional. A hash is 16 hex digits in a
  string.
- `quality` and `yard_quality` are optional; the missing ones are measured
  locally (see [Quality](#quality-lossy-workloads)).
- `unpinned` holds the job's unpinned points' rounds, per machine type, in
  the same form as `types`. Leave it out if the job has no `unpinned`.

`cargo djinn paired-job JOB.json` runs a job here and prints exactly this
result (one type, no `types`). A remote wrapper can therefore copy the two
runners and the job file to another machine, run `cargo djinn paired-job`
there with the paths rewritten, and print its output. A fleet backend can
run the job on several machine types and merge the per-type rounds under
`types`.

## Prompt control

`--prompt-template FILE` replaces the built-in round prompt. The file is text
with `{{placeholder}}`s. It is checked when `optimize` starts: an unknown
placeholder is an error. It is re-read at every round.

| Placeholder | Value |
|---|---|
| `{{default}}` | the built-in round prompt in full |
| `{{head}}` | the built-in prompt's main part: role, workload, timing, acceptance rule, toolbox, hand-over rules |
| `{{backend}}`, `{{crate}}` | Aeneas or Verus; the crate's name |
| `{{solution_dir}}`, `{{proof_main}}`, `{{proof_helpers}}`, `{{spec}}` | the crate paths the agent works with, relative to the jail |
| `{{workload_path}}`, `{{workload_source}}` | the workload function's path and its module's source |
| `{{goal}}` | what better means for this workload |
| `{{timing}}`, `{{bench_summary}}`, `{{bench_table}}` | the current timing: summary line and per-point table; each alone |
| `{{acceptance}}`, `{{threshold}}`, `{{min_time}}` | the acceptance rule in words; the bar in percent; seconds per point |
| `{{toolbox}}` | the toolbox table |
| `{{idea}}` | the ideator's suggested direction, as a section (empty without one) |
| `{{history}}`, `{{attempts}}`, `{{postmortems}}` | the earlier attempts and post-mortems; each section alone |
| `{{baseline}}` | the timing before any attempt |
| `{{previous_analysis}}` | the note about `PREVIOUS_ANALYSIS.md` (empty without one) |
| `{{extra}}`, `{{notes}}` | the `--prompt`/`--prompt-file` text; the `--prompt-extra` text |
| `{{cycle}}` | the round's number |

`--no-history` leaves out the earlier attempts, the post-mortems and the
previous round's hand-over (no `PREVIOUS_ANALYSIS.md` in the jail). In a
template, `{{history}}`, `{{attempts}}`, `{{postmortems}}` and
`{{previous_analysis}}` are then empty. A scheduler that keeps its own
history can pass it through `--prompt-extra` and `{{notes}}`.

## Resuming a round

A round can be cut short in two ways, and both leave it resumable:

- the agent stops on an API error, such as a usage limit (exit 5);
- `--max-minutes` expires (exit 14).

The jail and the agent's session id are recorded in
`.djinnscratch/optimize/resumable.json`. The round's JSON carries them as
`round.resume`, and `status --json` as `resumable`. The crate stays at the
checkpoint.

`cargo djinn optimize --round --resume` continues that round (`--resume`
implies `--round`):

- It runs in the same jail, with the files as the agent left them.
- It continues the same session where there is one: Claude Code is started
  with `--resume <session>` and told to continue. A custom agent gets the
  session in `DJINN_RESUME_SESSION`, and reports one by printing a JSON line
  with a `session_id` field.
- Without a session, a fresh session gets the round's prompt again.
- The credentials and other options given now apply, for example another
  `--agent-env-file` after a usage limit. Claude Code keeps a session's
  transcript in its configuration directory, so a resume whose
  `--agent-env-file` sets another `CLAUDE_CONFIG_DIR` than the round's
  probably cannot `--resume` the session there. Give the new account the same
  configuration directory, or expect a fresh session.
- `--max-minutes` on a resume caps the round's agent time over all its runs:
  the run gets what is left after `elapsed_secs` in `resumable.json`. A round
  that has used all of it is refused (exit 1); give a larger `--max-minutes`
  or run a new round. Without `--max-minutes` the resumed run has no limit.

The resumed round then ends like any other: accepted, rejected, held with
`--defer`, or cut short again. Its record counts `resumes`, and its cost and
tokens cover every run. Ctrl-C during a resumed run (while its agent runs)
keeps the round resumable: `resumable.json` is updated with that run's cost,
tokens, time and session, so a later resume loses none of them. Its
`reason` is then `interrupted` (the detail names the first cause), so a
driver that resumes time-limited rounds by itself leaves it alone. The
resumable round's jail is not pruned.

Two conditions refuse or discard a resume:

- If the checkpoint changed since the round was cut short, `--resume`
  refuses with exit 13 (stale `checkpoint`).
- A new round without `--resume` discards the resumable round.

Resuming a session works for `claude`, `agy` (its conversation, with
`--conversation`) and custom agents. Codex and omp
rounds are continued in a fresh session in the same jail: the recorded
`session_id` (for Codex, its thread id) is dropped, and so is any session
when the resume runs another agent than the round did. The start says so.

### Antigravity (`--agent agy`)

`agy` runs headless with its NDJSON event stream: the prompt goes in on its
standard input as one `stream-json` message (`PROMPT.md.jsonl` beside
`PROMPT.md`), the events go to `agent.log`. `--no-server` keeps its language
server, which runs the tools, inside the run's process group. Two files in the
jail's `.agents/` configure it, rewritten before every start: `mcp_config.json`
(the djinn server of `.mcp.json`, with a 2-hour tool timeout instead of agy's
180 s) and `djinn-settings.json` (`--settings`: accept-edits mode, the jail's
permission list as `command(...)`, `write_file(...)` and `mcp(djinn/*)`
rules, agy's own terminal sandbox off, the jail trusted). A headless agy
refuses whatever no rule allows. agy matches a `regex:` rule word by word, so
a Claude Code pattern with an option anywhere among the arguments
(`find *-exec*`, `sort *--compress-program*`) becomes one rule per position,
up to 24 words before the option. `--yolo` passes
`--dangerously-skip-permissions` (not under `DJINN_NO_LOCAL_RUNS`).
`--model` takes agy's names (`agy models`), `--effort` its levels; most names
carry their effort (`gemini-4-neon-high`) and agy refuses a different
`--effort` with them, so with such a name `--effort` is dropped (a warning
says so).

agy reports tokens, not money: a round records its tokens and no cost (a price
in `[package.metadata.djinn.prices]` matching the model gives an estimate,
which `--limit` then counts). The post-mortem and the ideator run agy
read-only (no command, edit, MCP tool or web access), bounded by
`--print-timeout`. agy keeps its sign-in and its conversations under
`~/.gemini/antigravity-cli` and `~/.config/antigravity`: a sandbox that runs
it needs both, writable (agy's file tools never read the sign-in, but a shell
command the permission list allows, `cat`, can: give a sandboxed agent a copy
of its own), and a resumed round needs the same directory as the
interrupted run (another account through a copy of that directory works,
another `$HOME` does not find the conversation).

## Driving optimize from a scheduler

An outside scheduler can own the policy: which agent runs, how often, on
what budget, and whether a round lands. It drives `optimize` one round at a
time:

```sh
cargo djinn optimize --round --defer --json --agent-cmd ./my-agent --prompt-extra focus.md
# exit 11: the round is held; read its JSON (verdict advice, gain and interval, per-point stats, cost)
cargo djinn optimize accept --json   # land it: verify the jail against the checkpoint, checkpoint it
cargo djinn optimize reject --json   # or discard it
```

- **`--round`** runs exactly one round, then exits. The round's outcome is
  the exit status. `--cycles` is ignored. `--limit` still counts over the
  history.
- **`--defer`** holds a round instead of accepting or rejecting it, once the
  round has verified and been measured. The judge's verdict is recorded as
  advice. The crate is reverted to the checkpoint. The record goes to
  `.djinnscratch/optimize/pending.json`. The jail is kept, and is not pruned
  while the round is held. A round that does not verify is still rejected,
  since nothing could accept it. Without `--round`, a `--defer` run ends at
  its first held round.
- **`optimize accept`** lands the held round as an accepted round would land.
  The jail's files are synced into the crate and the full `verify` runs
  against the checkpoint. On PASS the files become the checkpoint, and the
  history records the round as accepted. If the round no longer verifies, it
  stays held and the crate goes back to the checkpoint (exit 1). Landing is
  transactional: the new checkpoint is written beside the old one and
  swapped in by renames. If it cannot be written, the old checkpoint is
  unchanged, the crate goes back to it, and the round stays held (exit 1), so
  a retry of `accept` (or a `reject`) works.
- **`optimize reject`** discards the held round. The crate is already at the
  checkpoint. A record that cannot be read (corrupt, or truncated) is
  discarded too: it is moved as it is to
  `.djinnscratch/optimize/held/unreadable-<time>-rejected.json`, so a bad
  record never blocks the loop. `pending` and `accept` say so (exit 1).
- **`optimize pending`** prints the held round.

`accept` and `reject` archive the record under
`.djinnscratch/optimize/held/<cycle>-accepted.json` or `-rejected.json`.
The archive copy is written first; `pending.json` is removed only after
that succeeded.

**One held round at a time.** While a round is held, the following commands
refuse with exit 12:

- `optimize`, with or without `--round`;
- `implement`;
- `clean`, including `--restore`.

Any of them would move the checkpoint under the held round.

**Stale measurements.** `accept` refuses with exit 13 when what was measured
has changed, and names what changed:

| `stale[].what` | meaning |
|---|---|
| `checkpoint` | the checkpoint is not the one the round was measured against |
| `solution` | the crate's solution or proofs differ from the checkpoint the round left them at (a manual edit) |
| `candidate` | the jail's solution or proofs changed after they were measured, or the jail is gone |
| `workload` | the workload's own code or the crate's other inputs changed: `Cargo.toml`, `Cargo.lock`, `src/`, `build.rs` and other files the build slot copies (the Djinn work directory aside), a Djinn dependency, or `bench-data` (by name, size and modification time). Not checked for records of older versions. |
| `toolchain` | `rustc -vV`, `cargo -V`, `RUSTFLAGS`, the release profile, the workload's definition, `--features` / `--no-default-features` (part `features`), the generated runner's templates or cargo-djinn's version (part `runner`), or the verifier's toolchain (Lean's `lean-toolchain`, the Charon and Aeneas binaries; or the Verus binary) changed. The detail names the parts. A record from an older cargo-djinn is compared on the parts it has. |

Each fingerprint is an FNV-1a hash over relative paths and contents, the same
wherever the files are. A stale round is best rejected: the next round
re-measures.

### Exit statuses

| Code | `optimize --round` | `accept` | `reject` | `pending` |
|---|---|---|---|---|
| 0 | accepted | landed | discarded | nothing held |
| 1 | error | error (the round stays held) | error | unreadable record |
| 2 | bad command line | bad command line | bad command line | bad command line |
| 5 | the agent stopped on an API error (a usage limit); resumable | | | |
| 10 | rejected (did not verify, not better, the agent failed) | | | |
| 11 | held (`--defer`) | | | a round is held |
| 12 | refused: a round is held | | | |
| 13 | `--resume`: refused, the checkpoint moved | refused: stale measurement | | |
| 14 | interrupted (Ctrl-C, while the agent ran or during the verify or a measurement; or `--max-minutes`: then resumable) | | | |
| 15 | `--resume`: nothing to resume | nothing held | nothing held | |

`implement` and `clean` also exit 12 while a round is held. Plain `optimize`
(without `--round`) keeps its old statuses: 0 if some round was ever
accepted, 1 if none was, and 5 on an API error. It adds 11 for a run ended
by a held round and 12 for a refusal.

### JSON

`--json` prints one object on standard output. Progress still goes to
standard error.

```json
{
  "schema": "cargo-djinn.optimize/1",
  "command": "round",            // round | pending | accept | reject
  "outcome": "held",             // accepted | rejected | held | refused_pending | refused_stale |
                                 // interrupted | api_error | nothing_held | none_held | discarded |
                                 // nothing_to_resume | error
  "exit_code": 11,
  "message": "round 3: held (advice: accepted (4.1% better))",
  "round": {
    "cycle": 3, "job": "20261207-164749-opt3-custom", "jail": "/.../.djinnscratch/jails/...",
    "agent": "custom", "model": null,
    "verdict": "held (advice: accepted (4.1% better))",  // as the history records it
    "held": true, "held_at": 1796662111,
    "advice": { "accept": true, "verdict": "accepted (4.1% better)", "gain": 0.041,
                "judge": "default", "threshold": 0.03 },
    "stats": {
      "method": "summed",        // or "weighted"
      "gain": 0.041, "lo": 0.032, "hi": 0.049, "confidence": 0.95, "resamples": 2000,
      "points": [ { "id": 0, "class": "point 0", "weight": 1.0, "old_ns": 61499.5, "new_ns": 58978.0,
                    "old_size": null, "new_size": null, "gain": 0.041, "lo": 0.032, "hi": 0.049,
                    "old_spread": 0.009, "new_spread": 0.008, "old_batches": 5, "new_batches": 5 } ],
      "classes": []              // weighted: { "class", "weight", "gain", "lo", "hi" } per class
    },
    "baseline": { "median_ns": 61499.5, "ns_per_iter": [...], "points": [...], ... },
    "candidate": { ... },
    "cost": { "usd": 1.23, "estimate": false, "tokens_in": 120000, "tokens_out": 9000, "elapsed_secs": 840 },
    "fingerprints": { "checkpoint": "5057599d0748ab74", "solution": "5057599d0748ab74",
                      "candidate": "bda0c2566256bf8f", "toolchain": "fa60f975c1f642a6",
                      "workload": "0c1d5e7a9b3f2468",
                      "toolchain_parts": { "rustc": "...", "cargo": "...", "lean": "...", ... } }
  },
  "stale": [],                   // accept refused as stale: { "what", "detail" } per change
  "optimize": { "baseline_ns": ..., "current_ns": ..., "speedup": ..., "attempts": 3,
                "accepted": 1, "spent_usd": 2.5 }   // from `optimize` only
}
```

In this object:

- `advice` is missing for a round that was never judged, for example one
  that did not verify.
- `stats`, `baseline` and `candidate` are missing for a round that was never
  measured.
- `fingerprints` are taken when the round ends. After `accept`, they describe
  the new checkpoint.
- A number that has no finite value is `null` (JSON has no NaN or infinity).
  The harness avoids producing them: a point without samples on a side is
  left out of the statistics, a class whose points all weigh 0 has no entry
  in `classes`, nothing to compare gives a gain of 0, and an empty side has
  zero times. A reader should still accept `null` for any float.

**Additions within `cargo-djinn.optimize/1`.** These fields are all optional,
so a reader of the first version can ignore them.

- `round.resume`, for a round cut short (exit 5 or 14):
  `{ "cycle", "job", "jail", "agent", "model", "session_id", "reason"
  ("api_error" | "time_limit" | "interrupted", the last for Ctrl-C during a
  resumed run), "detail", "cost_usd", "tokens_in",
  "tokens_out", "elapsed_secs", "resumes", "idea_id", "checkpoint",
  "suspended_at" }`.
- `round.resumes`: how often the round was continued.
- On every measured point (`round.baseline.points[]` and
  `round.candidate.points[]`):
  - `ns_per_iter`: every sample (the batches; paired: the candidate's time
    per round);
  - `size` and `hash` (16 hex digits) when the workload reports them;
  - paired only: `yard_ns` (the yardstick's time per round), `ratios`
    (candidate over yardstick per round, over every machine type),
    `yard_size`, `yard_hash`, and `types` (`{ "<type>": { "yard_ns",
    "cand_ns" } }`) when a wrapper reported machine types.
- On measured points, when the workload reports quality: `quality`, and
  paired: `yard_quality`. The measurement then carries
  `quality: { "metric", "source", "how" }`: the metric's name (`psnr`, or
  `quality` for `pub fn quality`), the source (`quality_fn`, `metric_lines`,
  or `wrapper` when the bench wrapper reported every figure), and how it was
  obtained, in words.
- Paired with `--unpinned`: per point, `unpinned` (`{ "<type>": { "yard_ns",
  "cand_ns" } }`, type `local` when run here) for the unpinned points, and on
  the measurement `unpinned: { "points", "rounds", "warmup" }`, the request.
- `round.candidate.paired: true` marks a paired round. `round.candidate` is
  then the full paired measurement, and `round.baseline` the yardstick's
  side in the unpaired form.
- On each point of `round.stats.points[]`:
  - `old_hash`, `new_hash`;
  - `old_q` and `new_q`: min, 25%, median, 75%, max of each side's samples;
  - paired only: `rounds`, `ratio_q`, and `types`, which gives per machine
    type `{ "machine_type", "rounds", "gain", "lo", "hi", "yard_q",
    "cand_q" }`;
  - `old_quality` and `new_quality`, when the workload reports quality.
- `round.fingerprints.workload`, and the `stale[].what` value `workload`.
- `round.stats.paired`.
- `round.stats.interval` (`"t"`: Student's t on the bootstrap standard
  error) and `round.stats.samples` (the fewest samples of any part of the
  statistic).
- `round.advice.advisory` (`true` for `--judge weighted` without `--paired`)
  and `round.advice.note` (why it is advisory, or that a borderline result
  was re-measured and pooled).
- On measured points, `unstable_output: true` when a runner reported
  different sizes or hashes for the point across its runs.
- `status --json`: `resumable`.

**`cargo djinn bench --json`** prints
`{ "schema": "cargo-djinn.bench/1", "ok": true, "paired": false, "line",
"measurement" }`. With `--paired`, it also carries `"against": DIR` and
`"stats"` (the paired statistics, as `round.stats`). On an error it prints
`{ "schema", "ok": false, "error" }` and exits 1. A scheduler can take its
own baseline with `bench --json`, or compare any two solutions with
`bench --paired --against DIR --json`.

`cargo djinn status --json` reports the state for a scheduler:

- the last verify (`pass`, `stage`, unimplemented functions, whether the
  files still match the report);
- the optimize history in brief;
- the checkpoint's and the crate's fingerprints;
- the held round (or `null`);
- the resumable round (or `null`);
- the agent jobs.

### Testing a scheduler without an LLM

A stub agent that edits the solution deterministically exercises the whole
loop:

```sh
cat > stub.sh <<'EOF'
#!/bin/bash
cat > /dev/null                                  # the prompt
echo "// stub $(date +%s%N)" >> djinn/solution/mod.rs
EOF
chmod +x stub.sh
cargo djinn optimize --round --defer --json --agent-cmd ./stub.sh --min-time 0.5
```

`rust-djinn/cargo-djinn/tests/cli_held.rs` tests the refusals, `pending`,
`reject`, stale `accept`, the JSON and the exit statuses on a crate with no
verifier. `tests/cli_bench.rs` tests `bench --json`, and
`bench --paired --against`, both here and through a wrapper that reports
two machine types, quality from `pub fn quality` and from `djinn-metric`
lines, and `--unpinned` here and through a wrapper. Two ignored tests in `cli_held.rs` run the whole loop with
stub agents on a scratch copy of a verified crate:

- `round_defer_accept_reject` covers `--defer`, `accept` and `reject`;
- `paired_time_limit_resume_template` covers `--paired`, `--max-minutes`,
  `--resume` after the time limit and after a usage limit,
  `--prompt-template` and `--no-history`.

Run them with:

```sh
DJINN_E2E_CRATE=<scratch copy> cargo test -p cargo-djinn --test cli_held -- --ignored
```

To simulate a usage limit, a stub prints a Claude-style result line:
`{"type":"result","is_error":true,"result":"You have hit your limit","session_id":"S1"}`.
