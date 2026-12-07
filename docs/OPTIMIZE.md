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

| Option | |
|---|---|
| `--min-time S`, `--batches K`, `--jobs J` | how long each point is timed (default 5 s in 5 batches), and how many points at a time |
| `--threshold PCT` | the bar a round must clear (default 3%) |
| `--judge default\|weighted` | the acceptance rule (below) |
| `--weights FILE` | point classes and weights for the statistics (default: `bench-weights.tsv` in the crate, if present) |
| `--class-slack PCT` | `--judge weighted`: how much slower a class may be with confidence (default 1%) |
| `--agent codex\|claude\|omp`, `--model M`, `--effort E`, `--args "..."` | the agent |
| `--agent-cmd "CMD ARGS"` | a custom agent (see [Agents](#agents-and-credentials)) |
| `--agent-env KEY=VALUE`, `--agent-env-file FILE` | the agent's credentials and configuration |
| `--prompt TEXT`, `--prompt-file F` | extra instructions in every round's prompt |
| `--prompt-extra FILE` | notes appended to each round's prompt, re-read at the start of every round |
| `--bench-wrapper "CMD ARGS"` | the bench backend (see [Bench backends](#bench-backends)) |
| `--postmortem-agent`, `--ideator-agent`, ... | the post-mortem writer and the ideator (see `cargo djinn` usage) |
| `--round`, `--defer`, `--json` | one round, held for a decision, reported as JSON (see [Driving optimize from a scheduler](#driving-optimize-from-a-scheduler)) |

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

**`--judge weighted`** decides on the statistics below. The lower bound of the
overall gain must be at least `--threshold`. No class may be slower with
confidence by more than `--class-slack`, meaning even the upper bound of its
gain is below minus the slack. Without weights, every point is its own class.
Sizes may not grow at any point.

With either judge, a result that might clear the bar on a longer measurement
is measured again with twice the batches before the verdict. Under the
default judge that means it beats the threshold but not the noise. Under the
weighted judge it means the interval contains the bar.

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
of their own.

The intervals come from a bootstrap. Each point's batches are resampled per
side, 2000 times, from a fixed seed, so the same measurements always give the
same interval. The two sides are timed separately. The interval therefore
reflects batch-to-batch noise, not drift of the machine between the two
measurements. On a loaded machine, measure with more batches or pin the
runner through a [bench backend](#bench-backends).

## Agents and credentials

`--agent claude|codex|omp` runs that CLI in the jail with the verifier as an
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
  stays held and the crate goes back to the checkpoint (exit 1).
- **`optimize reject`** discards the held round. The crate is already at the
  checkpoint.
- **`optimize pending`** prints the held round.

`accept` and `reject` archive the record under
`.djinnscratch/optimize/held/<cycle>-accepted.json` or `-rejected.json`.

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
| `toolchain` | `rustc -vV`, `cargo -V`, `RUSTFLAGS`, the release profile, the workload's definition, or the verifier's toolchain (Lean's `lean-toolchain`, the Charon and Aeneas binaries; or the Verus binary) changed. The detail names the parts. |

Each fingerprint is an FNV-1a hash over relative paths and contents, the same
wherever the files are. A stale round is best rejected: the next round
re-measures.

### Exit statuses

| Code | `optimize --round` | `accept` | `reject` | `pending` |
|---|---|---|---|---|
| 0 | accepted | landed | discarded | nothing held |
| 1 | error | error (the round stays held) | error | unreadable record |
| 2 | bad command line | bad command line | bad command line | bad command line |
| 5 | the agent stopped on an API error (a usage limit) | | | |
| 10 | rejected (did not verify, not better, the agent failed) | | | |
| 11 | held (`--defer`) | | | a round is held |
| 12 | refused: a round is held | | | |
| 13 | | refused: stale measurement | | |
| 14 | interrupted (Ctrl-C) | | | |
| 15 | | nothing held | nothing held | |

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
                                 // interrupted | api_error | nothing_held | none_held | discarded | error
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

`cargo djinn status --json` reports the state for a scheduler:

- the last verify (`pass`, `stage`, unimplemented functions, whether the
  files still match the report);
- the optimize history in brief;
- the checkpoint's and the crate's fingerprints;
- the held round (or `null`);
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
verifier. It also holds an ignored test of the whole loop:
`DJINN_E2E_CRATE=<scratch copy of a verified crate> cargo test -p cargo-djinn
--test cli_held -- --ignored`.
