//! `cargo djinn` — the Djinn driver (Lean/Aeneas, Verus or Rocq/Aeneas, `--backend`).
//!
//! expand               read the specification from the crate's expansion (djinn-expand) and say what macros add
//! translate            emit the trusted Lean files and the harness guide
//! mirror               (Rocq) generate the Rust types of `[package.metadata.djinn.mirror]`
//! verify [--jail DIR]  the whole gate; exit 0 iff PASS, 3 if only the specification
//!                      is verified (some `fn` not implemented yet), 1 otherwise
//! implement [opts]     run Claude Code or Codex in a jail against the verifier
//! status               declarations implemented/proved, agent jobs, cost
//! optimize [opts]      hill-climb on the workload; --round [--defer] for one round, accept|reject|pending for a held one
//! clean                archive solution + proofs in .djinnscratch/backup/, remove the derived files
//! clean --restore [ID] bring a backup (from `clean` or `-B`) back and verify it
//! guide                print GUIDE.md
//! mcp --jail DIR       the MCP server the agents call (internal)

use cargo_djinn::config::{load_config_with_features, Backend};
use cargo_djinn::{agent, bench, guide, held, mcp, optimize, smoke, status, verify};
use std::path::PathBuf;
use std::process::ExitCode;

/// `verify`'s exit status when only the specification is verified.
const SPEC_ONLY: u8 = 3;

fn usage() -> ExitCode {
    eprintln!(
        "usage: cargo djinn <command> [--manifest-path Cargo.toml] [--backend lean|verus|rocq] [--no-default-features] [--features LIST]
  --backend lean|verus|rocq                    the verifier: Lean over the Aeneas model (default), Verus, or
                                               Rocq over the Aeneas model (docs/ROCQ.md);
                                               also DJINN_BACKEND, [package.metadata.djinn] backend, else
                                               the backend of the last report
  --no-default-features / --features LIST      verify/implement a specific Cargo feature profile (non-default
                                               feature sets use djinn/profiles/<profile>/{{solution,proofs,report.toml}})
  expand [--show NAME]                         the specification as rustc expands it, declarations macros produce
                                               included (needs djinn-expand; see docs/implementation-notes/MACROS.md); --show: one
                                               declaration as verified, and where it comes from
  translate
  mirror                                       (Rocq) generate the Rust types `[package.metadata.djinn.mirror]` asks
                                               for from the compiled Rocq library (verify does this too; docs/ROCQ.md)
  verify [--jail DIR]                          exit status: 0 PASS, 1 FAIL, 3 specification verified
                                               but some fn not implemented yet (not a PASS)
  verify --quick [--jail DIR]                  NON-AUTHORITATIVE pre-check (Lean): up to lake build only, Charon/Aeneas
                                               skipped when sources are unchanged; no axiom audit, report.toml untouched
                                               (with DJINN_AUDIT_KERNEL=1: also the audit's statements phase, which
                                               replaces the Obligations.lean build as the statement check)
  verify --quick --only LIST [--jail DIR]      NON-AUTHORITATIVE compartment check (Lean): as --quick, but `lake build` of
                                               only these modules (comma-separated; `Proofs.X` = <NS>.Proofs.X)
                                               and what they import; also DJINN_QUICK_ONLY=LIST
  verify --no-replay [--jail DIR]              NON-AUTHORITATIVE full check (Lean): everything verify runs, the audit's
                                               statements phase included (sorry, axioms, statement mismatches), but no
                                               kernel replay; report.toml untouched. For intermediate checks: the
                                               harness's own verify always replays
  implement [--agent codex|claude|omp|agy|custom] [--background] [-B|--reimplement] [--yolo] [--model M] [--effort E]
            [--limit USD] [--max-budget-usd N] [--args \"...\"] [--prompt TEXT | --prompt-file F] [--prompt-extra F]
            (reuses existing solution/proofs and only completes what is missing; -B starts over)
  agent selection (implement, optimize):
    --agent-cmd \"CMD ARGS\"                     a custom agent (implies --agent custom): run in the jail, the prompt
                                               on stdin, its output the transcript; no MCP server, no post-mortem
    --agent-env KEY=VALUE                      set in the agent's environment (repeatable): credentials, a config dir
    --agent-env-file FILE                      KEY=VALUE lines, the same (values never logged)
  status [--local] [--json]                    declarations implemented/proved per the last report, agent jobs, cost;
                                               --local also runs the verifier on the files as they are (Verus: slow);
                                               --json: the report, the optimize history, the held round, the jobs
  clean                                        archive solution and proofs in .djinnscratch/backup/<time>/, remove derived files
  clean --restore [ID]                         bring a backup back (the latest, or ID from --list) and verify it
  clean --list                                 the backups and what they hold
  guide
  bench [--min-time S] [--batches K] [--jobs J] time the workload named by [package.metadata.djinn] bench
                                               (with bench_points: every point, J at a time; default 4)
  bench --json                                 the measurement as JSON (every batch, sizes, output hashes, quality)
                                               quality: a workload with points whose module defines
                                               `pub fn quality(id: usize) -> f64`, or prints `djinn-metric POINT NAME
                                               VALUE [size BYTES]` lines under DJINN_BENCH_METRICS (docs/implementation-notes/OPTIMIZE.md)
  bench --points LIST                          only these of the crate's bench_points (a,b,...), paired or not
  bench --paired [--against checkpoint|DIR] [--rounds N] [--json]
                                               the solution against a yardstick runner (the optimize checkpoint's
                                               solution, or DIR: a solution directory or a crate/jail holding one),
                                               interleaved on pinned CPUs (N rounds of ABBA, default 3), with the
                                               paired statistics
  --unpinned POINTS [--unpinned-rounds N] [--unpinned-warmup W]
                                               (bench --paired, optimize --paired) also run these points (a,b,...)
                                               without CPU pinning after the pinned rounds: W rounds dropped (default
                                               1), then N rounds of ABBA (default 5), reported per point as `unpinned`,
                                               apart from the pinned rounds and statistics
  paired-job JOB.json                          run a paired job here, print its result (what a bench wrapper runs remotely)
  bench --bench-wrapper \"CMD ARGS\"             the bench backend: run the runner as CMD ARGS <runner> <min_time> <batches>
                                               <jobs> (also DJINN_BENCH_WRAPPER; optimize too); its last stdout line is the report;
                                               paired: CMD ARGS --djinn-paired-job JOB.json (docs/implementation-notes/OPTIMIZE.md)
  bench --heldout                              the same over the held-out set (bench_heldout = \"bench::workload_heldout\"),
                                               which optimize never measures; refused from a jail
  optimize (--cycles N | --limit USD) [--min-time S] [--batches K] [--jobs J] [--threshold PCT]
           [--agent codex|claude|omp|agy] [--model M] [--args \"...\"] [--prompt TEXT]
           [--postmortem-agent claude|codex|agy|none] [--postmortem-model M] [--postmortem-effort E] [--postmortem-max-turns N]
           [--ideator-agent claude|codex|agy|none] [--ideator-every K] [--ideator-after-stalls M] [--ideator-model M]
           [--ideator-effort E] [--ideator-max-turns N]
           [--judge default|weighted] [--weights FILE] [--class-slack PCT] [--prompt-extra FILE] [--bench-wrapper CMD]
           [--paired [--rounds N]] [--max-minutes N] [--prompt-template FILE] [--no-history]
           (hill-climb on the workload under the verifier; Ctrl-C reverts to the last known-good state;
            a restart resumes the history: --cycles and --limit count every run; exit 5 on an agent API error;
            a post-mortem after every round, by the round's agent unless --postmortem-agent says otherwise;
            the ideator is off unless --ideator-agent names one; see docs/implementation-notes/OPTIMIZE.md)
  optimize --round [--defer] [--json] [opts]   exactly one round; --defer: the measured round is HELD (the judge's verdict
                                               is advice) for accept/reject. Exit: 0 accepted, 10 rejected, 11 held,
                                               12 refused (a round is held), 14 interrupted, 5 agent API error, 1 error
  optimize --round --resume [--json] [opts]   continue the round an API error (exit 5) or --max-minutes (exit 14) cut
                                               short: the same jail and agent session (claude --resume, agy --conversation), on the
                                               credentials given now (--agent-env-file); refused (13) if the checkpoint moved
  optimize pending [--json]                    the held round (exit 11), or none (exit 0)
  optimize accept [--json]                     land the held round: verify its jail against the checkpoint, checkpoint it
                                               (exit 0; 13 refused: stale measurement; 15 nothing held; 1 error)
  optimize reject [--json]                     discard the held round (exit 0; 15 nothing held)
  smoke-test [--max-len N] [--int-bound B] [--max-examples K] [--timeout S] [--only NAME]
            (bounded symbolic checks of the spec with Z3; never run by other commands)"
    );
    ExitCode::from(2)
}

/// `cargo djinn bench --json`'s schema name.
const BENCH_SCHEMA: &str = "cargo-djinn.bench/1";

/// `cargo djinn bench [--paired [--against checkpoint|DIR] [--rounds N]] [--json]`.
#[allow(clippy::too_many_arguments)]
fn bench_command(cfg: &cargo_djinn::config::Config, min_time: f64, batches: usize, jobs: usize, paired: Option<(Option<&str>, usize)>, unpinned: Option<bench::UnpinnedJob>, weights: Option<&std::path::Path>, only: Option<Vec<u64>>, json: bool) -> Result<(), String> {
    if let Some(o) = &only {
        let all = cfg.bench_points.as_deref().filter(|p| !p.is_empty()).ok_or("--points needs a workload with points (bench_points in [package.metadata.djinn])")?;
        let unknown: Vec<String> = o.iter().filter(|p| !all.contains(p)).map(|p| p.to_string()).collect();
        if !unknown.is_empty() {
            return Err(format!("--points: not among the crate's bench_points: {}", unknown.join(",")));
        }
    }
    let mut say = |s: &str| eprintln!("{s}");
    let Some((against, rounds)) = paired else {
        let m = bench::measure_points(cfg, min_time, batches, jobs, only.as_deref(), &mut say)?;
        if json {
            println!("{}", serde_json::to_string_pretty(&serde_json::json!({ "schema": BENCH_SCHEMA, "ok": true, "paired": false, "line": m.line(), "measurement": m })).unwrap_or_default());
        } else {
            println!("{}", m.line());
            if m.is_multi() {
                print!("{}", m.table());
            }
        }
        return Ok(());
    };
    // the yardstick: the optimize checkpoint's solution, a solution directory, or a crate / jail holding one
    let yard = match against.unwrap_or("checkpoint") {
        "checkpoint" => {
            let p = optimize::checkpoint_dir(cfg).join("solution");
            if !p.is_dir() {
                return Err("no optimize checkpoint to measure against: give --against DIR (a solution directory, or a crate or jail holding one)".into());
            }
            p
        }
        d => {
            let d = PathBuf::from(d);
            let inner = d.join(cfg.sol_rel());
            if inner.is_dir() {
                inner
            } else if d.is_dir() {
                d
            } else {
                return Err(format!("--against {}: not a directory", d.display()));
            }
        }
    };
    let m = bench::measure_paired(cfg, &yard, &bench::PairedOpts { min_time, batches, rounds, jobs, unpinned, points: only }, &mut say)?;
    let st = cargo_djinn::stats::compare_paired(&m, optimize::load_weights_from(cfg, weights)?.as_ref());
    if json {
        println!("{}", serde_json::to_string_pretty(&serde_json::json!({ "schema": BENCH_SCHEMA, "ok": true, "paired": true, "against": yard, "line": m.line(), "measurement": m, "stats": st })).unwrap_or_default());
    } else {
        println!("{}", m.line());
        print!("{}", m.table());
        println!("{}", st.line());
        print!("{}", st.table());
    }
    Ok(())
}

/// `cargo djinn paired-job JOB.json`: the paired protocol here, the result as one JSON line.
fn paired_job(file: Option<PathBuf>) -> ExitCode {
    let Some(file) = file else {
        eprintln!("usage: cargo djinn paired-job JOB.json");
        return ExitCode::from(2);
    };
    let job: bench::PairedJob = match std::fs::read_to_string(&file).map_err(|e| e.to_string()).and_then(|t| serde_json::from_str(&t).map_err(|e| e.to_string())) {
        Ok(j) => j,
        Err(e) => {
            eprintln!("{}: {e}", file.display());
            return ExitCode::from(2);
        }
    };
    let dir = std::env::temp_dir().join(format!("djinn-paired-job-{}", std::process::id()));
    let r = bench::run_paired_job(&job, &dir, &mut |s| eprintln!("{s}"));
    let _ = std::fs::remove_dir_all(&dir);
    match r {
        Ok(r) => {
            println!("{}", serde_json::to_string(&r).unwrap_or_default());
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("{e}");
            ExitCode::from(1)
        }
    }
}

fn main() -> ExitCode {
    let mut args: Vec<String> = std::env::args().skip(1).collect();
    // the Lean sandbox's reaper (`sandbox::reaper_main`): run a program, then end what it left behind
    if args.first().map(|s| s == cargo_djinn::sandbox::REAPER_ARG).unwrap_or(false) {
        return ExitCode::from(cargo_djinn::sandbox::reaper_main(&args[1..]).clamp(0, 255) as u8);
    }
    if args.first().map(|s| s == "djinn").unwrap_or(false) {
        args.remove(0);
    }
    let bin = std::env::current_exe().unwrap_or_else(|_| PathBuf::from("cargo-djinn"));
    // `paired-job JOB.json`: run a paired job here and print its result (what a remote bench wrapper runs); no crate
    if args.first().map(|s| s == "paired-job").unwrap_or(false) {
        return paired_job(args.get(1).map(PathBuf::from));
    }
    // `djinn-link ARGS`: the runner builds' linker under layout variants (`layout.rs`): link, keep the link kit
    if args.first().map(|s| s == "djinn-link").unwrap_or(false) {
        return ExitCode::from(cargo_djinn::layout::link_main(&args[1..]).clamp(0, 255) as u8);
    }
    let mut manifest = PathBuf::from("Cargo.toml");
    let mut cmd: Option<String> = None;
    let mut jail: Option<PathBuf> = None;
    let mut backend: Option<Backend> = None;
    let mut no_default_features = false;
    let mut features_cli: Vec<String> = Vec::new();
    let mut opts = agent::Opts::new(agent::Agent::Codex);
    let mut agent_given = false;
    let mut sub: Option<String> = None;
    let mut json = false;
    let mut round = false;
    let mut defer = false;
    let mut judge = optimize::Judge::Default;
    let mut weights: Option<PathBuf> = None;
    let mut class_slack = cargo_djinn::stats::CLASS_SLACK;
    let mut prompt_extra: Option<PathBuf> = None;
    let mut paired = false;
    let mut against: Option<String> = None;
    let mut rounds = 3usize;
    let mut max_minutes: Option<f64> = None;
    let mut resume = false;
    let mut prompt_template: Option<PathBuf> = None;
    let mut no_history = false;
    let mut unpinned_points: Option<Vec<u64>> = None;
    let mut bench_only: Option<Vec<u64>> = None;
    let mut quick_only: Option<String> = None;
    let mut unpinned_rounds = 5usize;
    let mut unpinned_warmup = 1usize;
    let mut job_id: Option<String> = None;
    let mut sb = smoke::Bounds::default();
    let mut cycles: Option<usize> = None;
    let mut min_time = 5.0f64;
    let mut batches = 5usize;
    let mut jobs = 4usize;
    let mut threshold = 0.03f64;
    let mut bench_override: Option<String> = None;
    let mut heldout = false;
    let mut restore: Option<Option<String>> = None;
    let mut list_backups = false;
    let mut local = false;
    let mut quick = false;
    let mut no_replay = false;
    let mut show: Option<String> = None;
    let mut side = optimize::Side::default();
    // `claude|codex|omp|agy`, `none`/`off`
    let parse_agent = |v: &str| -> Option<Option<agent::Agent>> {
        match v {
            "claude" => Some(Some(agent::Agent::Claude)),
            "codex" => Some(Some(agent::Agent::Codex)),
            "omp" => Some(Some(agent::Agent::Omp)),
            "agy" | "antigravity" => Some(Some(agent::Agent::Agy)),
            "none" | "off" => Some(None),
            _ => None,
        }
    };
    let mut i = 0;
    let next = |i: &mut usize, args: &[String]| -> Result<String, ExitCode> {
        *i += 1;
        args.get(*i).cloned().ok_or_else(usage)
    };
    // strict numbers: a value that does not parse, or is out of range, is a usage error (exit 2), never a default
    fn num<T: std::str::FromStr>(flag: &str, v: &str, ok: impl Fn(&T) -> bool, want: &str) -> Result<T, ExitCode> {
        match v.trim().parse::<T>() {
            Ok(x) if ok(&x) => Ok(x),
            _ => {
                eprintln!("{flag} expects {want}, not `{v}`");
                Err(ExitCode::from(2))
            }
        }
    }
    let pct = |flag: &str, v: &str| -> Result<f64, ExitCode> { num::<f64>(flag, v.trim().trim_end_matches('%'), |x| x.is_finite() && *x >= 0.0, "a non-negative percentage, e.g. 3 or 3%").map(|x| x / 100.0) };
    let mut rounds_given = false;
    while i < args.len() {
        match args[i].as_str() {
            "--manifest-path" => manifest = PathBuf::from(match next(&mut i, &args) { Ok(v) => v, Err(c) => return c }),
            "--no-default-features" => no_default_features = true,
            "--features" | "-F" => features_cli.push(match next(&mut i, &args) { Ok(v) => v, Err(c) => return c }),
            a if a.starts_with("--features=") => features_cli.push(a["--features=".len()..].to_string()),
            "--jail" => jail = Some(PathBuf::from(match next(&mut i, &args) { Ok(v) => v, Err(c) => return c })),
            "--backend" => {
                let v = match next(&mut i, &args) { Ok(v) => v, Err(c) => return c };
                backend = match Backend::parse(&v) {
                    Some(b) => Some(b),
                    None => {
                        eprintln!("--backend expects `lean`, `verus` or `rocq`");
                        return ExitCode::from(2);
                    }
                }
            }
            "--restore" => {
                // an optional backup id (`20261004-235130`) may follow
                let id = args.get(i + 1).filter(|a| a.chars().next().map(|c| c.is_ascii_digit()).unwrap_or(false)).cloned();
                if id.is_some() {
                    i += 1;
                }
                restore = Some(id);
            }
            "--list" => list_backups = true,
            "--local" => local = true,
            "--quick" => quick = true,
            "--no-replay" => no_replay = true,
            "--show" => show = Some(match next(&mut i, &args) { Ok(v) => v, Err(c) => return c }),
            "--postmortem-agent" => match next(&mut i, &args).as_deref().map(|v| parse_agent(v)) {
                Ok(Some(a)) => {
                    side.postmortem_off = a.is_none();
                    side.postmortem = a;
                }
                _ => return usage(),
            },
            "--postmortem-model" => side.postmortem_model = Some(match next(&mut i, &args) { Ok(v) => v, Err(c) => return c }),
            "--postmortem-effort" => side.postmortem_effort = Some(match next(&mut i, &args) { Ok(v) => v, Err(c) => return c }),
            "--postmortem-max-turns" => side.postmortem_max_turns = match next(&mut i, &args) { Ok(v) => v.parse().unwrap_or(16), Err(c) => return c },
            "--ideator-agent" => side.ideator = match next(&mut i, &args).as_deref().map(|v| parse_agent(v)) { Ok(Some(a)) => a, _ => return usage() },
            "--ideator-every" => side.ideator_every = match next(&mut i, &args) { Ok(v) => v.parse().unwrap_or(5), Err(c) => return c },
            "--ideator-after-stalls" => side.ideator_after_stalls = match next(&mut i, &args) { Ok(v) => v.parse().unwrap_or(2), Err(c) => return c },
            "--ideator-model" => side.ideator_model = Some(match next(&mut i, &args) { Ok(v) => v, Err(c) => return c }),
            "--ideator-effort" => side.ideator_effort = Some(match next(&mut i, &args) { Ok(v) => v, Err(c) => return c }),
            "--ideator-max-turns" => side.ideator_max_turns = match next(&mut i, &args) { Ok(v) => v.parse().unwrap_or(40), Err(c) => return c },
            "--agent" => {
                agent_given = true;
                opts.agent = match next(&mut i, &args).as_deref() {
                    Ok("claude") => agent::Agent::Claude,
                    Ok("codex") => agent::Agent::Codex,
                    Ok("omp") => agent::Agent::Omp,
                    Ok("agy" | "antigravity") => agent::Agent::Agy,
                    Ok("custom") => agent::Agent::Custom,
                    _ => return usage(),
                }
            }
            "--agent-cmd" => {
                opts.agent_cmd = agent::shell_words(&match next(&mut i, &args) { Ok(v) => v, Err(c) => return c });
                if opts.agent_cmd.is_empty() {
                    eprintln!("--agent-cmd expects a command");
                    return ExitCode::from(2);
                }
            }
            "--agent-env" => match agent::parse_env_pair(&match next(&mut i, &args) { Ok(v) => v, Err(c) => return c }) {
                Ok(kv) => opts.agent_env.push(kv),
                Err(e) => {
                    eprintln!("--agent-env: {e}");
                    return ExitCode::from(2);
                }
            },
            "--agent-env-file" => {
                let f = match next(&mut i, &args) { Ok(v) => v, Err(c) => return c };
                match std::fs::read_to_string(&f).map_err(|e| e.to_string()).and_then(|t| agent::parse_env_file(&t)) {
                    Ok(kv) => opts.agent_env.extend(kv),
                    Err(e) => {
                        eprintln!("--agent-env-file {f}: {e}");
                        return ExitCode::from(2);
                    }
                }
            }
            "--json" => json = true,
            "--paired" => paired = true,
            "--against" => {
                against = Some(match next(&mut i, &args) { Ok(v) => v, Err(c) => return c });
                paired = true;
            }
            "--max-minutes" => {
                let v = match next(&mut i, &args) { Ok(v) => v, Err(c) => return c };
                match v.parse::<f64>() {
                    Ok(m) if m > 0.0 => max_minutes = Some(m),
                    _ => {
                        eprintln!("--max-minutes expects a positive number of minutes");
                        return ExitCode::from(2);
                    }
                }
            }
            "--resume" => resume = true,
            "--prompt-template" => prompt_template = Some(PathBuf::from(match next(&mut i, &args) { Ok(v) => v, Err(c) => return c })),
            "--no-history" => no_history = true,
            "--unpinned" => {
                let v = match next(&mut i, &args) { Ok(v) => v, Err(c) => return c };
                let pts: Result<Vec<u64>, _> = v.split(',').map(str::trim).filter(|s| !s.is_empty()).map(str::parse::<u64>).collect();
                match pts {
                    Ok(p) if !p.is_empty() => unpinned_points = Some(p),
                    _ => {
                        eprintln!("--unpinned expects point ids, e.g. --unpinned 3,7");
                        return ExitCode::from(2);
                    }
                }
            }
            "--points" => {
                let v = match next(&mut i, &args) { Ok(v) => v, Err(c) => return c };
                let pts: Result<Vec<u64>, _> = v.split(',').map(str::trim).filter(|s| !s.is_empty()).map(str::parse::<u64>).collect();
                match pts {
                    Ok(mut p) if !p.is_empty() => {
                        p.sort_unstable();
                        p.dedup();
                        bench_only = Some(p)
                    }
                    _ => {
                        eprintln!("--points expects point ids, e.g. --points 3,7");
                        return ExitCode::from(2);
                    }
                }
            }
            "--unpinned-rounds" => unpinned_rounds = match next(&mut i, &args).and_then(|v| num::<usize>("--unpinned-rounds", &v, |n| *n >= 1, "a number of rounds, at least 1")) { Ok(v) => v, Err(c) => return c },
            "--unpinned-warmup" => unpinned_warmup = match next(&mut i, &args).and_then(|v| num::<usize>("--unpinned-warmup", &v, |_| true, "a number of rounds (0 or more)")) { Ok(v) => v, Err(c) => return c },
            "--rounds" => {
                rounds_given = true;
                rounds = match next(&mut i, &args).and_then(|v| num::<usize>("--rounds", &v, |n| *n >= 1, "a number of rounds, at least 1")) { Ok(v) => v, Err(c) => return c }
            }
            "--round" => round = true,
            "--defer" => defer = true,
            "--judge" => {
                judge = match optimize::Judge::parse(&match next(&mut i, &args) { Ok(v) => v, Err(c) => return c }) {
                    Some(j) => j,
                    None => {
                        eprintln!("--judge expects `default` or `weighted`");
                        return ExitCode::from(2);
                    }
                }
            }
            "--weights" => weights = Some(PathBuf::from(match next(&mut i, &args) { Ok(v) => v, Err(c) => return c })),
            "--class-slack" => class_slack = match next(&mut i, &args).and_then(|v| pct("--class-slack", &v)) { Ok(v) => v, Err(c) => return c },
            "--prompt-extra" => prompt_extra = Some(PathBuf::from(match next(&mut i, &args) { Ok(v) => v, Err(c) => return c })),
            "--bench-wrapper" => bench::set_wrapper(agent::shell_words(&match next(&mut i, &args) { Ok(v) => v, Err(c) => return c })),
            "--background" | "--bg" => opts.background = true,
            "-B" | "--from-scratch" | "--reimplement" => opts.from_scratch = true,
            "--yolo" => opts.yolo = true,
            "--model" => opts.model = Some(match next(&mut i, &args) { Ok(v) => v, Err(c) => return c }),
            "--effort" => opts.effort = Some(match next(&mut i, &args) { Ok(v) => v, Err(c) => return c }),
            "--max-budget-usd" => opts.max_budget_usd = Some(match next(&mut i, &args) { Ok(v) => v, Err(c) => return c }),
            "--prompt" => opts.extra_prompt = Some(match next(&mut i, &args) { Ok(v) => v, Err(c) => return c }),
            "--args" => opts.extra_args.extend(agent::shell_words(&match next(&mut i, &args) { Ok(v) => v, Err(c) => return c })),
            "--limit" => {
                let v = match next(&mut i, &args) { Ok(v) => v, Err(c) => return c };
                match v.trim_start_matches('$').parse::<f64>() {
                    Ok(l) => opts.limit_usd = Some(l),
                    Err(_) => {
                        eprintln!("--limit expects a USD amount, e.g. --limit 5");
                        return ExitCode::from(2);
                    }
                }
            }
            "--job" => job_id = Some(match next(&mut i, &args) { Ok(v) => v, Err(c) => return c }),
            "--max-len" => sb.max_len = match next(&mut i, &args) { Ok(v) => v.parse().unwrap_or(4), Err(c) => return c },
            "--int-bound" => sb.int_bound = match next(&mut i, &args) { Ok(v) => v.parse().unwrap_or(8), Err(c) => return c },
            "--max-examples" => sb.max_examples = match next(&mut i, &args) { Ok(v) => v.parse().unwrap_or(20), Err(c) => return c },
            "--timeout" => sb.timeout_ms = match next(&mut i, &args) { Ok(v) => v.parse::<u64>().unwrap_or(10) * 1000, Err(c) => return c },
            "--only" => {
                let v = match next(&mut i, &args) { Ok(v) => v, Err(c) => return c };
                // smoke: the declarations to test; verify --quick: the modules of a compartment check
                quick_only = Some(v.clone());
                sb.only = Some(v);
            }
            "--cycles" => cycles = match next(&mut i, &args).and_then(|v| num::<usize>("--cycles", &v, |_| true, "a number of cycles")) { Ok(v) => Some(v), Err(c) => return c },
            "--min-time" => min_time = match next(&mut i, &args).and_then(|v| num::<f64>("--min-time", &v, |x| x.is_finite() && *x >= 0.0, "a number of seconds")) { Ok(v) => v, Err(c) => return c },
            "--batches" => batches = match next(&mut i, &args).and_then(|v| num::<usize>("--batches", &v, |n| *n >= 1, "a number of batches, at least 1")) { Ok(v) => v, Err(c) => return c },
            "--jobs" => jobs = match next(&mut i, &args).and_then(|v| num::<usize>("--jobs", &v, |n| *n >= 1, "a number of jobs, at least 1")) { Ok(v) => v, Err(c) => return c },
            "--threshold" => threshold = match next(&mut i, &args).and_then(|v| pct("--threshold", &v)) { Ok(v) => v, Err(c) => return c },
            "--bench" => bench_override = Some(match next(&mut i, &args) { Ok(v) => v, Err(c) => return c }),
            "--heldout" => heldout = true,
            "--prompt-file" => {
                let f = match next(&mut i, &args) { Ok(v) => v, Err(c) => return c };
                match std::fs::read_to_string(&f) {
                    Ok(t) => opts.extra_prompt = Some(t),
                    Err(e) => {
                        eprintln!("{f}: {e}");
                        return ExitCode::from(2);
                    }
                }
            }
            c if cmd.is_none() && !c.starts_with('-') => cmd = Some(c.to_string()),
            c if cmd.is_some() && sub.is_none() && !c.starts_with('-') => sub = Some(c.to_string()),
            _ => return usage(),
        }
        i += 1;
    }
    if !opts.agent_cmd.is_empty() {
        if agent_given && opts.agent != agent::Agent::Custom {
            eprintln!("--agent-cmd runs a custom agent: it cannot go with --agent {}", opts.agent.name());
            return ExitCode::from(2);
        }
        opts.agent = agent::Agent::Custom;
    } else if opts.agent == agent::Agent::Custom {
        eprintln!("--agent custom needs --agent-cmd \"CMD ARGS\"");
        return ExitCode::from(2);
    }
    if opts.agent == agent::Agent::Agy && opts.limit_usd.is_some() {
        eprintln!("warning: agy reports tokens, not money: --limit counts only an estimate from a price in [package.metadata.djinn.prices] matching the model (without one its runs count $0)");
    }
    // only `optimize` has subcommands
    match (cmd.as_deref(), sub.as_deref()) {
        (_, None) | (Some("optimize"), Some("accept" | "reject" | "pending")) => {}
        _ => return usage(),
    }
    if against.is_some() && cmd.as_deref() != Some("bench") {
        eprintln!("--against belongs to `cargo djinn bench --paired` (optimize measures against its checkpoint)");
        return ExitCode::from(2);
    }
    if (round || defer || resume || prompt_template.is_some() || no_history) && (cmd.as_deref() != Some("optimize") || sub.is_some()) {
        eprintln!("--round, --defer, --resume, --prompt-template and --no-history belong to `cargo djinn optimize`");
        return ExitCode::from(2);
    }
    if unpinned_points.is_some() && (!paired || !matches!(cmd.as_deref(), Some("bench" | "optimize")) || sub.is_some()) {
        eprintln!("--unpinned belongs to `cargo djinn bench --paired` and `cargo djinn optimize --paired`");
        return ExitCode::from(2);
    }
    if bench_only.is_some() && cmd.as_deref() != Some("bench") {
        eprintln!("--points belongs to `cargo djinn bench` (optimize always measures every point)");
        return ExitCode::from(2);
    }
    // options that would be ignored: said, not silently dropped
    if rounds_given && !paired {
        eprintln!("warning: --rounds applies to paired measurement only (--paired): ignored");
    }
    if weights.is_some() && cmd.as_deref() == Some("bench") && !paired {
        eprintln!("warning: --weights applies to the paired statistics (bench --paired) and to optimize: ignored by an unpaired bench");
    }
    let unpinned = unpinned_points.map(|points| bench::UnpinnedJob { points, rounds: unpinned_rounds, warmup: unpinned_warmup });
    let mut cfg = match load_config_with_features(&manifest, backend, no_default_features, &features_cli) {
        Ok(c) => c,
        Err(e) => {
            eprintln!("error: {e}");
            return ExitCode::from(2);
        }
    };
    // a jail, decided by where the command runs (an agent's environment, a path inside a crate's
    // jails), not only by the manifest named: `./bench --manifest-path <real crate> --heldout`
    // from a jail is still a jail
    let jailed = cargo_djinn::jail::jailed(cfg.in_jail, &manifest);
    if jailed && (heldout || bench_override.is_some()) {
        eprintln!("error: {} from a jail: the held-out set (and any workload but the crate's own) is measured from the real crate only, never from a jail: `optimize` must not see it", if heldout { "--heldout" } else { "--bench" });
        return ExitCode::from(2);
    }
    if let Some(b) = bench_override {
        cfg.bench = Some(b);
    }
    if heldout {
        match cfg.bench_heldout.clone() {
            Some(h) => {
                cfg.bench = Some(h);
                // the held-out workload's code is compiled only for this build (`heldout_paths`)
                let rf = std::env::var("RUSTFLAGS").unwrap_or_default();
                if !rf.split_whitespace().any(|w| w == "djinn_heldout") {
                    std::env::set_var("RUSTFLAGS", format!("{rf} --cfg djinn_heldout").trim_start());
                }
            }
            None => {
                eprintln!("error: no held-out workload: set [package.metadata.djinn] bench_heldout = \"bench::workload_heldout\"");
                return ExitCode::from(2);
            }
        }
    }
    // the optimizer and the smoke test know the Lean and Verus projects only so far
    if cfg.is_rocq() && matches!(cmd.as_deref(), Some("optimize" | "smoke-test")) {
        eprintln!("error: `cargo djinn {}` is not available for the Rocq backend yet: use `cargo djinn implement --backend rocq` or `cargo djinn verify --backend rocq` (docs/ROCQ.md)", cmd.as_deref().unwrap_or_default());
        return ExitCode::from(2);
    }
    // one held round at a time: nothing else may move the checkpoint under it
    if let Some(what) = match cmd.as_deref() {
        Some("implement") => Some("implement"),
        Some("clean") if !list_backups => Some("clean"),
        _ => None,
    } {
        if let Some(msg) = held::pending_refusal(&cfg, what) {
            eprintln!("{msg}");
            return ExitCode::from(held::EXIT_PENDING);
        }
        // the crate is taken over on purpose: a round a killed optimize left in it is not put back later
        if optimize::load_round_marker(&cfg).is_some() {
            eprintln!("note: an optimize round did not finish in this crate; {what} takes the crate as it is (the next optimize will not put the checkpoint back)");
            optimize::clear_round_marker(&cfg);
        }
    }
    if let Some(p) = &prompt_extra {
        match std::fs::read_to_string(p) {
            // implement: appended to the task prompt; optimize re-reads it every round
            Ok(t) if cmd.as_deref() == Some("implement") => opts.extra_prompt = Some(match opts.extra_prompt.take() { Some(e) => format!("{e}\n\n{t}"), None => t }),
            Ok(_) => {}
            Err(e) => {
                eprintln!("--prompt-extra {}: {e}", p.display());
                return ExitCode::from(2);
            }
        }
    }
    let r: Result<bool, String> = match cmd.as_deref() {
        Some("translate") => verify::translate(&cfg, &mut verify::Log::new(true)).map(|_| true),
        Some("mirror") => {
            let mut log = verify::Log::new(true);
            match cargo_djinn::mirror_rocq::prepare(&cfg, &mut log) {
                Ok(Some(m)) => {
                    log.line(&format!("mirror: {} type(s) in {}", m.types.len(), m.cfg.rust));
                    Ok(true)
                }
                Ok(None) => Err("no [package.metadata.djinn.mirror] in Cargo.toml (docs/ROCQ.md)".into()),
                Err(e) => Err(e),
            }
        }
        Some("expand") => match &show {
            Some(n) => cargo_djinn::expand::show(&cfg, n),
            None => cargo_djinn::expand::command(&cfg),
        },
        Some("clean") if list_backups => agent::list_backups(&cfg).map(|_| true),
        Some("clean") => match restore {
            Some(id) => match agent::restore(&cfg, id.as_deref()) {
                // the restored work verifies, but some `fn` is unimplemented (as for verify)
                Ok(true) if verify::Report::load(&cfg).is_some_and(|r| !r.unimplemented().is_empty()) => return ExitCode::from(SPEC_ONLY),
                r => r,
            },
            None => agent::clean(&cfg).map(|_| true),
        },
        Some("verify") => {
            if quick_only.is_some() && !quick {
                eprintln!("verify --only needs --quick (a compartment check is never a verdict)");
                return ExitCode::from(2);
            }
            if quick && no_replay {
                eprintln!("--quick and --no-replay exclude each other (--quick stops after lake build)");
                return ExitCode::from(2);
            }
            if no_replay {
                // never saved: report.toml is untouched (verify::verify_no_replay)
                let report = verify::verify_no_replay(&cfg, jail.as_deref(), &mut verify::Log::new(true));
                if report.pass && !report.unimplemented().is_empty() {
                    return ExitCode::from(SPEC_ONLY);
                }
                return if report.pass { ExitCode::SUCCESS } else { ExitCode::from(1) };
            }
            if quick {
                // a compartment check: `verify --quick --only Proofs.Parser,...`
                if let Some(m) = &quick_only {
                    std::env::set_var("DJINN_QUICK_ONLY", m);
                }
                return if verify::verify_quick(&cfg, jail.as_deref(), &mut verify::Log::new(true)) { ExitCode::SUCCESS } else { ExitCode::from(1) };
            }
            let report = verify::verify(&cfg, jail.as_deref(), &mut verify::Log::new(true));
            // every obligation so far proved, but not every `fn` implemented:
            // not a PASS (the build gate refuses the crate), and not a FAIL
            if report.pass && !report.unimplemented().is_empty() {
                return ExitCode::from(SPEC_ONLY);
            }
            Ok(report.pass)
        }
        Some("implement") => agent::implement(&cfg, opts, &bin),
        Some("status") if json => {
            println!("{}", serde_json::to_string_pretty(&held::status_json(&cfg)).unwrap_or_default());
            Ok(true)
        }
        Some("status") => {
            print!("{}", status::status_text_opts(&cfg, local));
            Ok(true)
        }
        Some("guide") => match verify::lower_spec(&cfg) {
            Ok(l) => {
                print!("{}", guide::guide(&cfg, &l, &verify::impl_names(&cfg)));
                Ok(true)
            }
            Err(e) => Err(e),
        },
        Some("supervise") => match job_id.and_then(|id| status::load_jobs(&cfg).into_iter().find(|j| j.id == id)) {
            Some(job) => {
                agent::supervise(&job, None);
                Ok(true)
            }
            None => Err("supervise needs --job ID".into()),
        },
        Some("smoke-test") => match smoke::smoke_test(&cfg, &sb) {
            Ok(code) => return ExitCode::from(code),
            Err(e) => Err(e),
        },
        Some("bench") => match bench_command(&cfg, min_time, batches, jobs, paired.then_some((against.as_deref(), rounds)), unpinned.clone(), weights.as_deref(), bench_only.clone(), json) {
            Ok(()) => Ok(true),
            Err(e) if json => {
                eprintln!("{e}");
                println!("{}", serde_json::json!({ "schema": BENCH_SCHEMA, "ok": false, "error": e }));
                return ExitCode::from(1);
            }
            Err(e) => Err(e),
        },
        Some("optimize") if sub.as_deref() == Some("pending") => return ExitCode::from(held::pending(&cfg, json)),
        Some("optimize") if sub.as_deref() == Some("accept") => return ExitCode::from(held::accept(&cfg, json)),
        Some("optimize") if sub.as_deref() == Some("reject") => return ExitCode::from(held::reject(&cfg, json)),
        Some("optimize") => {
            let oo = optimize::OptOpts { cycles, min_time, batches, jobs, threshold, side, round, defer, json, judge, weights, class_slack, prompt_extra, paired, rounds, max_minutes, resume, prompt_template, no_history, unpinned, ..optimize::OptOpts::new(opts) };
            match optimize::optimize(&cfg, oo, &bin) {
                Ok(code) => return ExitCode::from(code),
                Err(e) if json => {
                    eprintln!("{e}");
                    return ExitCode::from(held::finish(held::Report::new("round", held::EXIT_ERROR, e, None), true));
                }
                Err(e) => Err(e),
            }
        }
        Some("mcp") => match jail {
            Some(j) => {
                mcp::serve(&cfg, &j);
                Ok(true)
            }
            None => Err("mcp needs --jail DIR".into()),
        },
        _ => return usage(),
    };
    match r {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::from(1),
        Err(e) => {
            eprintln!("{e}");
            ExitCode::from(1)
        }
    }
}
