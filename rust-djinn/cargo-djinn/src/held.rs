//! Held rounds: `cargo djinn optimize --round --defer` and `optimize accept |
//! reject | pending`, the interface an outside scheduler drives.
//!
//! A deferred round runs like any other: the agent works in its jail, the
//! harness verifies its files and measures them against the current state.
//! Then, instead of accepting or rejecting, it is HELD: the generic judge's
//! verdict is recorded as advice, the crate goes back to the checkpoint, and
//! the round's record (the measurements, the statistics, the cost, the jail,
//! the fingerprints of what was measured) is kept in
//! `.djinnscratch/optimize/pending.json` with the jail. Whoever drives the
//! loop then decides:
//!
//! - `optimize accept` lands it: the jail's files are verified against the
//!   checkpoint (synced into the crate, the full verify) and on PASS become
//!   the checkpoint, as an accepted round would have. It is refused when the
//!   measurement is stale: the checkpoint, the crate's solution and proofs,
//!   the jail's files or the toolchain changed since the round was measured.
//! - `optimize reject` discards it (the crate is already at the checkpoint).
//! - `optimize pending` prints it.
//!
//! One round is held at a time: `optimize` (with or without `--round`),
//! `implement` and `clean` refuse while one is (`EXIT_PENDING`).
//!
//! Every one of these takes `--json`: one JSON object on standard output
//! (`Report`, schema `SCHEMA`), the progress on standard error as usual.

use crate::bench::Measurement;
use crate::config::*;
use crate::optimize::{self, OptimizeLog};
use crate::stats::Stats;
use crate::verify::{self, Log};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

/// The JSON reports' schema name; bumped on an incompatible change.
pub const SCHEMA: &str = "cargo-djinn.optimize/1";

// Exit statuses of `optimize --round`, `optimize accept | reject | pending` (and of the refusals of other commands).
/// The round was accepted (`--round`), the held round landed (`accept`), discarded (`reject`), or nothing is held (`pending`).
pub const EXIT_ACCEPTED: u8 = 0;
/// An error: the command could not do its job (`accept`: the held round no longer verifies; it stays held).
pub const EXIT_ERROR: u8 = 1;
/// Bad command line.
pub const EXIT_USAGE: u8 = 2;
/// The agent stopped on an API error (a usage limit, say); nothing changed.
pub const EXIT_API_ERROR: u8 = optimize::EXIT_API_ERROR;
/// The round was rejected: it did not verify, was not better, or the agent failed.
pub const EXIT_REJECTED: u8 = 10;
/// The round is held (`--round --defer`), or a round is held (`pending`).
pub const EXIT_HELD: u8 = 11;
/// Refused: a held round is waiting for `accept` or `reject`.
pub const EXIT_PENDING: u8 = 12;
/// Refused: the held round's measurement is stale (`accept`).
pub const EXIT_STALE: u8 = 13;
/// The round was interrupted (Ctrl-C); the crate is back at the checkpoint.
pub const EXIT_INTERRUPTED: u8 = 14;
/// `accept` / `reject`: no round is held.
pub const EXIT_NOTHING_HELD: u8 = 15;

/// What a code means for `command`, for the JSON reports: 0 is `accepted` for a round and `accept`, `discarded`
/// for `reject`, `none_held` for `pending`, `ok` for `status`.
pub fn outcome_for(command: &str, code: u8) -> &'static str {
    match (command, code) {
        ("reject", EXIT_ACCEPTED) => "discarded",
        ("pending", EXIT_ACCEPTED) => "none_held",
        ("status", EXIT_ACCEPTED) => "ok",
        ("round", EXIT_NOTHING_HELD) => "nothing_to_resume",
        _ => outcome_name(code),
    }
}

/// What a code means, for the JSON reports.
pub fn outcome_name(code: u8) -> &'static str {
    match code {
        EXIT_ACCEPTED => "accepted",
        EXIT_ERROR => "error",
        EXIT_USAGE => "usage",
        EXIT_API_ERROR => "api_error",
        EXIT_REJECTED => "rejected",
        EXIT_HELD => "held",
        EXIT_PENDING => "refused_pending",
        EXIT_STALE => "refused_stale",
        EXIT_INTERRUPTED => "interrupted",
        EXIT_NOTHING_HELD => "nothing_held",
        _ => "other",
    }
}

// ------------------------------------------------------------- fingerprints

/// FNV-1a, 64 bits: stable across builds and platforms (not a security hash).
pub(crate) struct Fnv(u64);
impl Fnv {
    pub(crate) fn new() -> Self {
        Fnv(0xcbf2_9ce4_8422_2325)
    }
    pub(crate) fn eat(&mut self, b: &[u8]) {
        for x in b {
            self.0 ^= *x as u64;
            self.0 = self.0.wrapping_mul(0x0100_0000_01b3);
        }
    }
    pub(crate) fn hex(&self) -> String {
        format!("{:016x}", self.0)
    }
}

fn eat_tree(h: &mut Fnv, root: &Path, p: &Path) {
    if p.is_dir() {
        let mut names: Vec<PathBuf> = fs::read_dir(p).into_iter().flatten().flatten().map(|e| e.path()).collect();
        names.sort();
        for n in names {
            eat_tree(h, root, &n);
        }
    } else if let Ok(bytes) = fs::read(p) {
        h.eat(p.strip_prefix(root).unwrap_or(p).to_string_lossy().as_bytes());
        h.eat(&[0]);
        h.eat(&bytes);
        h.eat(&[0xff]);
    }
}

/// The fingerprint of an implementation: the solution directory, the main proof file and the proof helpers, by
/// relative path and content (absent counts as empty). The same files give the same fingerprint wherever they are:
/// the crate, a jail or the checkpoint.
pub fn files_fingerprint(solution: &Path, proof_main: &Path, helpers: &Path) -> String {
    let mut h = Fnv::new();
    for (tag, p) in [("solution", solution), ("proof_main", proof_main), ("helpers", helpers)] {
        h.eat(tag.as_bytes());
        h.eat(&[1]);
        eat_tree(&mut h, p, p);
    }
    h.hex()
}

/// The crate's own files.
pub fn crate_fingerprint(cfg: &Config) -> String {
    files_fingerprint(&cfg.solution_dir(), &cfg.proof_main(), &cfg.proof_helpers())
}

/// A jail's files.
pub fn jail_fingerprint(cfg: &Config, jail: &Path) -> String {
    files_fingerprint(&crate::jail::sol_in(cfg, jail), &jail.join(cfg.proof_main_rel()), &jail.join(cfg.proof_helpers_rel()))
}

/// The checkpoint's files.
pub fn checkpoint_fingerprint(cfg: &Config) -> String {
    let d = optimize::checkpoint_dir(cfg);
    files_fingerprint(&d.join("solution"), &d.join("Proofs.main"), &d.join("Proofs"))
}

/// What the measurement depends on beyond the source files, part by part: the Rust toolchain (as the crate
/// resolves it), the verifier's toolchain, the build flags and profile, the workload's definition, the features,
/// and the generated runner (its templates and cargo-djinn's version, `bench::runner_template_id`). The yardstick
/// runner's cache key (`bench::yardstick_key`) is made of the same parts.
pub fn toolchain_parts(cfg: &Config) -> BTreeMap<String, String> {
    let run = |prog: &str, args: &[&str]| -> String {
        std::process::Command::new(prog).args(args).current_dir(&cfg.crate_dir).output().map(|o| format!("{}{}", String::from_utf8_lossy(&o.stdout), if o.status.success() { "" } else { "(failed)" })).unwrap_or_else(|e| format!("({prog}: {e})"))
    };
    let file_id = |p: &str| -> String {
        let path = Path::new(p);
        match fs::metadata(path) {
            Ok(m) => format!("{p} {} {:?}", m.len(), m.modified().ok().and_then(|t| t.duration_since(std::time::UNIX_EPOCH).ok()).map(|d| d.as_secs())),
            Err(_) => p.to_string(),
        }
    };
    let mut parts = BTreeMap::new();
    let mut put = |k: &str, v: String| {
        let mut h = Fnv::new();
        h.eat(v.as_bytes());
        parts.insert(k.to_string(), h.hex());
    };
    put("rustc", run("rustc", &["-vV"]));
    put("cargo", run("cargo", &["-V"]));
    put("rustflags", std::env::var("RUSTFLAGS").unwrap_or_default());
    put("release_profile", cfg.release_profile.clone().unwrap_or_default());
    put("workload", format!("{:?} {:?}", cfg.bench, cfg.bench_points));
    put("features", format!("{:?} no-default-features={}", cfg.features_cli, cfg.no_default_features));
    put("runner", crate::bench::runner_template_id(cfg));
    if cfg.is_verus() {
        put("verus", file_id(&cfg.verus));
    } else {
        put("lean", fs::read_to_string(cfg.proofs.join("lean-toolchain")).unwrap_or_default());
        put("charon", file_id(&cfg.charon));
        put("aeneas", file_id(&cfg.aeneas));
        if cfg.is_anneal() {
            put("anneal", fs::read_link(cfg.proofs.join(crate::anneal::LINK)).map(|p| p.display().to_string()).unwrap_or_default());
            put("anneal-rustc-capture", file_id(&cfg.anneal_capture));
        }
    }
    parts
}

/// What the workload's own code is built from, beyond the solution and proofs (the `solution` and `candidate`
/// fingerprints) and the toolchain: the crate's manifest, `Cargo.lock`, `src/` (the workload module among them),
/// `build.rs` and other files the build slot copies (`bench::crate_inputs_hash`, the Djinn work directories left
/// out), the Djinn dependencies (as `optimize::spec_fingerprint` has them), and `bench-data` by name, size and
/// modification time (it may be large), its held-out data left out (`bench_data_fingerprint`).
pub fn workload_fingerprint(cfg: &Config) -> String {
    let mut h = Fnv::new();
    h.eat(crate::bench::crate_inputs_hash(cfg, true).as_bytes());
    h.eat(optimize::deps_fingerprint(cfg).as_bytes());
    if let Ok(bd) = cfg.crate_dir.join("bench-data").canonicalize() {
        // the crate's `heldout_paths` under `bench-data`: relative to it, and absolute (resolved, when they resolve)
        let mut held: Vec<PathBuf> = Vec::new();
        for p in &cfg.heldout_paths {
            if let Ok(r) = Path::new(p).strip_prefix("bench-data") {
                held.push(r.to_path_buf());
            }
            let a = cfg.crate_dir.join(p);
            held.push(a.canonicalize().unwrap_or(a));
        }
        bench_data_fingerprint(&bd, &held, &mut h);
    }
    h.hex()
}

/// Names that mark held-out data (as a lane sandbox's hide list has them, case ignored).
const HELD_OUT_NAMES: &[&str] = &["heldout", "held-out", "held_out"];

/// `bench-data` (`root`, links followed) into `h`: every file by path, size and modification time, but held-out data:
/// an entry with a path component named held-out (`HELD_OUT_NAMES`) or under one of `held` (relative to `root`, or
/// absolute). A lane's sandbox hides held-out data (a directory as an empty tmpfs, a file bound to /dev/null), so a
/// round recorded inside it and accepted outside it would otherwise never match.
fn bench_data_fingerprint(root: &Path, held: &[PathBuf], h: &mut Fnv) {
    fn walk(p: &Path, root: &Path, held: &[PathBuf], h: &mut Fnv) {
        let mut names: Vec<PathBuf> = fs::read_dir(p).into_iter().flatten().flatten().map(|e| e.path()).collect();
        names.sort();
        for n in names {
            let rel = n.strip_prefix(root).unwrap_or(&n);
            let named_held = rel.components().any(|c| {
                let c = c.as_os_str().to_string_lossy().to_lowercase();
                HELD_OUT_NAMES.iter().any(|x| c.contains(x))
            });
            if named_held || held.iter().any(|x| if x.is_absolute() { n.starts_with(x) } else { rel.starts_with(x) }) {
                continue;
            }
            if n.is_dir() {
                walk(&n, root, held, h);
            } else if let Ok(m) = fs::metadata(&n) {
                let t = m.modified().ok().and_then(|t| t.duration_since(std::time::UNIX_EPOCH).ok()).map(|d| d.as_nanos()).unwrap_or(0);
                h.eat(format!("{} {} {t}", rel.display(), m.len()).as_bytes());
                h.eat(&[0xff]);
            }
        }
    }
    walk(root, root, held, h);
}

/// One fingerprint over all the parts.
pub fn toolchain_fingerprint(parts: &BTreeMap<String, String>) -> String {
    let mut h = Fnv::new();
    for (k, v) in parts {
        h.eat(k.as_bytes());
        h.eat(&[0]);
        h.eat(v.as_bytes());
        h.eat(&[0xff]);
    }
    h.hex()
}

/// What a round's measurement was made on.
#[derive(Serialize, Deserialize, Clone, Debug, Default, PartialEq)]
pub struct Fingerprints {
    /// the checkpoint the round was measured against
    pub checkpoint: String,
    /// the crate's solution and proofs when the round ended (the checkpoint's, after the revert)
    pub solution: String,
    /// the jail's solution and proofs as measured
    pub candidate: String,
    /// `toolchain_fingerprint` of `toolchain_parts`
    pub toolchain: String,
    pub toolchain_parts: BTreeMap<String, String>,
    /// `workload_fingerprint`: the workload's own code, the crate's sources and data, the dependencies (absent in
    /// records of older versions: not checked)
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub workload: String,
}

impl Fingerprints {
    /// Taken at the end of a round (the crate back at the checkpoint, or the checkpoint updated).
    pub fn take(cfg: &Config, candidate: String) -> Fingerprints {
        let parts = toolchain_parts(cfg);
        Fingerprints { checkpoint: checkpoint_fingerprint(cfg), solution: crate_fingerprint(cfg), candidate, toolchain: toolchain_fingerprint(&parts), toolchain_parts: parts, workload: workload_fingerprint(cfg) }
    }
}

/// What changed since `fp` was taken, one entry per thing (`checkpoint`, `solution`, `candidate`, `workload`,
/// `toolchain`), each with what it means.
pub fn stale(cfg: &Config, fp: &Fingerprints, jail: &Path) -> Vec<(String, String)> {
    let mut v = Vec::new();
    if checkpoint_fingerprint(cfg) != fp.checkpoint {
        v.push(("checkpoint".into(), "the checkpoint changed since the round was measured (another round landed, or a restart re-checkpointed the crate)".into()));
    }
    if crate_fingerprint(cfg) != fp.solution {
        v.push(("solution".into(), "the crate's solution or proofs changed since the round was measured (a manual edit, or a run in progress)".into()));
    }
    if !jail.is_dir() {
        v.push(("candidate".into(), format!("the round's jail {} is gone", jail.display())));
    } else if jail_fingerprint(cfg, jail) != fp.candidate {
        v.push(("candidate".into(), format!("the files in the round's jail {} changed since they were measured", jail.display())));
    }
    if !fp.workload.is_empty() && workload_fingerprint(cfg) != fp.workload {
        v.push(("workload".into(), "the workload's code, the crate's other sources or data (src/, Cargo.toml, Cargo.lock, build.rs, bench-data) or a Djinn dependency changed since the round was measured".into()));
    }
    let mut parts = toolchain_parts(cfg);
    // a record of an older version has fewer parts: the ones it has are compared
    if !fp.toolchain_parts.is_empty() {
        parts.retain(|k, _| fp.toolchain_parts.contains_key(k));
    }
    let recorded = if fp.toolchain_parts.is_empty() { fp.toolchain.clone() } else { toolchain_fingerprint(&fp.toolchain_parts) };
    if toolchain_fingerprint(&parts) != recorded {
        let changed: Vec<String> = parts.keys().chain(fp.toolchain_parts.keys()).filter(|k| parts.get(*k) != fp.toolchain_parts.get(*k)).cloned().collect::<std::collections::BTreeSet<_>>().into_iter().collect();
        v.push(("toolchain".into(), format!("the toolchain changed since the round was measured: {}", changed.join(", "))));
    }
    v
}

// ------------------------------------------------------------- the round record

/// The generic judge's verdict on a round.
#[derive(Serialize, Deserialize, Clone, Debug, Default)]
pub struct Advice {
    /// the judge would accept
    pub accept: bool,
    /// its text: why it would accept (the gain) or reject
    pub verdict: String,
    /// the gain the judge measured (`None` when it rejected without one)
    pub gain: Option<f64>,
    /// `default` (the frontier / summed-time rule) or `weighted` (the bootstrap rule, `stats::weighted_verdict`)
    pub judge: String,
    pub threshold: f64,
    /// the verdict is advisory only: `--judge weighted` without `--paired`, whose old side was measured at another
    /// time (drift between the two is not in the interval)
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub advisory: bool,
    /// why the verdict is advisory, or how it was reached (a borderline result re-measured and pooled)
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub note: Option<String>,
}

#[derive(Serialize, Deserialize, Clone, Debug, Default)]
pub struct Cost {
    pub usd: Option<f64>,
    pub estimate: bool,
    pub tokens_in: u64,
    pub tokens_out: u64,
    pub elapsed_secs: u64,
}

/// One round, as `--round --json`, `pending --json` and `accept --json` report it, and as `pending.json` keeps it.
#[derive(Serialize, Deserialize, Clone, Debug, Default)]
pub struct RoundRecord {
    pub cycle: usize,
    pub job: String,
    pub jail: PathBuf,
    pub agent: String,
    pub model: Option<String>,
    /// the harness's verdict, as the history records it
    pub verdict: String,
    pub held: bool,
    pub held_at: Option<u64>,
    /// `None`: the round was never judged (it did not verify, was interrupted, ...)
    pub advice: Option<Advice>,
    /// the gain's confidence interval and the per-point statistics (`stats::compare`); `None` when not measured
    pub stats: Option<Stats>,
    pub baseline: Option<Measurement>,
    pub candidate: Option<Measurement>,
    pub cost: Cost,
    pub fingerprints: Option<Fingerprints>,
    /// the round ended on an API error or its time limit and can be continued: `optimize --round --resume`
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub resume: Option<Resumable>,
    /// how often this round was continued (`--resume`) before it ended
    #[serde(default, skip_serializing_if = "is_zero_u32")]
    pub resumes: u32,
    /// the round's time limit cut the agent, and the round was judged on the jail's last verified state
    /// (`optimize::restore_last_pass`): what happened, in words
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub time_limit: Option<String>,
}

fn is_zero_u32(n: &u32) -> bool {
    *n == 0
}

/// A round cut short (an API error, a usage limit, its time limit) whose jail and agent session can be continued
/// with `optimize --round --resume`, possibly on other credentials. Kept in `.djinnscratch/optimize/resumable.json`.
#[derive(Serialize, Deserialize, Clone, Debug, Default, PartialEq)]
pub struct Resumable {
    pub cycle: usize,
    /// the last run's job
    pub job: String,
    pub jail: PathBuf,
    pub agent: String,
    pub model: Option<String>,
    /// the agent's session (`None`: none was reported; a resume starts a fresh session in the same jail)
    pub session_id: Option<String>,
    /// `api_error`, `time_limit`, or `interrupted` (Ctrl-C during a resumed run)
    pub reason: String,
    /// the API error's text, or the time limit
    pub detail: String,
    /// spent on the round so far, over every run
    pub cost_usd: f64,
    pub tokens_in: u64,
    pub tokens_out: u64,
    pub elapsed_secs: u64,
    /// continuations so far
    pub resumes: u32,
    /// the ideator's idea the round had
    pub idea_id: Option<usize>,
    /// the checkpoint the jail was made from: a resume is refused when it changed
    pub checkpoint: String,
    pub suspended_at: u64,
}

pub fn resumable_path(cfg: &Config) -> PathBuf {
    cfg.state_dir().join("optimize").join("resumable.json")
}

pub fn load_resumable(cfg: &Config) -> Option<Resumable> {
    serde_json::from_str(&fs::read_to_string(resumable_path(cfg)).ok()?).ok()
}

pub fn save_resumable(cfg: &Config, r: &Resumable) -> Result<(), String> {
    let p = resumable_path(cfg);
    if let Some(d) = p.parent() {
        fs::create_dir_all(d).map_err(|e| e.to_string())?;
    }
    fs::write(&p, serde_json::to_string_pretty(r).map_err(|e| e.to_string())?).map_err(|e| format!("{}: {e}", p.display()))
}

pub fn clear_resumable(cfg: &Config) {
    let _ = fs::remove_file(resumable_path(cfg));
}

pub fn pending_path(cfg: &Config) -> PathBuf {
    cfg.state_dir().join("optimize").join("pending.json")
}

/// Archived held rounds: `optimize/held/<cycle>-accepted.json` / `-rejected.json`.
fn held_archive(cfg: &Config) -> PathBuf {
    cfg.state_dir().join("optimize").join("held")
}

/// The held round, if any. A record that cannot be read still counts as held (`Err`): it is not silently dropped.
pub fn load_pending(cfg: &Config) -> Option<Result<RoundRecord, String>> {
    let p = pending_path(cfg);
    let text = fs::read_to_string(&p).ok()?;
    Some(serde_json::from_str(&text).map_err(|e| format!("{}: {e}", p.display())))
}

pub fn save_pending(cfg: &Config, r: &RoundRecord) -> Result<(), String> {
    let p = pending_path(cfg);
    if let Some(d) = p.parent() {
        fs::create_dir_all(d).map_err(|e| e.to_string())?;
    }
    let tmp = p.with_extension("json.tmp");
    fs::write(&tmp, serde_json::to_string_pretty(r).map_err(|e| e.to_string())?).map_err(|e| format!("{}: {e}", tmp.display()))?;
    fs::rename(&tmp, &p).map_err(|e| format!("{}: {e}", p.display()))
}

/// The held round's jail (directory name), protected from pruning.
pub fn pending_jail_name(cfg: &Config) -> Option<String> {
    load_pending(cfg)?.ok()?.jail.file_name().map(|n| n.to_string_lossy().into_owned())
}

/// The refusal of a command that would change the checkpoint while a round is held.
pub fn pending_refusal(cfg: &Config, what: &str) -> Option<String> {
    let rec = load_pending(cfg)?;
    let which = match rec {
        Ok(r) => format!("round {} (jail {})", r.cycle, r.jail.display()),
        Err(e) => format!("a round whose record cannot be read ({e})"),
    };
    Some(format!("refused: {which} is held; `{what}` would change the checkpoint under it. Run `cargo djinn optimize accept` or `cargo djinn optimize reject` first (`optimize pending` shows it)."))
}

/// Move the held record into the archive with its decision: the archive copy is written first, and the record
/// removed only once that succeeded.
fn archive(cfg: &Config, r: &RoundRecord, decision: &str) -> Result<(), String> {
    let d = held_archive(cfg);
    fs::create_dir_all(&d).map_err(|e| format!("{}: {e}", d.display()))?;
    let dst = d.join(format!("{:04}-{decision}.json", r.cycle));
    let text = serde_json::to_string_pretty(r).map_err(|e| e.to_string())?;
    let tmp = dst.with_extension("json.tmp");
    fs::write(&tmp, text).and_then(|_| fs::rename(&tmp, &dst)).map_err(|e| {
        let _ = fs::remove_file(&tmp);
        format!("{}: {e}", dst.display())
    })?;
    fs::remove_file(pending_path(cfg)).map_err(|e| format!("{}: {e}", pending_path(cfg).display()))
}

// ------------------------------------------------------------- the JSON report

#[derive(Serialize, Debug, Default)]
pub struct Report {
    pub schema: &'static str,
    /// `round`, `pending`, `accept`, `reject`, `status`
    pub command: String,
    /// `outcome_name(exit_code)`
    pub outcome: String,
    pub exit_code: u8,
    pub message: String,
    pub round: Option<RoundRecord>,
    /// `accept` refused as stale: what changed
    pub stale: Vec<StaleItem>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub optimize: Option<serde_json::Value>,
}

#[derive(Serialize, Debug, Clone)]
pub struct StaleItem {
    pub what: String,
    pub detail: String,
}

impl Report {
    pub fn new(command: &str, code: u8, message: impl Into<String>, round: Option<RoundRecord>) -> Report {
        Report { schema: SCHEMA, command: command.into(), outcome: outcome_for(command, code).into(), exit_code: code, message: message.into(), round, stale: Vec::new(), optimize: None }
    }
    pub fn print(&self) {
        println!("{}", serde_json::to_string_pretty(self).unwrap_or_else(|e| format!("{{\"schema\":\"{SCHEMA}\",\"outcome\":\"error\",\"message\":\"{e}\"}}")));
    }
}

/// Print `r` (JSON) or its message (stderr), and return its exit code.
pub fn finish(r: Report, json: bool) -> u8 {
    if json {
        r.print();
    } else if !r.message.is_empty() {
        eprintln!("{}", r.message);
    }
    r.exit_code
}

/// A held round in words.
pub fn describe(r: &RoundRecord) -> String {
    let mut s = format!("round {} (job {}, agent {}): {}\n  jail: {}\n", r.cycle, r.job, r.agent, r.verdict, r.jail.display());
    if let Some(a) = &r.advice {
        s.push_str(&format!("  advice ({} judge): {} — {}\n", a.judge, if a.accept { "accept" } else { "reject" }, a.verdict));
    }
    if let Some(st) = &r.stats {
        s.push_str(&format!("  {}\n", st.line()));
        for l in st.table().lines() {
            s.push_str(&format!("    {l}\n"));
        }
    }
    s.push_str(&format!("  cost: {}{}\n", r.cost.usd.map(|c| format!("{}${c:.2}", if r.cost.estimate { "~" } else { "" })).unwrap_or_else(|| "n/a".into()), if r.cost.elapsed_secs > 0 { format!(", {}m{:02}s", r.cost.elapsed_secs / 60, r.cost.elapsed_secs % 60) } else { String::new() }));
    s
}

// ------------------------------------------------------------- the commands

/// `optimize pending`: `EXIT_HELD` with the record when a round is held, `EXIT_ACCEPTED` (0) when none is.
pub fn pending(cfg: &Config, json: bool) -> u8 {
    match load_pending(cfg) {
        None => finish(Report::new("pending", EXIT_ACCEPTED, "no round is held", None), json),
        Some(Err(e)) => finish(Report::new("pending", EXIT_ERROR, format!("a round is held but its record cannot be read: {e}; `cargo djinn optimize reject` discards it"), None), json),
        Some(Ok(r)) => {
            if !json {
                eprint!("{}", describe(&r));
            }
            finish(Report::new("pending", EXIT_HELD, if json { format!("round {} is held", r.cycle) } else { String::new() }, Some(r)), json)
        }
    }
}

/// `optimize reject`: discard the held round. The crate is already at the checkpoint.
pub fn reject(cfg: &Config, json: bool) -> u8 {
    let r = match load_pending(cfg) {
        None => return finish(Report::new("reject", EXIT_NOTHING_HELD, "no round is held", None), json),
        Some(Err(e)) => return reject_unreadable(cfg, &e, json),
        Some(Ok(r)) => r,
    };
    let mut r = r;
    let advice = r.advice.as_ref().map(|a| a.verdict.clone()).unwrap_or_default();
    let verdict = format!("rejected (held round; advice was: {advice})");
    if let Some(mut log) = OptimizeLog::load(cfg) {
        if let Some(a) = log.attempts.iter_mut().find(|a| a.cycle == r.cycle && a.verdict.starts_with("held")) {
            a.verdict = verdict.clone();
        }
        log.save(cfg);
    }
    r.verdict = verdict;
    r.held = false;
    if let Err(e) = archive(cfg, &r, "rejected") {
        return finish(Report::new("reject", EXIT_ERROR, e, Some(r)), json);
    }
    let msg = format!("round {} rejected; the crate stays at the checkpoint", r.cycle);
    finish(Report::new("reject", EXIT_ACCEPTED, msg, Some(r)), json)
}

/// `optimize reject` of a record that cannot be read: it is moved, as it is, into the archive
/// (`held/unreadable-<time>-rejected.json`), so a corrupt record never wedges the loop. The crate is at the
/// checkpoint already (a round is held only after the revert).
fn reject_unreadable(cfg: &Config, why: &str, json: bool) -> u8 {
    let d = held_archive(cfg);
    let dst = d.join(format!("unreadable-{}-rejected.json", now()));
    let moved = fs::create_dir_all(&d).map_err(|e| format!("{}: {e}", d.display())).and_then(|_| fs::rename(pending_path(cfg), &dst).map_err(|e| format!("{}: {e}", pending_path(cfg).display())));
    if let Err(e) = moved {
        return finish(Report::new("reject", EXIT_ERROR, format!("the held round's record cannot be read ({why}) and could not be moved aside: {e}"), None), json);
    }
    // the history's held attempt (if any) no longer has a record: say so, as a restart would
    if let Some(mut log) = OptimizeLog::load(cfg) {
        for a in log.attempts.iter_mut().filter(|a| a.verdict.starts_with("held (")) {
            a.verdict = format!("rejected (held round with an unreadable record; was: {})", a.verdict);
        }
        log.save(cfg);
    }
    finish(Report::new("reject", EXIT_ACCEPTED, format!("the held round's record could not be read ({why}); discarded it (kept as {}); the crate stays at the checkpoint", dst.display()), None), json)
}

/// `optimize accept`: land the held round, as an accepted round would have landed. Refused when stale.
pub fn accept(cfg: &Config, json: bool) -> u8 {
    let r = match load_pending(cfg) {
        None => return finish(Report::new("accept", EXIT_NOTHING_HELD, "no round is held", None), json),
        Some(Err(e)) => return finish(Report::new("accept", EXIT_ERROR, format!("the held round's record cannot be read: {e}; it cannot be landed: `cargo djinn optimize reject` discards it"), None), json),
        Some(Ok(r)) => r,
    };
    if let Err(e) = crate::agent::ensure_no_running_job(cfg) {
        return finish(Report::new("accept", EXIT_ERROR, e, Some(r)), json);
    }
    if !optimize::checkpoint_dir(cfg).join("solution").exists() {
        return finish(Report::new("accept", EXIT_ERROR, "no checkpoint to land the round on", Some(r)), json);
    }
    let fp = r.fingerprints.clone().unwrap_or_default();
    let changed = stale(cfg, &fp, &r.jail);
    if !changed.is_empty() {
        let mut rep = Report::new(
            "accept",
            EXIT_STALE,
            format!("refused: the measurement of round {} is stale — {}. `optimize reject` it (a new round re-measures).", r.cycle, changed.iter().map(|(_, d)| d.clone()).collect::<Vec<_>>().join("; ")),
            Some(r),
        );
        rep.stale = changed.into_iter().map(|(what, detail)| StaleItem { what, detail }).collect();
        return finish(rep, json);
    }
    eprintln!("== accept: round {}: verifying {} against the checkpoint", r.cycle, r.jail.display());
    let v = verify::verify(cfg, Some(&r.jail), &mut Log::new(!json));
    let missing = v.unimplemented();
    if !v.pass || !missing.is_empty() {
        let back = optimize::revert(cfg, "accept: the held round does not verify");
        let msg = format!(
            "the held round does not verify ({}); {}; it is still held: `optimize reject` it, or fix what failed and retry",
            if v.pass { format!("not implemented: {}", missing.join(", ")) } else { format!("stage: {}", v.stage) },
            match back {
                Ok(()) => "the crate is back at the checkpoint".to_string(),
                Err(e) => format!("restoring the checkpoint failed too: {e}"),
            }
        );
        return finish(Report::new("accept", EXIT_ERROR, msg, Some(r)), json);
    }
    // the checkpoint is replaced atomically (`optimize::checkpoint`): on failure the old one stands, the crate goes
    // back to it, and the round stays held for a retry
    if let Err(e) = optimize::checkpoint(cfg) {
        let back = optimize::revert(cfg, "accept: the checkpoint could not be written");
        let msg = format!(
            "the round verifies, but the checkpoint could not be written: {e}; {}; the round is still held: retry `optimize accept`, or `optimize reject` it",
            match back {
                Ok(()) => "the old checkpoint is unchanged and the crate is back at it".to_string(),
                Err(e2) => format!("the old checkpoint is unchanged, but restoring the crate to it failed too: {e2}"),
            }
        );
        return finish(Report::new("accept", EXIT_ERROR, msg, Some(r)), json);
    }
    optimize::record_verified(cfg);
    if let Some(c) = r.candidate.as_ref().filter(|c| c.paired) {
        optimize::record_measurement(cfg, &c.side(false));
    }
    let mut r = r;
    let advice = r.advice.as_ref().map(|a| a.verdict.clone()).unwrap_or_default();
    let verdict = format!("accepted (held round; advice was: {advice})");
    if let Some(mut log) = OptimizeLog::load(cfg) {
        if let Some(a) = log.attempts.iter_mut().find(|a| a.cycle == r.cycle && a.verdict.starts_with("held")) {
            a.verdict = verdict.clone();
        }
        if let Some(c) = &r.candidate {
            log.current_ns = c.median_ns;
            log.current_points = optimize::point_list(c);
        }
        log.accepted += 1;
        log.save(cfg);
    }
    r.verdict = verdict;
    r.held = false;
    // the fingerprints after landing: the checkpoint is the candidate now
    r.fingerprints = Some(Fingerprints::take(cfg, fp.candidate.clone()));
    if let Err(e) = archive(cfg, &r, "accepted") {
        return finish(Report::new("accept", EXIT_ERROR, format!("the round landed, but its held record could not be archived: {e}"), Some(r)), json);
    }
    let msg = format!("round {} accepted: it is the checkpoint now; the next round re-measures it", r.cycle);
    finish(Report::new("accept", EXIT_ACCEPTED, msg, Some(r)), json)
}

/// `status --json`: the verifier's last report, the optimize history in brief, the held round, the agent jobs.
pub fn status_json(cfg: &Config) -> serde_json::Value {
    let report = verify::Report::load(cfg);
    let log = OptimizeLog::load(cfg);
    let jobs: Vec<serde_json::Value> = crate::status::load_jobs(cfg)
        .iter()
        .map(|j| {
            let state = match crate::status::job_state(j) {
                crate::status::JobState::Running => "running".to_string(),
                crate::status::JobState::Finished(c) => format!("finished ({c})"),
                crate::status::JobState::Gone => "gone".to_string(),
            };
            let u = crate::status::summarize_log(&j.log, j.model.as_deref());
            serde_json::json!({ "id": j.id, "agent": j.agent, "state": state, "pid": j.pid, "started": j.started, "jail": j.jail, "cost_usd": u.cost_usd.or(u.est_cost_usd) })
        })
        .collect();
    let pending = match load_pending(cfg) {
        None => serde_json::Value::Null,
        Some(Ok(r)) => serde_json::to_value(&r).unwrap_or_default(),
        Some(Err(e)) => serde_json::json!({ "error": e }),
    };
    serde_json::json!({
        "schema": SCHEMA,
        "command": "status",
        "crate": cfg.crate_name,
        "backend": cfg.backend.name(),
        "verify": report.as_ref().map(|r| serde_json::json!({
            "pass": r.pass,
            "stage": r.stage,
            "time": r.time,
            "unimplemented": r.unimplemented(),
            "evidence_current": crate::status::evidence_check(cfg, r).message().is_none(),
        })),
        "optimize": log.as_ref().map(|l| serde_json::json!({
            "baseline_ns": l.baseline_ns,
            "current_ns": l.current_ns,
            "speedup": l.speedup(),
            "attempts": l.attempts.len(),
            "cycles_done": l.cycles_done(),
            "accepted": l.accepted,
            "spent_usd": l.spent_usd,
            "last": l.attempts.last().map(|a| serde_json::json!({ "cycle": a.cycle, "verdict": a.verdict, "job": a.job })),
        })),
        "checkpoint": optimize::checkpoint_dir(cfg).join("solution").exists().then(|| checkpoint_fingerprint(cfg)),
        "solution": crate_fingerprint(cfg),
        "pending": pending,
        "resumable": load_resumable(cfg),
        "jobs": jobs,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn tmp(name: &str) -> PathBuf {
        let d = std::env::temp_dir().join(format!("djinn-held-{name}-{}", std::process::id()));
        let _ = fs::remove_dir_all(&d);
        fs::create_dir_all(&d).unwrap();
        d
    }

    #[test]
    fn fingerprints_follow_content_not_location() {
        let d = tmp("fp");
        for side in ["a", "b"] {
            fs::create_dir_all(d.join(side).join("sol")).unwrap();
            fs::write(d.join(side).join("sol").join("mod.rs"), "fn f() {}").unwrap();
            fs::write(d.join(side).join("Proofs.lean"), "theorem t : True := trivial").unwrap();
        }
        let fp = |s: &str| files_fingerprint(&d.join(s).join("sol"), &d.join(s).join("Proofs.lean"), &d.join(s).join("Proofs"));
        assert_eq!(fp("a"), fp("b"));
        fs::write(d.join("b").join("sol").join("mod.rs"), "fn f() { }").unwrap();
        assert_ne!(fp("a"), fp("b"));
        fs::write(d.join("b").join("sol").join("mod.rs"), "fn f() {}").unwrap();
        // a new helper file counts
        fs::create_dir_all(d.join("b").join("Proofs")).unwrap();
        fs::write(d.join("b").join("Proofs").join("H.lean"), "").unwrap();
        assert_ne!(fp("a"), fp("b"));
        // a renamed file counts
        let _ = fs::remove_dir_all(d.join("b").join("Proofs"));
        fs::rename(d.join("b").join("sol").join("mod.rs"), d.join("b").join("sol").join("lib.rs")).unwrap();
        assert_ne!(fp("a"), fp("b"));
        let _ = fs::remove_dir_all(&d);
    }

    #[test]
    fn held_out_data_is_not_part_of_the_workload_fingerprint() {
        // a lane's sandbox hides held-out data: a directory as an empty tmpfs, a file bound to /dev/null
        let d = tmp("hofp");
        let fp = |root: &Path, held: &[PathBuf]| {
            let mut h = Fnv::new();
            bench_data_fingerprint(root, held, &mut h);
            h.hex()
        };
        let (host, sandbox) = (d.join("host"), d.join("sandbox"));
        for side in [&host, &sandbox] {
            fs::create_dir_all(side.join("fleet")).unwrap();
            fs::write(side.join("fleet").join("a.bin"), "abc").unwrap();
            fs::write(side.join("MANIFEST.tsv"), "m").unwrap();
        }
        let same_mtime = |a: &Path, b: &Path| {
            let t = fs::metadata(a).unwrap().modified().unwrap();
            fs::File::options().write(true).open(b).unwrap().set_modified(t).unwrap();
        };
        same_mtime(&host.join("fleet").join("a.bin"), &sandbox.join("fleet").join("a.bin"));
        same_mtime(&host.join("MANIFEST.tsv"), &sandbox.join("MANIFEST.tsv"));
        assert_eq!(fp(&host, &[]), fp(&sandbox, &[]));
        let base = fp(&host, &[]);
        // held-out directories, present on the host, empty in the sandbox
        for n in ["fleet-heldout", "Held-Out", "fleet/held_out"] {
            fs::create_dir_all(host.join(n)).unwrap();
            fs::write(host.join(n).join("x.bin"), "secret").unwrap();
            fs::create_dir_all(sandbox.join(n)).unwrap();
        }
        // a held-out file: real on the host, an empty one (as /dev/null reads) in the sandbox
        fs::write(host.join("gen-heldout.py"), "print(1)").unwrap();
        fs::write(sandbox.join("gen-heldout.py"), "").unwrap();
        // a `heldout_paths` entry by another name: relative to bench-data, and absolute
        fs::create_dir_all(host.join("secret")).unwrap();
        fs::write(host.join("secret").join("y.bin"), "y").unwrap();
        fs::write(host.join("private.tsv"), "p").unwrap();
        fs::write(sandbox.join("private.tsv"), "").unwrap();
        let held_host = [PathBuf::from("secret"), host.join("private.tsv")];
        let held_sandbox = [PathBuf::from("secret"), sandbox.join("private.tsv")];
        assert_eq!(fp(&host, &held_host), fp(&sandbox, &held_sandbox));
        // nothing else changes: the fingerprint is the one without any held-out data
        assert_eq!(fp(&host, &held_host), base);
        // ordinary data still counts
        fs::write(host.join("fleet").join("b.bin"), "b").unwrap();
        assert_ne!(fp(&host, &held_host), base);
        let _ = fs::remove_dir_all(&d);
    }

    #[cfg(unix)]
    #[test]
    fn a_held_out_file_bound_to_dev_null_is_left_out() {
        // a symlink to /dev/null stands in for the sandbox's bind mount: same metadata as read through it
        let d = tmp("hofp-null");
        let fp = |root: &Path| {
            let mut h = Fnv::new();
            bench_data_fingerprint(root, &[], &mut h);
            h.hex()
        };
        let (host, sandbox) = (d.join("host"), d.join("sandbox"));
        fs::create_dir_all(&host).unwrap();
        fs::create_dir_all(&sandbox).unwrap();
        fs::write(host.join("heldout-list.txt"), "secret paths").unwrap();
        std::os::unix::fs::symlink("/dev/null", sandbox.join("heldout-list.txt")).unwrap();
        assert_eq!(fp(&host), fp(&sandbox));
        let _ = fs::remove_dir_all(&d);
    }

    #[test]
    fn the_toolchain_fingerprint_names_what_changed() {
        let mut a = BTreeMap::new();
        a.insert("rustc".to_string(), "1".to_string());
        a.insert("lean".to_string(), "2".to_string());
        let mut b = a.clone();
        assert_eq!(toolchain_fingerprint(&a), toolchain_fingerprint(&b));
        b.insert("lean".to_string(), "3".to_string());
        assert_ne!(toolchain_fingerprint(&a), toolchain_fingerprint(&b));
    }

    #[test]
    fn non_finite_statistics_survive_the_file() {
        use crate::stats::ClassStat;
        // NaN and ±∞ are written as null; reading them back must not fail
        let mut pt = crate::stats::blank_stat(1);
        (pt.weight, pt.new_ns, pt.gain, pt.lo, pt.new_spread, pt.old_q) = (f64::NAN, f64::INFINITY, f64::NAN, f64::NEG_INFINITY, f64::NAN, Some([1.0, 2.0, f64::NAN, 3.0, 4.0]));
        let st = Stats { method: "weighted".into(), paired: true, gain: f64::NAN, lo: f64::NEG_INFINITY, hi: f64::INFINITY, confidence: 0.95, resamples: 10, points: vec![pt], classes: vec![ClassStat { class: "c".into(), weight: 0.0, gain: f64::NAN, lo: f64::NAN, hi: f64::NAN }], interval: "t".into(), samples: 0 };
        let m = Measurement { ns_per_iter: vec![f64::NAN, 1.0], median_ns: f64::NAN, min_ns: f64::INFINITY, max_ns: 0.0, iters_per_batch: 1, total_secs: f64::NAN, ..Default::default() };
        let r = RoundRecord { cycle: 3, held: true, stats: Some(st), baseline: Some(m.clone()), candidate: Some(m), advice: Some(Advice { gain: Some(f64::NAN), ..Default::default() }), ..Default::default() };
        let text = serde_json::to_string_pretty(&r).unwrap();
        let back: RoundRecord = serde_json::from_str(&text).unwrap_or_else(|e| panic!("{e}: {text}"));
        let st = back.stats.unwrap();
        assert!(st.gain.is_nan() && st.lo.is_nan() && st.points[0].new_ns.is_nan() && st.classes[0].gain.is_nan());
        assert!(back.baseline.unwrap().ns_per_iter[0].is_nan());
        assert_eq!(back.advice.unwrap().gain, None);
        // the optimize history too
        let log = OptimizeLog { baseline_ns: f64::NAN, current_ns: f64::INFINITY, current_points: vec![(1, None, f64::NAN)], ..Default::default() };
        let back: OptimizeLog = serde_json::from_str(&serde_json::to_string(&log).unwrap()).unwrap();
        assert!(back.baseline_ns.is_nan() && back.current_points[0].2.is_nan());
    }

    #[test]
    fn exit_codes_are_distinct_and_named() {
        let codes = [EXIT_ACCEPTED, EXIT_ERROR, EXIT_USAGE, EXIT_API_ERROR, EXIT_REJECTED, EXIT_HELD, EXIT_PENDING, EXIT_STALE, EXIT_INTERRUPTED, EXIT_NOTHING_HELD];
        let set: std::collections::BTreeSet<u8> = codes.iter().copied().collect();
        assert_eq!(set.len(), codes.len());
        // `verify`'s 3 (specification only) is not reused
        assert!(!set.contains(&3));
        for c in codes {
            assert_ne!(outcome_name(c), "other");
        }
    }

    #[test]
    fn the_round_record_survives_the_file() {
        let r = RoundRecord {
            cycle: 7,
            job: "j".into(),
            jail: PathBuf::from("/x/jail"),
            agent: "custom".into(),
            verdict: "held (advice: accept)".into(),
            held: true,
            advice: Some(Advice { accept: true, verdict: "accepted (5.0% better)".into(), gain: Some(0.05), judge: "default".into(), threshold: 0.03, ..Default::default() }),
            fingerprints: Some(Fingerprints { checkpoint: "a".into(), solution: "a".into(), candidate: "b".into(), toolchain: "c".into(), toolchain_parts: BTreeMap::new(), workload: String::new() }),
            ..Default::default()
        };
        let back: RoundRecord = serde_json::from_str(&serde_json::to_string(&r).unwrap()).unwrap();
        assert_eq!(back.cycle, 7);
        assert_eq!(back.fingerprints, r.fingerprints);
        let rep = Report::new("pending", EXIT_HELD, "", Some(back));
        let v: serde_json::Value = serde_json::from_str(&serde_json::to_string(&rep).unwrap()).unwrap();
        assert_eq!(v["schema"], SCHEMA);
        assert_eq!(v["outcome"], "held");
        assert_eq!(v["exit_code"], 11);
        assert_eq!(v["round"]["advice"]["gain"], 0.05);
        assert_eq!(Report::new("reject", EXIT_ACCEPTED, "", None).outcome, "discarded");
        assert_eq!(Report::new("pending", EXIT_ACCEPTED, "", None).outcome, "none_held");
        assert_eq!(Report::new("accept", EXIT_ACCEPTED, "", None).outcome, "accepted");
    }
}
