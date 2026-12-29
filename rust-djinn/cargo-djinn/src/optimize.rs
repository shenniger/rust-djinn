//! `cargo djinn optimize`: hill-climb on performance with an LLM, under the
//! verifier.
//!
//! 1. `verify` must pass (there is nothing to optimize otherwise).
//! 2. Baseline: time the workload (`bench`).
//! 3. Per cycle: checkpoint the verified solution and proofs; run an agent in
//!    a jail with the workload, the current timing, the acceptance rule and
//!    the history of earlier attempts; then `verify` — a failure reverts —
//!    and re-measure — not faster beyond noise and threshold reverts (noise:
//!    the batches' interquartile spread; a result better than the threshold
//!    but not the noise is re-measured with twice the batches first). Points
//!    with sizes are judged by their trade-off curve; points without (or all
//!    of one size) one by one: faster at some, slower at none. An accepted
//!    attempt becomes the new baseline and checkpoint.
//!    The jail also holds the toolbox (`tools/`, grown from the scripts
//!    agents leave in `newtools/`) and the previous round's `ANALYSIS.md`.
//! 4. After every round a post-mortem is written from the evidence (the
//!    diff, the measurement, the agent's hand-over and transcript); the
//!    prompt's history shows the post-mortems rather than the agents' own
//!    summaries (`--postmortem-agent none`: off). An optional ideator
//!    (`--ideator-agent`, off by default) banks ideas with evidence every
//!    `--ideator-every` rounds or after `--ideator-after-stalls` rounds without
//!    progress, and the next rounds get one each as a suggested direction.
//!    Finished jails' build output is pruned (`DJINN_KEEP_JAIL_BUILDS`).
//! 5. Stop after `--cycles`, when the estimated spend reaches `--limit`, when
//!    the agent stops on an API error (a usage limit: exit status 5, with the
//!    error printed), or on Ctrl-C, which kills the agent and restores the
//!    last known-good checkpoint.
//!
//! The history (`.djinnscratch/optimize.json`: the baseline, every attempt
//! and its verdict, the spend) survives a restart: a new run resumes it,
//! continues the cycle numbering, and counts `--cycles` and `--limit` over
//! all runs, so restarts never exceed the budget. A cycle the agent could not
//! work on (an API error) does not count. The crate as it is — it must
//! verify — is the starting point, re-measured; `implement -B` and `clean`
//! archive the history with the implementation it belongs to.
//!
//! An outside scheduler drives it one round at a time (docs/implementation-notes/OPTIMIZE.md):
//! `--round` runs one round and exits with its outcome; `--defer` holds a
//! measured round instead of judging it (the judge's verdict is advice), for
//! `optimize accept` / `reject` (`held`); `--json` reports the round, with the
//! statistics of `stats` (per-point intervals, the summed or weighted gain).
//! `--judge weighted` accepts on those statistics instead of `judge`.

use crate::agent::{self, Agent, Opts};
use crate::bench::{self, fmt_ns, Measurement};
use crate::config::*;
use crate::ideator::{self, Idea};
use crate::postmortem::{self, PostMortem};
use crate::status;
use crate::toolbox;
use crate::verify::{self, Log};
use serde::{Deserialize, Serialize};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::Arc;

pub struct OptOpts {
    pub cycles: Option<usize>,
    pub min_time: f64,
    pub batches: usize,
    /// points measured concurrently (multi-point workloads)
    pub jobs: usize,
    /// required relative improvement, e.g. 0.03
    pub threshold: f64,
    pub agent: Opts,
    /// the post-mortem writer and the ideator
    pub side: Side,
    /// `--round`: run exactly one round, then exit (its outcome is the exit status, `held::EXIT_*`)
    pub round: bool,
    /// `--defer`: a measured round is HELD instead of accepted or rejected; the judge's verdict is advice
    pub defer: bool,
    /// `--json`: the round's report as one JSON object on standard output (`held::Report`)
    pub json: bool,
    /// `--judge`: the acceptance rule
    pub judge: Judge,
    /// `--weights FILE`: the points' classes and weights (default: `<crate>/bench-weights.tsv` if present)
    pub weights: Option<PathBuf>,
    /// `--class-slack PCT`: `--judge weighted`'s per-class guard
    pub class_slack: f64,
    /// `--prompt-extra FILE`: re-read at the start of every round and appended to its prompt
    pub prompt_extra: Option<PathBuf>,
    /// `--paired`: measure each round against the checkpoint's runner (`bench::measure_paired`)
    pub paired: bool,
    /// `--rounds N`: rounds of ABBA per point when paired
    pub rounds: usize,
    /// `--max-minutes N`: the agent's time limit per round (fractions allowed)
    pub max_minutes: Option<f64>,
    /// `--resume`: continue the round an API error or the time limit cut short (`held::Resumable`); implies `round`
    pub resume: bool,
    /// `--prompt-template FILE`: the round prompt, with `{{placeholders}}` (`PROMPT_PLACEHOLDERS`)
    pub prompt_template: Option<PathBuf>,
    /// `--no-history`: no earlier attempts, post-mortems or previous hand-over in the prompt
    pub no_history: bool,
    /// `--unpinned POINTS` (paired): these points also run unpinned, reported apart (`bench::UnpinnedJob`)
    pub unpinned: Option<bench::UnpinnedJob>,
}

/// The acceptance rule.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub enum Judge {
    /// `judge`: the frontier rule for sized points, the summed time for independent points, the time for one
    #[default]
    Default,
    /// `stats::weighted_verdict`: the bootstrap interval of the summed (or, with weights, weighted) gain must clear
    /// the bar, no class (point) slower with confidence beyond the class slack
    Weighted,
}

impl Judge {
    pub fn parse(s: &str) -> Option<Judge> {
        match s {
            "default" => Some(Judge::Default),
            "weighted" => Some(Judge::Weighted),
            _ => None,
        }
    }
    pub fn name(self) -> &'static str {
        match self {
            Judge::Default => "default",
            Judge::Weighted => "weighted",
        }
    }
}

impl OptOpts {
    /// One round's worth of defaults around `agent`.
    pub fn new(agent: Opts) -> OptOpts {
        OptOpts { cycles: None, min_time: 5.0, batches: 5, jobs: 4, threshold: 0.03, agent, side: Side::default(), round: false, defer: false, json: false, judge: Judge::Default, weights: None, class_slack: crate::stats::CLASS_SLACK, prompt_extra: None, paired: false, rounds: 3, max_minutes: None, resume: false, prompt_template: None, no_history: false, unpinned: None }
    }
}

/// The one-shot calls around the rounds: the post-mortem after every round,
/// the ideator before some.
#[derive(Clone)]
pub struct Side {
    /// `--postmortem-agent none`: no post-mortems
    pub postmortem_off: bool,
    /// the post-mortem writer (default: the round's own agent; none for omp)
    pub postmortem: Option<Agent>,
    pub postmortem_model: Option<String>,
    pub postmortem_effort: Option<String>,
    pub postmortem_max_turns: usize,
    /// the ideator (`None`: off)
    pub ideator: Option<Agent>,
    /// fire every K rounds (0: never on a schedule)
    pub ideator_every: usize,
    /// fire after M rounds in a row without an accepted one (0: never)
    pub ideator_after_stalls: usize,
    pub ideator_model: Option<String>,
    pub ideator_effort: Option<String>,
    pub ideator_max_turns: usize,
}

impl Default for Side {
    fn default() -> Self {
        Side {
            postmortem_off: false,
            postmortem: None,
            postmortem_model: None,
            postmortem_effort: None,
            postmortem_max_turns: 16,
            ideator: None,
            ideator_every: 5,
            ideator_after_stalls: 2,
            ideator_model: None,
            ideator_effort: None,
            ideator_max_turns: 40,
        }
    }
}

impl Side {
    /// Who writes the post-mortem of a round run by `a`.
    fn postmortem_for(&self, a: Agent) -> Option<Agent> {
        if self.postmortem_off {
            None
        } else {
            self.postmortem.or(if matches!(a, Agent::Omp | Agent::Custom) { None } else { Some(a) })
        }
    }
}

/// Full post-mortems shown in a prompt; older ones get one line each.
const FULL_POSTMORTEMS: usize = 8;

/// The verdict of a cycle whose agent stopped on an API error.
const API_ERROR_VERDICT: &str = "agent stopped on an API error";

/// The verdict of a round whose jail ends with the checkpoint's solution and proofs: neither verified nor measured.
pub const NO_CHANGE_VERDICT: &str = "no change: the agent left the solution and proofs as the checkpoint has them (not verified, not measured)";

/// The session a resumed round continues, and why it continues none when it has one: the recorded session only
/// when the agent now is the one that ran the round and can resume sessions (`agent::can_resume_session`: claude,
/// agy and custom; a Codex thread id or an omp session is not continued, and another agent's session means nothing).
pub fn resume_session(r: &crate::held::Resumable, agent: Agent) -> (Option<String>, Option<String>) {
    match &r.session_id {
        None => (None, None),
        Some(_) if r.agent != agent.name() => (None, Some(format!("round {} ran under {}, not {}: its session is not continued", r.cycle, r.agent, agent.name()))),
        Some(_) if !agent::can_resume_session(agent) => (None, Some(format!("{} sessions cannot be continued (claude, agy and custom agents can)", agent.name()))),
        Some(s) => (Some(s.clone()), None),
    }
}

/// The time limit of a resumed run: `--max-minutes` is the round's total over every run, so what is left of it
/// after `elapsed_secs`; an error when nothing is.
pub fn resume_minutes(cap: Option<f64>, elapsed_secs: u64) -> Result<Option<f64>, String> {
    match cap {
        None => Ok(None),
        Some(m) => {
            let left = m - elapsed_secs as f64 / 60.0;
            if left <= 0.0 {
                Err(format!("it already ran {}m{:02}s, its whole --max-minutes {m}: give a larger --max-minutes to continue it, or run a new round", elapsed_secs / 60, elapsed_secs % 60))
            } else {
                Ok(Some(left))
            }
        }
    }
}

/// The verdict of a round Ctrl-C cut short while its files were verified.
pub const INTERRUPTED_VERIFY: &str = "interrupted (during the verify)";

/// A round Ctrl-C cut short before its verdict (while the agent ran, or during the verify or a measurement); not a
/// round cut short by its time limit (`interrupted (round time limit: …)`), which used its time.
pub fn interrupted_by_user(verdict: &str) -> bool {
    verdict == "interrupted" || verdict.starts_with("interrupted (during")
}

/// `held::Advice::note` of a `--judge weighted` verdict without `--paired`.
pub const WEIGHTED_UNPAIRED_NOTE: &str = "advisory: --judge weighted without --paired compares against the run's baseline, measured at another time; drift between the two is not in the interval";

/// Exit status of `optimize` when the agent stopped on an API error.
pub const EXIT_API_ERROR: u8 = 5;

#[derive(Serialize, Deserialize, Clone, Debug)]
pub struct Attempt {
    pub cycle: usize,
    pub job: String,
    /// accepted | not faster | did not verify (<stage>) | interrupted | agent failed
    pub verdict: String,
    pub ns: Option<f64>,
    /// multi-point workloads: (point, size, median ns) per point
    #[serde(default, deserialize_with = "crate::stats::nf::points")]
    pub points: Vec<(u64, Option<u64>, f64)>,
    pub summary: String,
    pub cost_usd: Option<f64>,
    pub cost_is_estimate: bool,
    pub tokens_in: u64,
    pub tokens_out: u64,
    pub elapsed_secs: u64,
    /// the agent that ran the round
    #[serde(default)]
    pub agent: String,
    /// the round's post-mortem
    #[serde(default)]
    pub postmortem: Option<PostMortem>,
    /// the agent's `ANALYSIS.md`
    #[serde(default)]
    pub analysis: Option<String>,
    /// the ideator's idea the round got
    #[serde(default)]
    pub idea_id: Option<usize>,
}

#[derive(Serialize, Deserialize, Clone, Debug, Default)]
pub struct OptimizeLog {
    pub started: u64,
    pub finished: Option<u64>,
    #[serde(deserialize_with = "crate::stats::nf::f64")]
    pub baseline_ns: f64,
    #[serde(deserialize_with = "crate::stats::nf::f64")]
    pub current_ns: f64,
    #[serde(default, deserialize_with = "crate::stats::nf::points")]
    pub baseline_points: Vec<(u64, Option<u64>, f64)>,
    #[serde(default, deserialize_with = "crate::stats::nf::points")]
    pub current_points: Vec<(u64, Option<u64>, f64)>,
    pub attempts: Vec<Attempt>,
    pub accepted: usize,
    pub spent_usd: f64,
    pub interrupted: bool,
    /// the ideator's bank
    #[serde(default)]
    pub ideas: Vec<Idea>,
    /// the cycle the ideator last ran before
    #[serde(default)]
    pub last_ideator: Option<usize>,
}

impl OptimizeLog {
    pub fn path(cfg: &Config) -> PathBuf {
        cfg.state_dir().join("optimize.json")
    }
    pub fn load(cfg: &Config) -> Option<OptimizeLog> {
        serde_json::from_str(&fs::read_to_string(Self::path(cfg)).ok()?).ok()
    }
    pub(crate) fn save(&self, cfg: &Config) {
        let _ = fs::create_dir_all(cfg.state_dir());
        if let Ok(s) = serde_json::to_string_pretty(self) {
            let _ = fs::write(Self::path(cfg), s);
        }
    }
    pub fn speedup(&self) -> f64 {
        if self.current_ns > 0.0 {
            self.baseline_ns / self.current_ns
        } else {
            1.0
        }
    }
    /// The cycles that count toward `--cycles`: every attempt but those the
    /// agent could not work on (it stopped on an API error) and those Ctrl-C
    /// cut short before a verdict (`interrupted_by_user`).
    pub fn cycles_done(&self) -> usize {
        self.attempts.iter().filter(|a| a.verdict != API_ERROR_VERDICT && !interrupted_by_user(&a.verdict)).count()
    }
    /// The number of the next cycle: numbering continues across restarts.
    fn next_cycle(&self) -> usize {
        self.attempts.iter().map(|a| a.cycle).max().unwrap_or(0) + 1
    }
    /// The history of an earlier run, to continue: open again.
    fn resumed(mut self) -> OptimizeLog {
        self.finished = None;
        self.interrupted = false;
        self
    }
    pub fn summary_line(&self) -> String {
        format!(
            "optimize: {} → {} per iteration ({:.2}×), {} attempt(s), {} accepted, spent ~${:.2}{}",
            fmt_ns(self.baseline_ns),
            fmt_ns(self.current_ns),
            self.speedup(),
            self.attempts.len(),
            self.accepted,
            self.spent_usd,
            if self.interrupted { ", interrupted" } else { "" }
        )
    }
}

// ------------------------------------------------------------- frontier
//
// A multi-point workload (a compression level per point) is judged as lean-zip
// judges codecs: by the trade-off curve, not by any one point. Each point is
// (size, time); the achievable frontier is the lower convex hull — blending
// two adjacent points reaches every point on the segment between them — and
// a version is better when its frontier is nowhere above the old one and
// below it somewhere. Point labels carry no meaning: a level may change what
// it does, as long as the curve improves.

/// The lower-left convex hull of (size, time) points, sorted by size: the
/// trade-off curve, with dominated points dropped.
pub fn frontier(points: &[(f64, f64)]) -> Vec<(f64, f64)> {
    let mut ps: Vec<(f64, f64)> = points.iter().copied().filter(|p| p.0.is_finite() && p.1.is_finite()).collect();
    ps.sort_by(|a, b| a.0.partial_cmp(&b.0).unwrap().then(a.1.partial_cmp(&b.1).unwrap()));
    // dominated: not strictly faster than a smaller-or-equal point
    let mut best = f64::INFINITY;
    let mut kept = Vec::new();
    for p in ps {
        if p.1 < best {
            best = p.1;
            kept.push(p);
        }
    }
    // lower hull (monotone chain)
    let cross = |o: (f64, f64), a: (f64, f64), b: (f64, f64)| (a.0 - o.0) * (b.1 - o.1) - (a.1 - o.1) * (b.0 - o.0);
    let mut hull: Vec<(f64, f64)> = Vec::new();
    for p in kept {
        while hull.len() >= 2 && cross(hull[hull.len() - 2], hull[hull.len() - 1], p) <= 0.0 {
            hull.pop();
        }
        hull.push(p);
    }
    hull
}

/// The frontier's time at a size: interpolated between vertices; its last
/// time beyond the largest size; `None` below the smallest (unreachable).
pub fn time_at(hull: &[(f64, f64)], size: f64) -> Option<f64> {
    let first = hull.first()?;
    if size < first.0 {
        return None;
    }
    for w in hull.windows(2) {
        if size <= w[1].0 {
            let t = if w[1].0 > w[0].0 { (size - w[0].0) / (w[1].0 - w[0].0) } else { 1.0 };
            return Some(w[0].1 + t * (w[1].1 - w[0].1));
        }
    }
    hull.last().map(|p| p.1)
}

/// The frontier's size at a time, by the same interpolation; `None` if no
/// point is that fast.
pub fn size_at(hull: &[(f64, f64)], time: f64) -> Option<f64> {
    let last = hull.last()?;
    if time < last.1 {
        return None;
    }
    for w in hull.windows(2) {
        if time >= w[1].1 {
            let t = if w[0].1 > w[1].1 { (w[0].1 - time) / (w[0].1 - w[1].1) } else { 0.0 };
            return Some(w[0].0 + t.clamp(0.0, 1.0) * (w[1].0 - w[0].0));
        }
    }
    hull.first().map(|p| p.0)
}

/// The verdict on a new measurement against the current one, by the frontier
/// rule: `Ok(improvement)` (the largest relative gain at a matched size or a
/// matched time, at least `required`), or `Err(why)`.
pub fn frontier_verdict(old: &Measurement, new: &Measurement, required: f64, size_required: f64) -> Result<f64, String> {
    let pts = |m: &Measurement| m.points.iter().map(|p| (p.size.unwrap_or(0) as f64, p.median_ns)).collect::<Vec<_>>();
    let (oh, nh) = (frontier(&pts(old)), frontier(&pts(new)));
    let (Some(of), Some(nf)) = (oh.first(), nh.first()) else { return Err("no points".into()) };
    if nf.0 > of.0 {
        return Err(format!("the densest point grew: {} → {} bytes (the frontier must still reach the old smallest size)", of.0, nf.0));
    }
    let mut best = f64::NEG_INFINITY;
    for &(s, t) in &oh {
        let nt = time_at(&nh, s).unwrap_or(f64::INFINITY);
        if nt > t * (1.0 + required) {
            return Err(format!("slower at size {}: {} → {} ({:+.1}%)", s, fmt_ns(t), fmt_ns(nt), (nt / t - 1.0) * 100.0));
        }
        best = best.max(1.0 - nt / t);
        if let Some(ns) = size_at(&nh, t) {
            // sizes are exact: a density gain needs only the threshold, not the noise
            let gain = 1.0 - ns / s;
            if gain >= size_required {
                best = best.max(gain.max(required));
            }
        }
    }
    // the new fastest point must not be slower than the old fastest
    if let (Some(ol), Some(nl)) = (oh.last(), nh.last()) {
        if nl.1 > ol.1 * (1.0 + required) {
            return Err(format!("the fastest point slowed: {} → {}", fmt_ns(ol.1), fmt_ns(nl.1)));
        }
    }
    if best >= required {
        Ok(best)
    } else {
        Err(format!("not better: best gain at a matched size or time {:+.1}%, needed {:.1}%", best * 100.0, required * 100.0))
    }
}

/// The verdict for independent points (`Measurement::independent_points`:
/// no sizes, or all equal — a frontier would collapse to the fastest point):
/// the summed time improves by at least the bar, and no point is slower by
/// more than `POINT_LOSS` (or its noise, if larger). The bar is `threshold`,
/// or with `noisy` the time-weighted spread of the points' batches if
/// larger (so a short noisy point cannot veto a gain on the long ones).
pub const POINT_LOSS: f64 = 0.15;
pub fn points_verdict(old: &Measurement, new: &Measurement, threshold: f64, noisy: bool) -> Result<f64, String> {
    let (mut ot, mut nt, mut on, mut nn) = (0.0, 0.0, 0.0, 0.0);
    for op in &old.points {
        let Some(np) = new.points.iter().find(|p| p.id == op.id) else { return Err(format!("point {} is missing", op.id)) };
        let cap = if noisy { POINT_LOSS.max(op.noise()).max(np.noise()) } else { POINT_LOSS };
        let gain = 1.0 - np.median_ns / op.median_ns;
        if gain < -cap {
            return Err(format!("slower at point {}: {} → {} ({:+.1}%, allowed {:.1}%)", op.id, fmt_ns(op.median_ns), fmt_ns(np.median_ns), -gain * 100.0, cap * 100.0));
        }
        ot += op.median_ns;
        nt += np.median_ns;
        on += op.median_ns * op.noise();
        nn += np.median_ns * np.noise();
    }
    let bar = if noisy { threshold.max(on / ot).max(nn / nt) } else { threshold };
    let gain = 1.0 - nt / ot;
    if gain >= bar {
        Ok(gain)
    } else {
        Err(format!("not faster in total: {} → {} ({:+.1}%, needed {:.1}%)", fmt_ns(ot), fmt_ns(nt), -gain * 100.0, bar * 100.0))
    }
}

/// The verdict on `new` against `current`: `Ok(improvement)` or `Err(why)`.
/// With `noisy`, the bar is the threshold or the batches' spread if larger;
/// without, the threshold alone (to tell a borderline result, which is
/// re-measured rather than rejected).
pub fn judge(current: &Measurement, new: &Measurement, threshold: f64, size_required: f64, noisy: bool) -> Result<f64, String> {
    if current.independent_points() && new.independent_points() {
        return points_verdict(current, new, threshold, noisy);
    }
    let required = if noisy { threshold.max(current.noise()).max(new.noise()) } else { threshold };
    if new.is_multi() {
        frontier_verdict(current, new, required, size_required)
    } else {
        let improvement = 1.0 - new.median_ns / current.median_ns;
        if improvement >= required {
            Ok(improvement)
        } else {
            Err(format!("not faster ({:+.1}%, needed {:.1}%)", improvement * 100.0, required * 100.0))
        }
    }
}

pub(crate) fn point_list(m: &Measurement) -> Vec<(u64, Option<u64>, f64)> {
    m.points.iter().map(|p| (p.id, p.size, p.median_ns)).collect()
}

#[cfg(test)]
mod frontier_tests {
    use super::*;
    use crate::bench::Point;
    fn m(pts: &[(u64, u64, f64)]) -> Measurement {
        let points: Vec<Point> = pts.iter().map(|&(id, size, ns)| Point { id, ns_per_iter: vec![ns], median_ns: ns, min_ns: ns, max_ns: ns, iters_per_batch: 1, size: Some(size), ..Default::default() }).collect();
        Measurement { ns_per_iter: vec![], median_ns: points.iter().map(|p| p.median_ns).sum(), min_ns: 0.0, max_ns: 0.0, iters_per_batch: 1, total_secs: 0.0, points, ..Default::default() }
    }
    #[test]
    fn hull_drops_dominated() {
        let h = frontier(&[(100.0, 10.0), (90.0, 20.0), (95.0, 25.0), (80.0, 40.0)]);
        assert_eq!(h, vec![(80.0, 40.0), (90.0, 20.0), (100.0, 10.0)]);
    }
    #[test]
    fn faster_everywhere_is_accepted() {
        let old = m(&[(1, 100, 10.0), (2, 90, 20.0), (3, 80, 40.0)]);
        let new = m(&[(1, 100, 9.0), (2, 90, 18.0), (3, 80, 36.0)]);
        assert!(frontier_verdict(&old, &new, 0.03, 0.005).unwrap() > 0.09);
    }
    #[test]
    fn relabelled_levels_are_fine() {
        let old = m(&[(1, 100, 10.0), (2, 90, 20.0), (3, 80, 40.0)]);
        let new = m(&[(3, 100, 9.0), (1, 90, 18.0), (2, 80, 36.0)]);
        assert!(frontier_verdict(&old, &new, 0.03, 0.005).is_ok());
    }
    #[test]
    fn losing_density_is_rejected() {
        let old = m(&[(1, 100, 10.0), (2, 80, 40.0)]);
        let new = m(&[(1, 100, 5.0), (2, 85, 20.0)]);
        assert!(frontier_verdict(&old, &new, 0.03, 0.005).is_err());
    }
    #[test]
    fn slower_at_matched_size_is_rejected() {
        let old = m(&[(1, 100, 10.0), (2, 90, 20.0), (3, 80, 40.0)]);
        let new = m(&[(1, 100, 10.0), (2, 90, 30.0), (3, 80, 40.0)]);
        assert!(frontier_verdict(&old, &new, 0.03, 0.005).is_err());
    }
    #[test]
    fn denser_at_same_speed_is_accepted() {
        let old = m(&[(1, 100, 10.0), (2, 80, 40.0)]);
        let new = m(&[(1, 98, 10.0), (2, 78, 40.0)]);
        assert!(frontier_verdict(&old, &new, 0.03, 0.005).is_ok());
    }
    #[test]
    fn noise_level_change_is_rejected() {
        let old = m(&[(1, 100, 10.0), (2, 80, 40.0)]);
        let new = m(&[(1, 100, 9.9), (2, 80, 39.8)]);
        assert!(frontier_verdict(&old, &new, 0.03, 0.005).is_err());
    }
}

// ----------------------------------------------------------- checkpoints

pub fn checkpoint_dir(cfg: &Config) -> PathBuf {
    cfg.state_dir().join("optimize").join("checkpoint")
}

fn copy_tree(src: &Path, dst: &Path) -> Result<(), String> {
    if src.is_dir() {
        fs::create_dir_all(dst).map_err(|e| e.to_string())?;
        for e in fs::read_dir(src).map_err(|e| e.to_string())?.flatten() {
            copy_tree(&e.path(), &dst.join(e.file_name()))?;
        }
    } else {
        if let Some(p) = dst.parent() {
            fs::create_dir_all(p).map_err(|e| e.to_string())?;
        }
        fs::copy(src, dst).map_err(|e| format!("{}: {e}", src.display()))?;
    }
    Ok(())
}

/// Save the (verified) solution and proofs as the last known-good state. Atomic: the new checkpoint is written
/// beside the old one (`checkpoint.new`) and swapped in by renames, so a failure at any point leaves the old
/// checkpoint as it was.
pub(crate) fn checkpoint(cfg: &Config) -> Result<(), String> {
    let d = checkpoint_dir(cfg);
    let (new, old) = (d.with_extension("new"), d.with_extension("old"));
    let _ = fs::remove_dir_all(&new);
    let written = (|| -> Result<(), String> {
        copy_tree(&cfg.solution_dir(), &new.join("solution"))?;
        copy_tree(&cfg.proof_main(), &new.join("Proofs.main"))?;
        if cfg.proof_helpers().is_dir() {
            copy_tree(&cfg.proof_helpers(), &new.join("Proofs"))?;
        }
        Ok(())
    })();
    if let Err(e) = written {
        let _ = fs::remove_dir_all(&new);
        return Err(format!("writing {}: {e}", new.display()));
    }
    let _ = fs::remove_dir_all(&old);
    if d.exists() {
        if let Err(e) = fs::rename(&d, &old) {
            let _ = fs::remove_dir_all(&new);
            return Err(format!("{}: {e}", d.display()));
        }
    }
    if let Err(e) = fs::rename(&new, &d) {
        let _ = fs::rename(&old, &d);
        let _ = fs::remove_dir_all(&new);
        return Err(format!("{}: {e}", new.display()));
    }
    let _ = fs::remove_dir_all(&old);
    // the crate is the checkpoint: no round's files are left in it unjudged
    clear_round_marker(cfg);
    Ok(())
}

/// Do the solution and proofs match the last checkpoint?
fn same_as_checkpoint(cfg: &Config) -> bool {
    let d = checkpoint_dir(cfg);
    same_tree(&cfg.solution_dir(), &d.join("solution")) && same_tree(&cfg.proof_main(), &d.join("Proofs.main")) && same_tree(&cfg.proof_helpers(), &d.join("Proofs"))
}

/// Two files or directory trees with the same names and contents (both
/// absent counts as the same).
fn same_tree(a: &Path, b: &Path) -> bool {
    match (a.is_dir(), b.is_dir()) {
        (true, true) => {
            let names = |p: &Path| -> Vec<std::ffi::OsString> {
                let mut v: Vec<_> = fs::read_dir(p).into_iter().flatten().flatten().map(|e| e.file_name()).collect();
                v.sort();
                v
            };
            let (na, nb) = (names(a), names(b));
            na == nb && na.iter().all(|n| same_tree(&a.join(n), &b.join(n)))
        }
        (false, false) => match (fs::read(a), fs::read(b)) {
            (Ok(x), Ok(y)) => x == y,
            (Err(_), Err(_)) => !a.exists() && !b.exists(),
            _ => false,
        },
        _ => false,
    }
}

// ------------------------------------------------- a verified checkpoint

/// `.djinnscratch/optimize/verified.json`: a verify PASSed on the crate exactly as the checkpoint holds it, and
/// what that PASS depended on. A round that starts on the same solution, proofs, specification, toolchain and
/// `cargo-djinn` skips the confirming verify (`verified_unchanged`); any difference, or a record that cannot be
/// read, verifies as before. Under `--paired` it also holds the latest measurement of that checkpoint, which the
/// round reuses instead of an unpaired baseline (the verdict compares the two sides of the paired measurement).
#[derive(Serialize, Deserialize, Clone, Debug, Default)]
pub struct VerifiedStamp {
    /// `held::checkpoint_fingerprint` (the crate's `held::crate_fingerprint` was the same)
    pub checkpoint: String,
    /// the report's `run.evidence` (every solution and proof-project file)
    pub evidence: String,
    /// the report's time
    pub report_time: u64,
    /// `spec_fingerprint`: what Charon and the specification parser read
    pub spec: String,
    /// `held::toolchain_fingerprint`
    pub toolchain: String,
    /// the running `cargo-djinn`'s size and modification time
    pub cargo_djinn: String,
    /// the latest measurement of this checkpoint (a paired round's yardstick side, or the candidate's side of an
    /// accepted round, or an unpaired baseline)
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub measurement: Option<Measurement>,
}

pub fn verified_path(cfg: &Config) -> PathBuf {
    cfg.state_dir().join("optimize").join("verified.json")
}

/// The bytes the verifier's translation and the specification parser read: the manifest, `src/` and the solution,
/// the specification files as written wherever they are, and per Djinn dependency (recursively) its name, version,
/// features, manifest, `src/`, specification files, `report.toml` and solution. Read from disk, never from an
/// expansion, so the same files give the same fingerprint in every process.
pub fn spec_fingerprint(cfg: &Config) -> String {
    let mut h = crate::held::Fnv::new();
    for (p, b) in verify::source_snapshot(cfg) {
        h.eat(cfg.rel(&p).as_bytes());
        h.eat(&[0]);
        h.eat(&b);
        h.eat(&[0xff]);
    }
    for f in cfg.spec_sources() {
        eat_file(&mut h, &cfg.rel(&f.path), &f.path);
    }
    eat_deps_of(&mut h, cfg);
    h.hex()
}

/// The Djinn dependencies (recursively): name, version, features, manifest, `src/`, specification files,
/// `report.toml` and solution. Part of `spec_fingerprint` and of `held::workload_fingerprint`.
pub(crate) fn deps_fingerprint(cfg: &Config) -> String {
    let mut h = crate::held::Fnv::new();
    eat_deps_of(&mut h, cfg);
    h.hex()
}

fn eat_file(h: &mut crate::held::Fnv, label: &str, p: &Path) {
    h.eat(label.as_bytes());
    h.eat(&[0]);
    match fs::read(p) {
        Ok(b) => h.eat(&b),
        Err(_) => h.eat(b"(absent)"),
    }
    h.eat(&[0xff]);
}

fn eat_deps_of(h: &mut crate::held::Fnv, cfg: &Config) {
    fn eat_tree(h: &mut crate::held::Fnv, root: &Path, d: &Path) {
        let mut names: Vec<PathBuf> = fs::read_dir(d).into_iter().flatten().flatten().map(|e| e.path()).collect();
        names.sort();
        for p in names {
            if p.is_dir() {
                eat_tree(h, root, &p);
            } else {
                eat_file(h, &p.strip_prefix(root).unwrap_or(&p).to_string_lossy(), &p);
            }
        }
    }
    fn eat_deps(h: &mut crate::held::Fnv, deps: &[djinn_syntax::project::Dep]) {
        for d in deps {
            h.eat(format!("dep {} {} {:?} {}", d.name, d.version, d.features, d.ns).as_bytes());
            eat_file(h, "Cargo.toml", &d.dir.join("Cargo.toml"));
            eat_tree(h, &d.dir, &d.dir.join("src"));
            for f in &d.specs {
                eat_file(h, &f.path.to_string_lossy(), &f.path);
            }
            eat_file(h, "report.toml", &d.work_dir.join("report.toml"));
            eat_tree(h, &d.work_dir, &d.work_dir.join("solution"));
            eat_deps(h, &d.deps);
        }
    }
    match &cfg.deps_error {
        Some(e) => h.eat(format!("deps error: {e}").as_bytes()),
        None => eat_deps(h, &cfg.deps),
    }
}

fn exe_id() -> String {
    std::env::current_exe()
        .and_then(|p| fs::metadata(&p).map(|m| (p, m)))
        .map(|(p, m)| format!("{} {} {:?}", p.display(), m.len(), m.modified().ok().and_then(|t| t.duration_since(std::time::UNIX_EPOCH).ok()).map(|d| d.as_nanos())))
        .unwrap_or_else(|e| format!("unknown: {e}"))
}

/// The stamp the crate would get now, or why it gets none: the report must be a PASS of the files on disk, and
/// those must be the checkpoint's.
fn stamp_now(cfg: &Config) -> Result<VerifiedStamp, String> {
    let r = verify::Report::load(cfg).ok_or("no verify report")?;
    if !r.pass {
        return Err(format!("the last verify FAILed (stage {})", r.stage));
    }
    if let Some(m) = status::evidence_check(cfg, &r).message() {
        return Err(m);
    }
    if !checkpoint_dir(cfg).join("solution").exists() {
        return Err("no checkpoint".into());
    }
    let ck = crate::held::checkpoint_fingerprint(cfg);
    if crate::held::crate_fingerprint(cfg) != ck {
        return Err("the solution or proofs differ from the checkpoint".into());
    }
    Ok(VerifiedStamp {
        checkpoint: ck,
        evidence: r.evidence,
        report_time: r.time,
        spec: spec_fingerprint(cfg),
        toolchain: crate::held::toolchain_fingerprint(&crate::held::toolchain_parts(cfg)),
        cargo_djinn: exe_id(),
        measurement: None,
    })
}

fn load_stamp(cfg: &Config) -> Option<VerifiedStamp> {
    serde_json::from_str(&fs::read_to_string(verified_path(cfg)).ok()?).ok()
}

fn save_stamp(cfg: &Config, s: &VerifiedStamp) {
    let p = verified_path(cfg);
    let _ = fs::create_dir_all(p.parent().unwrap());
    let tmp = p.with_extension("json.tmp");
    if fs::write(&tmp, serde_json::to_string_pretty(s).unwrap_or_default()).is_ok() {
        let _ = fs::rename(&tmp, &p);
    }
}

/// After a verify PASSed and the checkpoint holds the crate: record it (the measurement stays when the checkpoint
/// did). When the crate does not qualify, the record goes, so the next round verifies.
pub(crate) fn record_verified(cfg: &Config) {
    match stamp_now(cfg) {
        Ok(mut s) => {
            if let Some(old) = load_stamp(cfg).filter(|o| o.checkpoint == s.checkpoint) {
                s.measurement = old.measurement;
            }
            save_stamp(cfg, &s);
        }
        Err(_) => forget_verified(cfg),
    }
}

pub(crate) fn forget_verified(cfg: &Config) {
    let _ = fs::remove_file(verified_path(cfg));
}

/// Keep `m` as the latest measurement of the checkpoint, when the record is the checkpoint's.
pub(crate) fn record_measurement(cfg: &Config, m: &Measurement) {
    if let Some(mut s) = load_stamp(cfg).filter(|s| s.checkpoint == crate::held::checkpoint_fingerprint(cfg)) {
        s.measurement = Some(m.clone());
        save_stamp(cfg, &s);
    }
}

/// The record, when it still describes the crate on disk in every part; otherwise what differs.
pub fn verified_unchanged(cfg: &Config) -> Result<VerifiedStamp, String> {
    let old = load_stamp(cfg).ok_or("no record of a verified checkpoint")?;
    let now = stamp_now(cfg)?;
    let differs = [
        (old.checkpoint != now.checkpoint, "the checkpoint changed"),
        (old.evidence != now.evidence || old.report_time != now.report_time, "the verify report changed"),
        (old.spec != now.spec, "the specification or crate sources changed"),
        (old.toolchain != now.toolchain, "the toolchain, build flags or workload changed"),
        (old.cargo_djinn != now.cargo_djinn, "cargo-djinn changed"),
    ];
    match differs.iter().find(|(d, _)| *d) {
        Some((_, why)) => Err(why.to_string()),
        None => Ok(old),
    }
}

// ------------------------------------------------- a round under way

/// `.djinnscratch/optimize/round.json`: a round is under way. Written before the agent starts, removed once the crate
/// is the checkpoint again (`revert`) or the new checkpoint (`checkpoint`). The agent's verifies and the round's own
/// verify sync the jail's files into the crate, so while this record exists the crate may hold files no verdict was
/// given on. A run that finds it at its start (the previous one was killed mid-round: during the agent, its verify or
/// the verdict's measurement) puts the crate back to the checkpoint instead of adopting it.
#[derive(Serialize, Deserialize, Clone, Debug, Default, PartialEq)]
pub struct RoundMarker {
    pub cycle: usize,
    pub started: u64,
    /// `held::checkpoint_fingerprint` when the round started
    pub checkpoint: String,
}

pub fn round_marker_path(cfg: &Config) -> PathBuf {
    cfg.state_dir().join("optimize").join("round.json")
}

pub fn load_round_marker(cfg: &Config) -> Option<RoundMarker> {
    serde_json::from_str(&fs::read_to_string(round_marker_path(cfg)).ok()?).ok()
}

fn save_round_marker(cfg: &Config, m: &RoundMarker) -> Result<(), String> {
    let p = round_marker_path(cfg);
    let _ = fs::create_dir_all(p.parent().unwrap());
    let tmp = p.with_extension("json.tmp");
    fs::write(&tmp, serde_json::to_string_pretty(m).unwrap_or_default()).map_err(|e| format!("{}: {e}", tmp.display()))?;
    fs::rename(&tmp, &p).map_err(|e| format!("{}: {e}", p.display()))
}

/// The round is over and the crate is the checkpoint (or `implement` / `clean` take the crate over).
pub fn clear_round_marker(cfg: &Config) {
    let _ = fs::remove_file(round_marker_path(cfg));
}

/// The verdict of a round the run was killed in (found at the next start, `recover_killed_round`). Starts with
/// `interrupted (during`: it does not count toward `--cycles` (`interrupted_by_user`).
pub const KILLED_VERDICT: &str = "interrupted (during the round: the run ended before its verdict; the crate went back to the checkpoint, never judged)";

/// At the start of a run: a round the last run was killed in left the crate with files no verdict was given on.
/// They go back to the checkpoint (`revert`, which verifies it), a copy of them to
/// `.djinnscratch/optimize/unjudged/<cycle>-<time>/` for a person to look at; the round goes into the history as
/// interrupted (`KILLED_VERDICT`) unless the history already has it. Without a checkpoint there is nothing to go
/// back to: the record goes and the run starts from the crate as before. `Ok(true)`: the crate was reverted.
pub(crate) fn recover_killed_round(cfg: &Config, log: Option<&mut OptimizeLog>) -> Result<bool, String> {
    recover_killed_round_with(cfg, log, &|cfg, why| revert(cfg, why))
}

/// `recover_killed_round` with the revert given (the tests' does not run the verifier).
fn recover_killed_round_with(cfg: &Config, log: Option<&mut OptimizeLog>, revert: &dyn Fn(&Config, &str) -> Result<(), String>) -> Result<bool, String> {
    let Some(m) = load_round_marker(cfg) else { return Ok(false) };
    if !checkpoint_dir(cfg).join("solution").exists() {
        eprintln!("note: round {} did not finish, and there is no checkpoint to go back to: continuing from the crate as it is", m.cycle);
        clear_round_marker(cfg);
        return Ok(false);
    }
    if let Some(l) = log {
        if !l.attempts.iter().any(|a| a.cycle == m.cycle) {
            l.attempts.push(Attempt { cycle: m.cycle, job: String::new(), verdict: KILLED_VERDICT.into(), ns: None, points: Vec::new(), summary: String::new(), cost_usd: None, cost_is_estimate: false, tokens_in: 0, tokens_out: 0, elapsed_secs: now().saturating_sub(m.started), agent: String::new(), postmortem: None, analysis: None, idea_id: None });
            l.save(cfg);
        }
    }
    if crate::held::crate_fingerprint(cfg) == crate::held::checkpoint_fingerprint(cfg) {
        clear_round_marker(cfg);
        return Ok(false);
    }
    let keep = cfg.state_dir().join("optimize").join("unjudged").join(format!("{:04}-{}", m.cycle, now()));
    let kept = (|| -> Result<(), String> {
        copy_tree(&cfg.solution_dir(), &keep.join("solution"))?;
        copy_tree(&cfg.proof_main(), &keep.join("Proofs.main"))?;
        if cfg.proof_helpers().is_dir() {
            copy_tree(&cfg.proof_helpers(), &keep.join("Proofs"))?;
        }
        Ok(())
    })();
    eprintln!(
        "== optimize: round {} did not finish (the run ended during the agent, its verify or the verdict's measurement): the crate holds files no verdict was given on; going back to the checkpoint ({})",
        m.cycle,
        match &kept {
            Ok(()) => format!("a copy of them is in {}", cfg.rel(&keep)),
            Err(e) => format!("no copy kept: {e}"),
        }
    );
    revert(cfg, "a round the last run was killed in")?;
    clear_round_marker(cfg);
    Ok(true)
}

/// The round's jail holds the checkpoint's solution and proofs: the agent changed nothing (or put everything back).
pub fn changed_nothing(cfg: &Config, jail: &Path) -> bool {
    crate::held::jail_fingerprint(cfg, jail) == crate::held::checkpoint_fingerprint(cfg)
}

// ------------------------------------------- a jail's last verified state

/// `.djinnscratch/optimize/last-pass/`: the solution and proofs of the last full verify PASS of a jail (the crate's
/// files as that verify read them, synced from the jail), with `stamp.json` (`LastPass`). Written by `verify` with a
/// jail; at the round's time limit the round is judged on these files (`restore_last_pass`) instead of being thrown
/// away.
pub fn last_pass_dir(cfg: &Config) -> PathBuf {
    cfg.state_dir().join("optimize").join("last-pass")
}

#[derive(Serialize, Deserialize, Clone, Debug, Default, PartialEq)]
pub struct LastPass {
    /// the jail the files came from (canonical)
    pub jail: PathBuf,
    /// `held::files_fingerprint` of the files
    pub fingerprint: String,
    /// the verify report's time
    pub report_time: u64,
}

fn canonical(p: &Path) -> PathBuf {
    p.canonicalize().unwrap_or_else(|_| p.to_path_buf())
}

/// After a full verify PASS with a jail (every `fn` implemented): keep the crate's solution and proofs as the jail's
/// last verified state. Written beside and swapped in, so a reader never sees half of one; a failure only warns.
pub(crate) fn note_jail_pass(cfg: &Config, jail: &Path, report_time: u64) {
    let d = last_pass_dir(cfg);
    let new = d.with_extension("new");
    let _ = fs::remove_dir_all(&new);
    let written = (|| -> Result<(), String> {
        copy_tree(&cfg.solution_dir(), &new.join("solution"))?;
        copy_tree(&cfg.proof_main(), &new.join("Proofs.main"))?;
        if cfg.proof_helpers().is_dir() {
            copy_tree(&cfg.proof_helpers(), &new.join("Proofs"))?;
        }
        let fp = crate::held::files_fingerprint(&new.join("solution"), &new.join("Proofs.main"), &new.join("Proofs"));
        let stamp = LastPass { jail: canonical(jail), fingerprint: fp, report_time };
        fs::write(new.join("stamp.json"), serde_json::to_string_pretty(&stamp).unwrap_or_default()).map_err(|e| e.to_string())?;
        let _ = fs::remove_dir_all(&d);
        fs::rename(&new, &d).map_err(|e| e.to_string())
    })();
    if let Err(e) = written {
        let _ = fs::remove_dir_all(&new);
        eprintln!("warning: could not keep the jail's verified state in {}: {e}", d.display());
    }
}

/// The jail's last verified state, when there is one and it is not the checkpoint's files (a state equal to the
/// checkpoint is no change to judge).
pub fn last_pass_of(cfg: &Config, jail: &Path) -> Option<LastPass> {
    let d = last_pass_dir(cfg);
    let s: LastPass = serde_json::from_str(&fs::read_to_string(d.join("stamp.json")).ok()?).ok()?;
    if s.jail != canonical(jail) {
        return None;
    }
    // the files must still be the ones stamped
    if crate::held::files_fingerprint(&d.join("solution"), &d.join("Proofs.main"), &d.join("Proofs")) != s.fingerprint {
        return None;
    }
    (s.fingerprint != crate::held::checkpoint_fingerprint(cfg)).then_some(s)
}

/// The round's time limit cut the agent: put the jail's last verified state (`last_pass_of`) into the jail, the
/// agent's own last files kept in `.djinnscratch/optimize/time-limit/<jail>/`, so that the round is judged on what last
/// verified rather than discarded. `Ok(None)`: no verified state differs from the checkpoint (the round stays
/// resumable, as before).
pub(crate) fn restore_last_pass(cfg: &Config, jail: &Path) -> Result<Option<LastPass>, String> {
    let Some(s) = last_pass_of(cfg, jail) else { return Ok(None) };
    let d = last_pass_dir(cfg);
    let (jsol, jmain, jhelpers) = (crate::jail::sol_in(cfg, jail), jail.join(cfg.proof_main_rel()), jail.join(cfg.proof_helpers_rel()));
    if crate::held::jail_fingerprint(cfg, jail) != s.fingerprint {
        let name = jail.file_name().map(|n| n.to_string_lossy().into_owned()).unwrap_or_else(|| "jail".into());
        let keep = cfg.state_dir().join("optimize").join("time-limit").join(name);
        let _ = fs::remove_dir_all(&keep);
        copy_tree(&jsol, &keep.join("solution"))?;
        if jmain.exists() {
            copy_tree(&jmain, &keep.join("Proofs.main"))?;
        }
        if jhelpers.is_dir() {
            copy_tree(&jhelpers, &keep.join("Proofs"))?;
        }
        let _ = fs::remove_dir_all(&jsol);
        copy_tree(&d.join("solution"), &jsol)?;
        copy_tree(&d.join("Proofs.main"), &jmain)?;
        let _ = fs::remove_dir_all(&jhelpers);
        if d.join("Proofs").is_dir() {
            copy_tree(&d.join("Proofs"), &jhelpers)?;
        }
        eprintln!("== the agent's own last files (not verified since) are kept in {}", cfg.rel(&keep));
    }
    if crate::held::jail_fingerprint(cfg, jail) != s.fingerprint {
        return Err(format!("restoring the jail's verified state into {} did not reproduce it", jail.display()));
    }
    Ok(Some(s))
}

/// Restore the last known-good state and re-run the verifier so the report
/// and the generated code match it again.
/// The idea a round was given goes back to the bank: the round never reached a verdict.
fn rebank(log: &mut OptimizeLog, idea_id: Option<usize>) {
    if let Some(i) = idea_id.and_then(|id| log.ideas.iter_mut().find(|i| i.id == id)) {
        if i.status == "suggested" {
            i.status = "banked".into();
        }
    }
}

pub(crate) fn revert(cfg: &Config, why: &str) -> Result<(), String> {
    eprintln!("== reverting to the last known-good checkpoint ({why})");
    let d = checkpoint_dir(cfg);
    if !d.join("solution").exists() {
        return Err("no checkpoint to revert to".into());
    }
    let _ = fs::remove_dir_all(cfg.solution_dir());
    copy_tree(&d.join("solution"), &cfg.solution_dir())?;
    copy_tree(&d.join("Proofs.main"), &cfg.proof_main())?;
    let _ = fs::remove_dir_all(cfg.proof_helpers());
    if d.join("Proofs").is_dir() {
        copy_tree(&d.join("Proofs"), &cfg.proof_helpers())?;
    }
    let r = verify::verify(cfg, None, &mut Log::new(false));
    if !r.pass {
        forget_verified(cfg);
        return Err(format!("the restored checkpoint no longer verifies (stage {}) — this should not happen", r.stage));
    }
    record_verified(cfg);
    clear_round_marker(cfg);
    Ok(())
}

// ------------------------------------------------------------------ prompt

/// What a round's prompt adds beyond the measurement and the history.
struct RoundCtx<'a> {
    /// `toolbox::table` of the persistent toolbox
    tools_table: &'a str,
    /// the ideator's idea the round gets
    idea: Option<&'a Idea>,
    /// the jail holds `PREVIOUS_ANALYSIS.md`
    has_previous_analysis: bool,
    /// the round's number
    cycle: usize,
}

fn clip_chars(s: &str, n: usize) -> String {
    if s.chars().count() <= n {
        s.to_string()
    } else {
        format!("{}…", s.chars().take(n).collect::<String>())
    }
}

/// The prompt's "Earlier attempts" section (with the baseline line).
fn attempts_section(log: &OptimizeLog) -> String {
    let mut p = String::new();
    p.push_str("\n## Earlier attempts (do not repeat what failed)\n\n");
    for a in log.attempts.iter().filter(|a| a.verdict != API_ERROR_VERDICT) {
        let t = a.ns.map(|n| format!(" — measured {}", fmt_ns(n))).unwrap_or_default();
        match &a.postmortem {
            Some(_) => p.push_str(&format!("- attempt {}: {}{} — post-mortem below\n", a.cycle, clip_chars(&a.verdict, 100), t)),
            None => p.push_str(&format!("- attempt {}: {}{}\n  tried: {}\n", a.cycle, a.verdict, t, a.summary.replace('\n', " "))),
        }
    }
    p.push_str(&format!("\nBaseline before any attempt: {}.\n", fmt_ns(log.baseline_ns)));
    p
}

/// The prompt's "Post-mortems" section (empty without post-mortems).
fn postmortems_section(log: &OptimizeLog) -> String {
    let mut p = String::new();
    let with_pm: Vec<&Attempt> = log.attempts.iter().rev().filter(|a| a.postmortem.is_some()).collect();
    let (full, older) = with_pm.split_at(with_pm.len().min(FULL_POSTMORTEMS));
    if !with_pm.is_empty() {
        p.push_str("\n## Post-mortems (newest first)\n\nWritten from each round's transcript and measurement. Treat these as measurements, not opinions.\n\n");
        for a in full {
            let pm = a.postmortem.as_ref().unwrap();
            let who = if a.agent.is_empty() { String::new() } else { format!("{}; ", a.agent) };
            p.push_str(&format!(
                "### Attempt {} ({who}harness: {}) — [{}] {}\n- what: {}\n- attempted: {}\n- worked: {}\n- failed: {}\n- learned: {}\n\n",
                a.cycle, a.verdict, pm.verdict, pm.title, pm.one_liner, pm.attempted, pm.worked, pm.failed, pm.learned
            ));
        }
        if !older.is_empty() {
            p.push_str("### Older post-mortems (one line each, newest first)\n\n");
            for a in older {
                let pm = a.postmortem.as_ref().unwrap();
                let hv = a.verdict.split(|c| c == '(' || c == ':').next().unwrap_or("").trim();
                p.push_str(&format!("- attempt {} ({}) — [{}] {}\n", a.cycle, clip_chars(hv, 40), pm.verdict, clip_chars(&pm.one_liner, 160)));
            }
            p.push('\n');
        }
    }
    p
}

/// The prompt's "Earlier attempts" and "Post-mortems" sections.
#[cfg(test)]
fn history_sections(log: &OptimizeLog) -> String {
    format!("{}{}", attempts_section(log), postmortems_section(log))
}

/// The placeholders of `--prompt-template` (`{{name}}`), each with what it holds.
pub const PROMPT_PLACEHOLDERS: &[(&str, &str)] = &[
    ("default", "the built-in round prompt in full (everything below, assembled)"),
    ("head", "the built-in prompt's main part: the role, the workload, the timing, the acceptance rule, the toolbox, the hand-over rules"),
    ("backend", "Aeneas or Verus"),
    ("crate", "the crate's name"),
    ("solution_dir", "the solution directory, relative to the jail"),
    ("proof_main", "the main proof file, relative to the jail"),
    ("proof_helpers", "the proof helper directory, relative to the jail"),
    ("spec", "the specification file(s)"),
    ("workload_path", "the workload function's path, e.g. bench::workload"),
    ("workload_source", "the source of the workload's module"),
    ("goal", "what better means for this workload (FASTER, BETTER — ...)"),
    ("timing", "the current timing: the bench summary line (and the per-point table for several points)"),
    ("bench_summary", "the bench summary line alone"),
    ("bench_table", "the per-point table (empty for a single workload)"),
    ("acceptance", "the acceptance rule in words"),
    ("threshold", "the bar in percent, e.g. 3.0"),
    ("min_time", "seconds per point of a measurement"),
    ("toolbox", "the toolbox table"),
    ("idea", "the ideator's suggested direction, as a section (empty without one)"),
    ("history", "the earlier attempts and the post-mortems (empty with --no-history or before any attempt)"),
    ("attempts", "the earlier attempts section alone"),
    ("postmortems", "the post-mortems section alone"),
    ("baseline", "the timing before any attempt"),
    ("previous_analysis", "the note that PREVIOUS_ANALYSIS.md holds the previous round's hand-over (empty without one)"),
    ("extra", "--prompt / --prompt-file text (empty without)"),
    ("notes", "--prompt-extra text (empty without)"),
    ("cycle", "the round's number"),
];

/// `{{name}}` occurrences in `t`, in order.
fn placeholders_in(t: &str) -> Vec<String> {
    let mut v = Vec::new();
    let mut rest = t;
    while let Some(i) = rest.find("{{") {
        let after = &rest[i + 2..];
        match after.find("}}") {
            Some(j) => {
                v.push(after[..j].trim().to_string());
                rest = &after[j + 2..];
            }
            None => break,
        }
    }
    v
}

/// A template's unknown placeholders, as an error.
pub fn check_template(t: &str) -> Result<(), String> {
    let bad: Vec<String> = placeholders_in(t).into_iter().filter(|n| !PROMPT_PLACEHOLDERS.iter().any(|(k, _)| k == n)).collect();
    if bad.is_empty() {
        Ok(())
    } else {
        Err(format!("unknown placeholder(s) {}; known: {}", bad.iter().map(|b| format!("{{{{{b}}}}}")).collect::<Vec<_>>().join(", "), PROMPT_PLACEHOLDERS.iter().map(|(k, _)| *k).collect::<Vec<_>>().join(", ")))
    }
}

/// `t` with every `{{name}}` replaced by `vals[name]`.
pub fn render_template(t: &str, vals: &std::collections::BTreeMap<&str, String>) -> Result<String, String> {
    check_template(t)?;
    let mut out = String::new();
    let mut rest = t;
    while let Some(i) = rest.find("{{") {
        out.push_str(&rest[..i]);
        let after = &rest[i + 2..];
        let Some(j) = after.find("}}") else {
            out.push_str(&rest[i..]);
            rest = "";
            break;
        };
        out.push_str(vals.get(after[..j].trim()).map(|s| s.as_str()).unwrap_or(""));
        rest = &after[j + 2..];
    }
    out.push_str(rest);
    Ok(out)
}

/// The round's prompt: the built-in one, or `--prompt-template` rendered with the same parts.
fn prompt(cfg: &Config, opts: &OptOpts, current: &Measurement, log: &OptimizeLog, ctx: &RoundCtx, extra: Option<&str>, notes: Option<&str>) -> Result<String, String> {
    let vals = prompt_parts(cfg, opts, current, log, ctx, extra, notes);
    match &opts.prompt_template {
        None => Ok(vals["default"].clone()),
        Some(f) => {
            let t = fs::read_to_string(f).map_err(|e| format!("--prompt-template {}: {e}", f.display()))?;
            render_template(&t, &vals).map_err(|e| format!("--prompt-template {}: {e}", f.display()))
        }
    }
}

/// Every placeholder's value (`PROMPT_PLACEHOLDERS`).
fn prompt_parts(cfg: &Config, opts: &OptOpts, current: &Measurement, log: &OptimizeLog, ctx: &RoundCtx, extra: Option<&str>, notes: Option<&str>) -> std::collections::BTreeMap<&'static str, String> {
    let (_, w) = bench::workload_path(cfg).unwrap_or_default();
    let source = bench::workload_source(cfg).unwrap_or_else(|| "(source not found)".into());
    let required = opts.threshold.max(current.noise());
    let size_required = size_threshold(opts);
    let goal = if current.independent_points() { "FASTER — in the summed time of the workload's points" } else if current.is_multi() { "BETTER — faster at every compression ratio, or denser at every speed" } else { "FASTER" };
    let timing = if current.is_multi() { format!("{}\n\n```\n{}```", current.line(), current.table()) } else { current.line() };
    let rule = if current.independent_points() {
        format!(
            "the summed time of the points (the sizes do not trade off against time) must run at least \
{pct:.1}% faster (or the points' measured noise, if larger) on a re-measurement by the harness, and no \
single point may run more than {loss:.0}% slower.",
            pct = opts.threshold * 100.0,
            loss = POINT_LOSS * 100.0
        )
    } else if current.is_multi() {
        format!(
            "the trade-off curve improves, judged as lean-zip judges codecs: every point is (size, time); \
the achievable frontier is the lower convex hull of the points (mixing two adjacent points reaches the \
segment between them); your frontier must be nowhere above the current one — at every current size, your \
time at that size (interpolated) is not more than {pct:.1}% worse, the smallest size is still reached, the \
fastest point is not slower — and better somewhere: at least {pct:.1}% faster at some current size, or at \
least {spct:.1}% smaller at some current time. Sizes are exact; times carry noise ({thr:.0}% threshold, or \
the measured noise if larger). The point labels mean nothing to the rule: a level may change what it does, \
as long as the curve improves. Making a level faster by compressing less is accepted only if the curve as \
a whole does not suffer.",
            pct = required * 100.0,
            spct = size_required * 100.0,
            thr = opts.threshold * 100.0
        )
    } else {
        format!(
            "the workload runs at least {pct:.1}% faster than the current timing on a re-measurement by the \
harness ({thr:.0}% threshold, or the measured noise if larger).",
            pct = required * 100.0,
            thr = opts.threshold * 100.0
        )
    };
    let head = format!(
        "You are the OPTIMIZER in a Djinn-on-{backend} project. The implementation in `{sol}/` is \
already verified against the specification in `{spec}` (read-only). Your job is to make it {goal} on \
the performance workload below while keeping it verified. Nothing else counts.\n\n\
Read `GUIDE.md` (in this directory) first; the editing rules are the same as for implementing: edit only \
`{sol}/` and `{pmain}` (helpers under `{phelpers}/`). The specification, \
`Cargo.toml`, and the workload are read-only; edits to them are discarded.\n\n\
## The workload (`{w}`)\n\n```rust\n{source}\n```\n\n\
## Current timing\n\n{timing}\n\n\
## Acceptance\n\n\
Your version is kept only if (1) the `verify` tool prints PASS — so when you change the Rust, re-prove \
`impl_correct` for whatever changed{model} — and (2) {rule} Otherwise your \
changes are reverted. Measure your jail copy with `./bench` (same method: release build, at least \
{min:.0} s of iterations per point){tableinfo}.\n\n\
## Your toolbox\n\n\
{tools}\n\
Run them with `--help`. If you write a script that would be worth having next time, leave it in `newtools/` \
with a module docstring; useful ones are adopted into the shared toolbox that every future round receives.\n\n\
Approach: profile mentally first — what dominates the workload? Prefer algorithmic improvements \
(better complexity, fewer passes, no redundant work) over micro-tuning; keep to safe Rust that {verifier} \
can model (index loops, scalars; see the guide's Rust section). A faster algorithm usually needs a new \
loop invariant: budget for the proof.\n\n\
Before your final message write `ANALYSIS.md` in this directory: what you measured (with numbers), what the \
round set out to do, and what the next round should try (and what not to). It is handed to the next round.\n\n\
When `verify` prints PASS and `./bench` shows a gain, stop. Your FINAL message must summarize exactly what \
you changed and why, the timing you observed, and the variants you measured and dropped: {history}\n",
        tools = ctx.tools_table,
        history = if opts.side.postmortem_off { "it becomes the history shown to later attempts." } else { "a post-mortem is written from it and from your transcript, and it becomes the history shown to later attempts." },
        spec = cfg.specs_display(),
        sol = cfg.sol_rel(),
        pmain = cfg.proof_main_rel(),
        phelpers = cfg.proof_helpers_rel(),
        backend = cfg.backend_title(),
        verifier = cfg.backend_title(),
        model = if cfg.is_verus() { String::new() } else if cfg.is_anneal() { format!(" (the MIR of your new code appears in `{}/{}/Captured.lean` after a `verify`)", cfg.proofs_rel(), cfg.ns) } else { format!(" (the Aeneas model of your new code appears in `{}/{}/Code/` after a `verify`)", cfg.proofs_rel(), cfg.ns) },
        goal = goal,
        timing = timing,
        rule = rule,
        tableinfo = if current.is_multi() { "; it prints the per-point table (size and time per point)" } else { "; it prints nanoseconds per workload iteration" },
        min = opts.min_time,
    );

    let idea = ctx.idea.map(|idea| {
        format!(
            "\n## Suggested direction\n\nThe ideator proposes this for the round. Take it if the evidence holds up; you may decline it, \
saying why in your final message.\n\n{}\n",
            idea.text_for_prompt()
        )
    });
    let with_history = !opts.no_history && log.cycles_done() > 0;
    let attempts = if with_history { attempts_section(log) } else { String::new() };
    let postmortems = if with_history { postmortems_section(log) } else { String::new() };
    let prev = if ctx.has_previous_analysis && !opts.no_history { "\n`PREVIOUS_ANALYSIS.md` (this directory) is the previous round's hand-over: its findings with numbers and what it meant to try next.\n".to_string() } else { String::new() };
    let extra_s = extra.map(|e| format!("\nAdditional instructions from the human:\n{e}\n")).unwrap_or_default();
    let notes_s = notes.filter(|n| !n.trim().is_empty()).map(|n| format!("\n## Notes for this round\n\n{}\n", n.trim_end())).unwrap_or_default();
    let default = format!("{head}{}{attempts}{postmortems}{prev}{extra_s}{notes_s}", idea.clone().unwrap_or_default());
    let mut m = std::collections::BTreeMap::new();
    m.insert("default", default);
    m.insert("head", head);
    m.insert("backend", cfg.backend_title().to_string());
    m.insert("crate", cfg.crate_name.clone());
    m.insert("solution_dir", cfg.sol_rel());
    m.insert("proof_main", cfg.proof_main_rel());
    m.insert("proof_helpers", cfg.proof_helpers_rel());
    m.insert("spec", cfg.specs_display());
    m.insert("workload_path", w);
    m.insert("workload_source", source);
    m.insert("goal", goal.to_string());
    m.insert("timing", timing);
    m.insert("bench_summary", current.line());
    m.insert("bench_table", if current.is_multi() { current.table() } else { String::new() });
    m.insert("acceptance", rule);
    m.insert("threshold", format!("{:.1}", opts.threshold * 100.0));
    m.insert("min_time", format!("{}", opts.min_time));
    m.insert("toolbox", ctx.tools_table.to_string());
    m.insert("idea", idea.unwrap_or_default());
    m.insert("history", format!("{attempts}{postmortems}"));
    m.insert("attempts", attempts);
    m.insert("postmortems", postmortems);
    m.insert("baseline", fmt_ns(log.baseline_ns));
    m.insert("previous_analysis", prev);
    m.insert("extra", extra.unwrap_or("").to_string());
    m.insert("notes", notes.unwrap_or("").to_string());
    m.insert("cycle", ctx.cycle.to_string());
    m
}

/// The relative size gain that counts as an improvement on its own: sizes are
/// exact, so a sixth of the time threshold (0.5% at the default 3%).
fn size_threshold(opts: &OptOpts) -> f64 {
    (opts.threshold / 6.0).max(0.001)
}

/// Remove the build output of finished jails (`jail::prune_build_outputs`): every jail but the
/// `DJINN_KEEP_JAIL_BUILDS` newest (default 2) and a running job's. Sources, proofs, logs and
/// analyses stay.
fn prune_jail_builds(cfg: &Config) {
    let mut protected: std::collections::HashSet<String> = status::load_jobs(cfg)
        .iter()
        .filter(|j| matches!(status::job_state(j), status::JobState::Running))
        .filter_map(|j| j.jail.file_name().map(|n| n.to_string_lossy().into_owned()))
        .collect();
    // a held round's jail: `optimize accept` takes its files; a resumable round's: `--resume` continues in it
    protected.extend(crate::held::pending_jail_name(cfg));
    protected.extend(crate::held::load_resumable(cfg).and_then(|r| r.jail.file_name().map(|n| n.to_string_lossy().into_owned())));
    let (k, bytes) = crate::jail::prune_build_outputs(cfg, &protected, crate::jail::keep_jail_builds());
    if k > 0 {
        eprintln!("== pruned the build output of {k} finished jail(s): {:.1} GB freed", bytes as f64 / 1e9);
    }
}

/// The ideator, on a copy of the solution and proofs: the banked ideas and what the call cost.
fn run_ideator(cfg: &Config, opts: &OptOpts, ia: Agent, log: &OptimizeLog, digest: &str, cycle: usize) -> Result<(Vec<Idea>, f64), String> {
    let dir = cfg.state_dir().join("optimize").join("ideator").join(format!("{cycle:04}"));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    copy_tree(&cfg.solution_dir(), &dir.join("solution"))?;
    copy_tree(&cfg.proof_main(), &dir.join("proofs").join(cfg.proof_main().file_name().unwrap_or_default()))?;
    if cfg.proof_helpers().is_dir() {
        copy_tree(&cfg.proof_helpers(), &dir.join("proofs").join("helpers"))?;
    }
    let mut solution = String::new();
    let mut files: Vec<PathBuf> = fs::read_dir(cfg.solution_dir()).into_iter().flatten().flatten().map(|e| e.path()).filter(|p| p.extension().map(|e| e == "rs").unwrap_or(false)).collect();
    files.sort();
    for f in files {
        if let Ok(t) = fs::read_to_string(&f) {
            solution.push_str(&format!("// ---- {}\n{t}\n", f.file_name().unwrap().to_string_lossy()));
        }
    }
    let goal = format!(
        "Make `{}` faster on the crate's workload `{}` by at least {:.1}% (the harness's acceptance rule), keeping the proofs verifying.",
        cfg.sol_rel(),
        cfg.bench.clone().unwrap_or_default(),
        opts.threshold * 100.0
    );
    let pms: Vec<(usize, PostMortem)> = log.attempts.iter().filter_map(|a| a.postmortem.clone().map(|p| (a.cycle, p))).collect();
    let summary = ideator::proofs_summary(&cfg.proof_main());
    let input = ideator::Input { backend: cfg.backend_title(), goal: &goal, solution: &solution, proofs_summary: &summary, report: Some(digest), postmortems: &pms, banked: &log.ideas, n_ideas: 4, max_turns: opts.side.ideator_max_turns };
    let next_id = log.ideas.iter().map(|i| i.id + 1).max().unwrap_or(1);
    let effort = opts.side.ideator_effort.clone().or(Some("xhigh".into()));
    let log_path = dir.join("ideator.log");
    let mut cost = 0.0;
    let ideas = ideator::run_with(&input, next_id, cycle, &mut |p| {
        agent::one_shot(ia, opts.side.ideator_model.as_deref(), effort.as_deref(), p, &dir, 3600, Some(&log_path), opts.side.ideator_max_turns, &opts.agent.agent_env).map(|(t, c)| {
            cost += c;
            t
        })
    })?;
    Ok((ideas, cost))
}

// -------------------------------------------------------------------- loop

/// The points' classes and weights for the statistics: `--weights FILE`, else `<crate>/bench-weights.tsv` if it
/// exists, else none (the summed gain).
fn load_weights(cfg: &Config, opts: &OptOpts) -> Result<Option<std::collections::BTreeMap<u64, crate::stats::Row>>, String> {
    load_weights_from(cfg, opts.weights.as_deref())
}

/// The weights file `given`, else `<crate>/bench-weights.tsv` if it exists, else none.
pub fn load_weights_from(cfg: &Config, given: Option<&Path>) -> Result<Option<std::collections::BTreeMap<u64, crate::stats::Row>>, String> {
    let path = match given {
        Some(p) => p.to_path_buf(),
        None => {
            let p = cfg.crate_dir.join(crate::stats::WEIGHTS_FILE);
            if !p.is_file() {
                return Ok(None);
            }
            p
        }
    };
    let text = fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
    let rows = crate::stats::parse_weights(&text).map_err(|e| format!("{}: {e}", path.display()))?;
    for w in crate::stats::weight_warnings(&rows) {
        eprintln!("warning: {}: {w}", path.display());
    }
    Ok(Some(rows))
}

/// `--prompt-extra FILE`, read now (a scheduler may rewrite it between rounds); missing or empty: nothing.
fn read_prompt_extra(opts: &OptOpts) -> Option<String> {
    opts.prompt_extra.as_ref().and_then(|p| fs::read_to_string(p).ok()).filter(|t| !t.trim().is_empty())
}

/// A refusal before any round ran, as the exit status (and the JSON report with `--json`).
fn refuse(opts: &OptOpts, code: u8, msg: String) -> Result<u8, String> {
    Ok(crate::held::finish(crate::held::Report::new("round", code, msg, None), opts.json))
}

/// Exit status without `--round`: 0 some attempt (in this run or an earlier one of the same history) was accepted,
/// 1 none was, `EXIT_API_ERROR` the agent stopped on an API error (a usage limit, say), `held::EXIT_HELD` the run
/// ended on a held round (`--defer`), `held::EXIT_PENDING` a held round refused the start.
/// With `--round`: the round's outcome, `held::EXIT_*` (accepted 0, rejected 10, held 11, interrupted 14, API
/// error 5, refused 12).
pub fn optimize(cfg: &Config, opts: OptOpts, bin: &Path) -> Result<u8, String> {
    use crate::held::{self, RoundRecord};
    if let Some(msg) = held::pending_refusal(cfg, "optimize") {
        return refuse(&opts, held::EXIT_PENDING, msg);
    }
    let mut opts = opts;
    if opts.resume {
        opts.round = true;
    }
    let mut resuming: Option<held::Resumable> = None;
    if opts.resume {
        match held::load_resumable(cfg) {
            None => return refuse(&opts, held::EXIT_NOTHING_HELD, "nothing to resume: no round was cut short by an API error or its time limit".into()),
            Some(mut r) => {
                if !r.jail.is_dir() {
                    return Err(format!("the round to resume lost its jail {}", r.jail.display()));
                }
                let (session, why) = resume_session(&r, opts.agent.agent);
                if let Some(why) = why {
                    eprintln!("== resume: {why}; continuing in a fresh session in the same jail");
                }
                r.session_id = session;
                // `--max-minutes` caps the round's agent time over every run
                match resume_minutes(opts.max_minutes, r.elapsed_secs) {
                    Ok(m) => opts.max_minutes = m,
                    Err(e) => return refuse(&opts, held::EXIT_ERROR, format!("round {}: {e}", r.cycle)),
                }
                resuming = Some(r);
            }
        }
    }
    crate::agent::ensure_no_running_job(cfg)?;
    bench::workload_path(cfg)?;
    if !opts.round && opts.cycles.is_none() && opts.agent.limit_usd.is_none() {
        return Err("give --round, --cycles N and/or --limit USD".into());
    }
    if opts.agent.agent == Agent::Custom && opts.agent.agent_cmd.is_empty() {
        return Err("--agent custom needs --agent-cmd \"CMD ARGS\"".into());
    }
    if let Some(p) = &opts.prompt_extra {
        if !p.is_file() {
            return Err(format!("--prompt-extra: {} does not exist", p.display()));
        }
    }
    if let Some(f) = &opts.prompt_template {
        let t = fs::read_to_string(f).map_err(|e| format!("--prompt-template {}: {e}", f.display()))?;
        check_template(&t).map_err(|e| format!("--prompt-template {}: {e}", f.display()))?;
    }
    let weights = load_weights(cfg, &opts)?;
    if opts.judge == Judge::Weighted && !opts.paired {
        eprintln!("warning: --judge weighted without --paired: {WEIGHTED_UNPAIRED_NOTE}");
    }
    let mut prev = OptimizeLog::load(cfg).map(OptimizeLog::resumed);
    // no round is held (refused above otherwise): a round the history still calls held lost its record (a run
    // that ended between the two writes); it can never be accepted
    if let Some(p) = prev.as_mut() {
        for a in p.attempts.iter_mut().filter(|a| a.verdict.starts_with("held (")) {
            a.verdict = format!("held round lost (no pending record): {}", a.verdict);
        }
    }
    if let Some(p) = &prev {
        eprintln!(
            "== optimize: resuming the history in {} — {} cycle(s) so far, {} accepted, {} → {}, spent ~${:.2}",
            cfg.rel(&OptimizeLog::path(cfg)),
            p.cycles_done(),
            p.accepted,
            fmt_ns(p.baseline_ns),
            fmt_ns(p.current_ns),
            p.spent_usd
        );
        if let Some(n) = opts.cycles.filter(|_| !opts.round) {
            if p.cycles_done() >= n {
                eprintln!("== all {n} cycle(s) already ran (`--cycles` counts every run of this history): give a larger --cycles to continue");
                return Ok(if p.accepted > 0 { 0 } else { 1 });
            }
        }
        if let Some(limit) = opts.agent.limit_usd {
            if p.spent_usd >= limit {
                let msg = format!("== spending limit already reached (${:.2} of ${limit:.2}, over every run of this history)", p.spent_usd);
                if opts.round {
                    return Err(msg);
                }
                eprintln!("{msg}");
                return Ok(if p.accepted > 0 { 0 } else { 1 });
            }
        }
    }
    // Ctrl-C: stop the agent, restore the checkpoint
    let stop = Arc::new(AtomicBool::new(false));
    {
        let stop = stop.clone();
        ctrlc::set_handler(move || {
            eprintln!("\n^C — finishing the current step, then reverting to the last known-good checkpoint");
            stop.store(true, Ordering::SeqCst);
        })
        .map_err(|e| format!("cannot install the Ctrl-C handler: {e}"))?;
    }
    let mut say = |s: &str| eprintln!("{s}");

    // 0. a round the last run was killed in (during the agent, its verify or the verdict's measurement): the crate
    // goes back to the checkpoint; it is never adopted without a verdict
    recover_killed_round(cfg, prev.as_mut()).map_err(|e| format!("going back to the checkpoint after a round that did not finish: {e}"))?;
    // 1. the gate: a crate that is the checkpoint a verify already PASSed (same files, specification, toolchain and
    // cargo-djinn) is not verified again
    let confirmed = if prev.is_some() { verified_unchanged(cfg) } else { Err("a new history".to_string()) };
    match &confirmed {
        Ok(_) => eprintln!("== optimize: the crate is the checkpoint a verify PASSed (same solution, proofs, specification and toolchain): not verifying again"),
        Err(why) => eprintln!("== optimize: confirming the implementation and proofs ({why})"),
    }
    // Ctrl-C before the agent ran (it reaches the verifier and the bench runner too): interrupted, nothing to revert
    let cut_short = |stop: &AtomicBool| -> Option<u8> {
        stop.load(Ordering::SeqCst).then(|| held::finish(held::Report::new("round", held::EXIT_INTERRUPTED, "interrupted before the agent ran", None), opts.json))
    };
    if confirmed.is_err() {
        forget_verified(cfg);
        let r = verify::verify(cfg, None, &mut Log::new(false));
        if !r.pass {
            if let Some(code) = cut_short(&stop) {
                return Ok(code);
            }
            return Err(format!("nothing to optimize: verify FAILs at {} — run `cargo djinn implement` first", r.stage));
        }
        if prev.is_some() && checkpoint_dir(cfg).join("solution").exists() && !same_as_checkpoint(cfg) {
            eprintln!("note: the solution or proofs differ from the last checkpoint (a manual edit: no round was under way); continuing from the crate as it is — it verifies");
        }
        checkpoint(cfg)?;
        record_verified(cfg);
    }
    if let Some(r) = &resuming {
        if held::checkpoint_fingerprint(cfg) != r.checkpoint {
            let mut rep = held::Report::new("round", held::EXIT_STALE, format!("refused: round {} was cut short on another checkpoint; its jail no longer builds on this one. Run a new round instead", r.cycle), None);
            rep.stale = vec![held::StaleItem { what: "checkpoint".into(), detail: "the checkpoint changed since the round was cut short".into() }];
            return Ok(held::finish(rep, opts.json));
        }
    } else if let Some(r) = held::load_resumable(cfg) {
        eprintln!("note: round {} was cut short and could be resumed (`optimize --round --resume`); a new round discards that", r.cycle);
    }
    // 2. baseline (resuming: the current state, re-measured; the history
    // keeps the original baseline)
    // (`--paired` on a verified checkpoint: its latest measurement; the verdict compares the paired sides)
    let reused = confirmed.ok().filter(|_| opts.paired).and_then(|s| s.measurement);
    let measured = match reused {
        Some(m) => {
            eprintln!("== optimize: the checkpoint's latest measurement stands in for the baseline (--paired measures both sides)");
            m
        }
        // `--paired`: the checkpoint against itself, through the same backend as the rounds (a paired-only bench
        // wrapper serves no unpaired run), and its yardstick side kept
        None => match if opts.paired {
            let paired = bench::PairedOpts { min_time: opts.min_time, batches: opts.batches, rounds: opts.rounds, jobs: opts.jobs, unpinned: None, points: None };
            bench::measure_paired(cfg, &checkpoint_dir(cfg).join("solution"), &paired, &mut say).map(|m| m.side(true))
        } else {
            bench::measure(cfg, opts.min_time, opts.batches, opts.jobs, &mut say)
        } {
            Err(e) => return cut_short(&stop).ok_or(e),
            Ok(m) => {
                record_measurement(cfg, &m);
                m
            }
        },
    };
    let mut log = match prev {
        Some(mut p) => {
            p.current_ns = measured.median_ns;
            p.current_points = point_list(&measured);
            p
        }
        None => OptimizeLog {
            started: now(),
            baseline_ns: measured.median_ns,
            current_ns: measured.median_ns,
            baseline_points: point_list(&measured),
            current_points: point_list(&measured),
            ..Default::default()
        },
    };
    log.save(cfg);
    let mut current = measured;
    eprintln!("{}: {}", if log.attempts.is_empty() { "baseline" } else { "current (re-measured)" }, current.line());

    let tools_dir = toolbox::ensure(cfg)?;
    let mut previous_analysis: Option<String> = log.attempts.iter().rev().find_map(|a| a.analysis.clone());
    // an idea left "suggested" went to a round that never reached its verdict (interrupted, an API
    // error, a run that ended on an error; every round that does sets `tried`, `confirmed` or
    // `refuted`): back to the bank, to be offered again
    for i in log.ideas.iter_mut() {
        if i.status == "suggested" {
            i.status = "banked".into();
        }
    }

    let mut api_stop = false;
    // the last round's outcome (`held::EXIT_*`) and record, for `--round`, `--defer` and `--json`
    let mut last: Option<(u8, RoundRecord)> = None;
    loop {
        if stop.load(Ordering::SeqCst) {
            log.interrupted = true;
            break;
        }
        if opts.round && last.is_some() {
            break;
        }
        if let Some(n) = opts.cycles.filter(|_| !opts.round) {
            if log.cycles_done() >= n {
                break;
            }
        }
        if let Some(limit) = opts.agent.limit_usd {
            if log.spent_usd >= limit {
                eprintln!("== spending limit reached (${:.2} of ${limit:.2})", log.spent_usd);
                break;
            }
        }
        let resuming_now = resuming.take();
        let cycle = match &resuming_now {
            Some(r) => {
                // the cut-short attempt is replaced by the round's outcome
                log.attempts.retain(|a| a.cycle != r.cycle);
                r.cycle
            }
            None => {
                held::clear_resumable(cfg);
                log.next_cycle()
            }
        };
        eprintln!("\n== cycle {cycle}{}: current {}", opts.cycles.filter(|_| !opts.round).map(|n| format!(" ({} of {n})", log.cycles_done() + 1)).unwrap_or_default(), fmt_ns(current.median_ns));
        let mut agent_opts = Opts {
            agent: opts.agent.agent,
            model: opts.agent.model.clone(),
            yolo: opts.agent.yolo,
            background: false,
            extra_prompt: None,
            max_budget_usd: None,
            effort: opts.agent.effort.clone(),
            extra_args: opts.agent.extra_args.clone(),
            limit_usd: opts.agent.limit_usd.map(|l| (l - log.spent_usd).max(0.5)),
            from_scratch: false,
            agent_cmd: opts.agent.agent_cmd.clone(),
            agent_env: opts.agent.agent_env.clone(),
            max_minutes: opts.max_minutes,
        };
        if agent_opts.limit_usd.is_some() {
            agent_opts.max_budget_usd = agent_opts.limit_usd.map(|l| format!("{l:.2}"));
        }
        // the previous rounds' verdicts are final: finished jails' build output goes (sources, proofs, logs stay)
        prune_jail_builds(cfg);
        // the ideator, before the round, and one banked idea for it (not for a resumed round)
        if let Some(ia) = opts.side.ideator.filter(|_| resuming_now.is_none()) {
            let accepted_so_far: Vec<bool> = log.attempts.iter().filter(|a| a.verdict != API_ERROR_VERDICT).map(|a| a.verdict.starts_with("accepted")).collect();
            if let Some(why) = ideator::should_fire(cycle, opts.side.ideator_every, opts.side.ideator_after_stalls, &accepted_so_far, log.last_ideator) {
                eprintln!("== ideator ({why}): {}", ia.name());
                log.last_ideator = Some(cycle);
                let digest = format!("{}\n{}", current.line(), if current.is_multi() { current.table() } else { String::new() });
                match run_ideator(cfg, &opts, ia, &log, &digest, cycle) {
                    Ok((ideas, cost)) => {
                        log.spent_usd += cost;
                        eprintln!("== ideator banked {} idea(s): {}", ideas.len(), ideas.iter().map(|i| i.title.clone()).collect::<Vec<_>>().join("; "));
                        log.ideas.extend(ideas);
                    }
                    Err(e) => eprintln!("== ideator failed: {e}"),
                }
                log.save(cfg);
            }
        }
        let idea_id = match &resuming_now {
            Some(r) => r.idea_id,
            None => log.ideas.iter_mut().find(|i| i.status == "banked").map(|i| {
                i.status = "suggested".into();
                i.suggested_cycle = Some(cycle);
                i.id
            }),
        };
        let tools_table = toolbox::table(&tools_dir);
        let ctx = RoundCtx { tools_table: &tools_table, idea: idea_id.and_then(|id| log.ideas.iter().find(|i| i.id == id)), has_previous_analysis: previous_analysis.is_some() && !opts.no_history, cycle };
        let notes = read_prompt_extra(&opts);
        let extras = crate::jail::JailExtras { tools_dir: Some(tools_dir.clone()), previous_analysis: if opts.no_history { None } else { previous_analysis.clone() } };
        // from here until the crate is the checkpoint again the crate may hold the round's files (`RoundMarker`)
        save_round_marker(cfg, &RoundMarker { cycle, started: now(), checkpoint: held::checkpoint_fingerprint(cfg) })?;
        let run = match &resuming_now {
            None => {
                let text = prompt(cfg, &opts, &current, &log, &ctx, opts.agent.extra_prompt.as_deref(), notes.as_deref())?;
                agent::run_foreground(cfg, &agent_opts, &text, bin, &stop, &format!("opt{cycle}"), &extras)?
            }
            Some(r) => {
                // a session to continue is told to go on; without one, a fresh session gets the round's prompt again
                let text = match &r.session_id {
                    Some(_) => agent::RESUME_PROMPT.to_string(),
                    None => fs::read_to_string(r.jail.join("PROMPT.md")).map_err(|e| format!("{}: {e}", r.jail.join("PROMPT.md").display()))?,
                };
                let from = agent::ResumeFrom { jail: r.jail.clone(), session: r.session_id.clone(), n: r.resumes + 1 };
                eprintln!("== resuming round {cycle} ({}: {})", r.reason, r.detail);
                agent::run_foreground_with(cfg, &agent_opts, &text, bin, &stop, &format!("opt{cycle}r{}", r.resumes + 1), &extras, Some(&from))?
            }
        };
        let this_cost = run.usage.cost_usd.or(run.usage.est_cost_usd);
        log.spent_usd += this_cost.unwrap_or(0.0);
        // a resumed round's cost and tokens: every run's
        let prev = resuming_now.as_ref().map(|r| (r.cost_usd, r.tokens_in, r.tokens_out, r.elapsed_secs)).unwrap_or_default();
        let cost = match (this_cost, resuming_now.is_some()) {
            (Some(c), _) => Some(c + prev.0),
            // an agent that reports no cost (agy) stays unknown, not $0, over its resumed runs
            (None, true) => (prev.0 > 0.0).then_some(prev.0),
            (None, false) => None,
        };
        let resumes = resuming_now.as_ref().map(|r| r.resumes + 1).unwrap_or(0);
        let jail = run.job.jail.clone();
        let analysis = fs::read_to_string(jail.join("ANALYSIS.md")).ok().filter(|t| !t.trim().is_empty());
        let mut attempt = Attempt {
            cycle,
            job: run.job.id.clone(),
            verdict: String::new(),
            ns: None,
            points: Vec::new(),
            summary: run.usage.last_message.chars().take(1200).collect(),
            cost_usd: cost,
            cost_is_estimate: run.usage.cost_usd.is_none(),
            tokens_in: run.usage.input_tokens + prev.1,
            tokens_out: run.usage.output_tokens + prev.2,
            elapsed_secs: status::job_elapsed(&run.job) + prev.3,
            agent: agent_opts.agent.name().into(),
            postmortem: None,
            analysis: analysis.clone(),
            idea_id,
        };
        let mut rec = RoundRecord {
            cycle,
            job: run.job.id.clone(),
            jail: jail.clone(),
            agent: agent_opts.agent.name().into(),
            model: agent_opts.model.clone(),
            cost: crate::held::Cost { usd: cost, estimate: run.usage.cost_usd.is_none(), tokens_in: attempt.tokens_in, tokens_out: attempt.tokens_out, elapsed_secs: attempt.elapsed_secs },
            resumes,
            ..Default::default()
        };
        // what `--resume` needs to continue this round
        let resumable = |reason: &str, detail: String| held::Resumable {
            cycle,
            job: run.job.id.clone(),
            jail: jail.clone(),
            agent: agent_opts.agent.name().into(),
            model: agent_opts.model.clone(),
            session_id: run.usage.session_id.clone().or_else(|| resuming_now.as_ref().and_then(|r| r.session_id.clone())),
            reason: reason.into(),
            detail,
            cost_usd: cost.unwrap_or(0.0),
            tokens_in: attempt.tokens_in,
            tokens_out: attempt.tokens_out,
            elapsed_secs: attempt.elapsed_secs,
            resumes,
            idea_id,
            checkpoint: held::checkpoint_fingerprint(cfg),
            suspended_at: now(),
        };
        // the round's time limit: judged on the jail's last verified state when it has one that is not the
        // checkpoint's (`restore_last_pass`); otherwise interrupted, the jail and the session kept for `--resume`
        let mut time_limit_note: Option<String> = None;
        if run.timed_out {
            let m = opts.max_minutes.unwrap_or(0.0);
            match restore_last_pass(cfg, &jail) {
                Ok(Some(lp)) => {
                    let note = format!("cut by the round time limit ({m} min): judged on the jail's last verified state (verify PASS at {} UTC)", fmt_time(lp.report_time));
                    eprintln!("cycle {cycle}: {note}");
                    time_limit_note = Some(note);
                }
                Ok(None) => eprintln!("cycle {cycle}: cut by the round time limit ({m} min); no verified state of the jail differs from the checkpoint"),
                Err(e) => eprintln!("cycle {cycle}: cut by the round time limit ({m} min); the jail's last verified state could not be restored ({e})"),
            }
        }
        if run.timed_out && time_limit_note.is_none() {
            let m = opts.max_minutes.unwrap_or(0.0);
            attempt.verdict = format!("interrupted (round time limit: {m} min)");
            rec.verdict = attempt.verdict.clone();
            let r = resumable("time_limit", format!("{m} min"));
            held::save_resumable(cfg, &r)?;
            rec.resume = Some(r);
            rebank(&mut log, idea_id);
            log.attempts.push(attempt);
            log.save(cfg);
            revert(cfg, "the round's time limit")?;
            last = Some((held::EXIT_INTERRUPTED, rec));
            if opts.round {
                break;
            }
            continue;
        }
        if run.interrupted && !run.timed_out {
            attempt.verdict = "interrupted".into();
            rec.verdict = attempt.verdict.clone();
            // a resumed round stays resumable, its record brought up to date (this run's cost, tokens, time and
            // session), so a later resume neither loses them nor starts from a stale record
            // (reason `interrupted`, so that a driver that resumes time-limited rounds by itself does not resume one
            // a person stopped)
            if let Some(r) = &resuming_now {
                let first = if r.reason == "interrupted" { r.detail.clone() } else { format!("Ctrl-C during resume {resumes}; first cut short by {}: {}", r.reason, r.detail) };
                let upd = resumable("interrupted", first);
                held::save_resumable(cfg, &upd)?;
                rec.resume = Some(upd);
            }
            rebank(&mut log, idea_id);
            log.attempts.push(attempt);
            log.interrupted = true;
            log.save(cfg);
            revert(cfg, "interrupted")?;
            last = Some((held::EXIT_INTERRUPTED, rec));
            break;
        }
        // an API error (a usage limit, say): every further cycle would end the
        // same way. The text stays visible for wrappers that retry on it.
        if let Some(e) = &run.usage.api_error {
            eprintln!("cycle {cycle}: the agent stopped on an API error: {e}");
            attempt.verdict = API_ERROR_VERDICT.into();
            rec.verdict = format!("{API_ERROR_VERDICT}: {e}");
            let r = resumable("api_error", e.clone());
            held::save_resumable(cfg, &r)?;
            eprintln!("== round {cycle} can be resumed: `cargo djinn optimize --round --resume` (session {}; other credentials: --agent-env-file)", r.session_id.as_deref().unwrap_or("none: a fresh one in the same jail"));
            rec.resume = Some(r);
            rebank(&mut log, idea_id);
            log.attempts.push(attempt);
            log.save(cfg);
            revert(cfg, "the agent stopped on an API error")?;
            api_stop = true;
            last = Some((held::EXIT_API_ERROR, rec));
            break;
        }
        // the round reaches its verdict: nothing left to resume
        held::clear_resumable(cfg);
        // the round's changes against HEAD, while the checkpoint is still HEAD
        let ck = checkpoint_dir(cfg);
        let (jsol, jmain, jhelpers) = (crate::jail::sol_in(cfg, &jail), jail.join(cfg.proof_main_rel()), jail.join(cfg.proof_helpers_rel()));
        let (ckmain, ckhelpers) = (ck.join("Proofs.main"), ck.join("Proofs"));
        let diff = postmortem::tree_diff(&[(ck.join("solution").as_path(), jsol.as_path()), (ckmain.as_path(), jmain.as_path()), (ckhelpers.as_path(), jhelpers.as_path())]);
        let mut round_report: Option<String> = None;
        // a revert or checkpoint that fails ends the run, after the round is on record
        let restore: Result<(), String>;
        let mut code = held::EXIT_REJECTED;
        let accepted = 'judge: {
            // (0) the agent changed nothing (it died at its start, or left the files as they were): there is nothing to
            // verify or measure, and no verdict measurement is spent on the checkpoint against itself
            if changed_nothing(cfg, &jail) {
                attempt.verdict = NO_CHANGE_VERDICT.into();
                eprintln!("cycle {cycle}: {}", attempt.verdict);
                // the agent's own verifies may have synced other files into the crate since
                restore = if crate::held::crate_fingerprint(cfg) == crate::held::checkpoint_fingerprint(cfg) {
                    clear_round_marker(cfg);
                    Ok(())
                } else {
                    revert(cfg, "the round changed nothing")
                };
                rec.fingerprints = Some(crate::held::Fingerprints::take(cfg, crate::held::jail_fingerprint(cfg, &jail)));
                break 'judge false;
            }
            // (1) it must verify, with the agent's files synced from its jail
            let r = verify::verify(cfg, Some(&jail), &mut Log::new(false));
            // Ctrl-C during the verify (it reaches the verifier's processes too, so a FAIL may be the interrupt's):
            // interrupted, not a verdict on the round
            if stop.load(Ordering::SeqCst) {
                attempt.verdict = INTERRUPTED_VERIFY.into();
                eprintln!("cycle {cycle}: {} — reverting", attempt.verdict);
                restore = revert(cfg, "interrupted");
                log.interrupted = true;
                code = held::EXIT_INTERRUPTED;
                break 'judge false;
            }
            // a PASS with a `fn` left unimplemented is the specification's PASS, not the crate's
            // (the deleted `fn` would be compiled from nothing the verify checked)
            let missing = r.unimplemented();
            if !r.pass || !missing.is_empty() {
                attempt.verdict = if r.pass { format!("did not verify: not implemented: {}", missing.join(", ")) } else { format!("did not verify (stage: {})", r.stage) };
                eprintln!("cycle {cycle}: {}", attempt.verdict);
                restore = revert(cfg, "verification failed");
                break 'judge false;
            }
            // what is measured: the jail's files, as the verify left them
            let candidate_fp = crate::held::jail_fingerprint(cfg, &jail);
            // (2) it must be better beyond noise and threshold: faster, for a
            // multi-point workload a better trade-off curve, for independent
            // points faster somewhere and slower nowhere (`--judge weighted`:
            // the bootstrap interval of the gain clears the bar)
            // `--paired`: against the checkpoint's runner, round by round; otherwise on its own
            let yard_solution = checkpoint_dir(cfg).join("solution");
            let mut measure_round = |scale: usize| -> Result<Measurement, String> {
                if opts.paired {
                    bench::measure_paired(cfg, &yard_solution, &bench::PairedOpts { min_time: opts.min_time, batches: opts.batches, rounds: opts.rounds * scale, jobs: opts.jobs, unpinned: opts.unpinned.clone(), points: None }, &mut say)
                } else {
                    bench::measure(cfg, opts.min_time * scale as f64, opts.batches * scale, opts.jobs, &mut say)
                }
            };
            let mut m = match measure_round(1) {
                Err(e) if e.starts_with(bench::TIMED_OUT) => {
                    attempt.verdict = format!("slower: {e}");
                    eprintln!("cycle {cycle}: {}", attempt.verdict);
                    restore = revert(cfg, "the benchmark ran past its time limit");
                    break 'judge false;
                }
                // a measurement cut by Ctrl-C (which reaches the runners too), or one that failed: the crate goes
                // back to the checkpoint either way, so the next round never starts from an unjudged candidate
                Err(e) => {
                    let interrupted = stop.load(Ordering::SeqCst);
                    attempt.verdict = if interrupted { "interrupted (during the measurement)".to_string() } else { format!("the measurement failed: {e}") };
                    eprintln!("cycle {cycle}: {} — reverting", attempt.verdict);
                    restore = revert(cfg, if interrupted { "interrupted" } else { "the measurement failed" });
                    if interrupted {
                        log.interrupted = true;
                        code = held::EXIT_INTERRUPTED;
                    }
                    break 'judge false;
                }
                Ok(m) => m,
            };
            // (verdict, borderline: more batches could change it, statistics)
            // `second`: the pooled re-measurement of a borderline result, judged (weighted) at the stricter level
            let decide = |m: &Measurement, second: bool| -> (Result<f64, String>, bool, crate::stats::Stats) {
                // paired: the yardstick's side is the current state, measured in the same rounds
                let (st, old, new) = if m.paired {
                    let (o, n) = m.paired_sides();
                    (crate::stats::compare_paired(m, weights.as_ref()), o, n)
                } else {
                    (crate::stats::compare(&current, m, weights.as_ref()), current.clone(), m.clone())
                };
                match opts.judge {
                    Judge::Default => {
                        let v = judge(&old, &new, opts.threshold, size_threshold(&opts), true);
                        let borderline = v.is_err() && judge(&old, &new, opts.threshold, size_threshold(&opts), false).is_ok();
                        (v, borderline, st)
                    }
                    Judge::Weighted => {
                        let v = crate::stats::weighted_verdict_at(&st, opts.threshold, opts.class_slack, if second { crate::stats::REMEASURE_CONFIDENCE } else { crate::stats::CONFIDENCE });
                        let borderline = v.is_err() && st.more_samples_could_pass(opts.threshold);
                        (v, borderline, st)
                    }
                }
            };
            let (mut verdict, borderline, mut st) = decide(&m, false);
            let mut pooled_note: Option<String> = None;
            if borderline {
                // better than the threshold, not than the noise: measure again,
                // longer, instead of rejecting a gain that load blurred. The two
                // measurements are POOLED (not the second alone), so the second look
                // adds evidence rather than a second chance at the same level
                eprintln!("cycle {cycle}: borderline ({}) — re-measuring with twice the {}, pooled with the first", verdict.as_ref().unwrap_err(), if opts.paired { "rounds" } else { "batches" });
                // past the time limit, the first measurement's verdict stands
                match measure_round(2) {
                    Err(e) if e.starts_with(bench::TIMED_OUT) => eprintln!("cycle {cycle}: the re-measurement {e}; keeping the first"),
                    Err(e) if stop.load(Ordering::SeqCst) => {
                        attempt.verdict = "interrupted (during the re-measurement)".to_string();
                        eprintln!("cycle {cycle}: {} ({e}) — reverting", attempt.verdict);
                        restore = revert(cfg, "interrupted");
                        log.interrupted = true;
                        code = held::EXIT_INTERRUPTED;
                        break 'judge false;
                    }
                    Err(e) => eprintln!("cycle {cycle}: the re-measurement failed ({e}); keeping the first"),
                    Ok(r) => {
                        m = bench::pool(&m, &r);
                        (verdict, _, st) = decide(&m, true);
                        pooled_note = Some(format!("borderline: re-measured and pooled with the first measurement ({} samples per side)", st.samples));
                    }
                }
            }
            eprintln!("cycle {cycle}: {}", st.line());
            attempt.ns = Some(m.median_ns);
            attempt.points = point_list(&m);
            round_report = Some(format!(
                "before: {}\nafter:  {}\n{}{}",
                current.line(),
                m.line(),
                if m.is_multi() { format!("before:\n{}after:\n{}", current.table(), m.table()) } else { String::new() },
                format!("statistics: {}\n{}", st.line(), st.table())
            ));
            rec.advice = Some(crate::held::Advice {
                accept: verdict.is_ok(),
                verdict: match &verdict {
                    Ok(g) => format!("accepted ({:.1}% better)", g * 100.0),
                    Err(why) => why.clone(),
                },
                gain: match &verdict {
                    Ok(g) => Some(*g),
                    Err(_) => Some(st.gain),
                },
                judge: opts.judge.name().into(),
                threshold: opts.threshold,
                advisory: opts.judge == Judge::Weighted && !m.paired,
                note: match (opts.judge == Judge::Weighted && !m.paired, &pooled_note) {
                    (true, Some(p)) => Some(format!("{WEIGHTED_UNPAIRED_NOTE}; {p}")),
                    (true, None) => Some(WEIGHTED_UNPAIRED_NOTE.into()),
                    (false, p) => p.clone(),
                },
            });
            rec.stats = Some(st);
            // paired: the yardstick's side as the baseline, the full paired measurement as the candidate
            rec.baseline = Some(if m.paired { m.side(true) } else { current.clone() });
            rec.candidate = Some(m.clone());
            if opts.defer {
                // HELD: back to HEAD, the jail and the measurement kept for `optimize accept`
                let advice = rec.advice.as_ref().unwrap();
                attempt.verdict = format!("held (advice: {})", if advice.accept { advice.verdict.clone() } else { format!("reject: {}", advice.verdict) });
                eprintln!("cycle {cycle}: HELD — {}", attempt.verdict);
                restore = revert(cfg, "the round is held for `optimize accept` / `reject`");
                rec.held = true;
                rec.held_at = Some(now());
                code = held::EXIT_HELD;
                rec.fingerprints = Some(crate::held::Fingerprints::take(cfg, candidate_fp));
                break 'judge false;
            }
            match verdict {
                Ok(improvement) => {
                    attempt.verdict = format!("accepted ({:.1}% better)", improvement * 100.0);
                    eprintln!("cycle {cycle}: ACCEPTED — {} → {} ({:.1}% better)", fmt_ns(current.median_ns), fmt_ns(m.median_ns), improvement * 100.0);
                    current = m.side(false);
                    log.current_ns = current.median_ns;
                    log.current_points = point_list(&current);
                    log.accepted += 1;
                    restore = checkpoint(cfg);
                    record_verified(cfg);
                    code = held::EXIT_ACCEPTED;
                    rec.fingerprints = Some(crate::held::Fingerprints::take(cfg, candidate_fp));
                    true
                }
                Err(why) => {
                    attempt.verdict = why;
                    eprintln!("cycle {cycle}: {} — reverting", attempt.verdict);
                    restore = revert(cfg, "not better");
                    rec.fingerprints = Some(crate::held::Fingerprints::take(cfg, candidate_fp));
                    false
                }
            }
        };
        if let Some(n) = &time_limit_note {
            attempt.verdict = format!("{} ({n})", attempt.verdict);
            rec.time_limit = Some(n.clone());
        }
        rec.verdict = attempt.verdict.clone();
        if let Err(e) = restore {
            // the round is on record (its verdict, its cost, its idea as tried) before the error
            // ends the run: a restart resumes this history and the spending it counts
            if let Some(i) = idea_id.and_then(|id| log.ideas.iter_mut().find(|i| i.id == id)) {
                i.status = "tried".into();
            }
            log.attempts.push(attempt);
            log.save(cfg);
            return Err(e);
        }
        // interrupted while it was judged (Ctrl-C during the verify or a measurement): no verdict, so no post-mortem,
        // and the idea goes back to the bank; the round does not count toward `--cycles` (`OptimizeLog::cycles_done`)
        if code == held::EXIT_INTERRUPTED {
            rebank(&mut log, idea_id);
            log.attempts.push(attempt);
            log.save(cfg);
            last = Some((code, rec));
            break;
        }
        // the checkpoint's latest measurement, for the next round's prompt (`VerifiedStamp`)
        match (&rec.candidate, accepted) {
            (Some(m), _) if m.paired => record_measurement(cfg, &m.side(!accepted)),
            (_, true) => record_measurement(cfg, &current),
            _ => {}
        }
        // the post-mortem, the toolbox and the hand-over
        if let Some(pa) = opts.side.postmortem_for(agent_opts.agent) {
            let transcript = postmortem::transcript_digest(&run.job.log, 40_000);
            let idea_text = idea_id.and_then(|id| log.ideas.iter().find(|i| i.id == id)).map(|i| i.text_for_prompt());
            let input = postmortem::Input {
                cycle,
                backend: cfg.backend_title(),
                agent: agent_opts.agent.name(),
                verdict: &attempt.verdict,
                accepted,
                report: round_report.as_deref(),
                diff: &diff,
                final_message: &run.usage.last_message,
                analysis: analysis.as_deref(),
                transcript: &transcript,
                suggested_idea: idea_text.as_deref(),
            };
            let pm_log = jail.join("postmortem.log");
            eprintln!("== post-mortem by {}", pa.name());
            let pm_model = opts.side.postmortem_model.clone().or_else(|| if pa == agent_opts.agent { agent_opts.model.clone() } else { None });
            let pm_effort = opts.side.postmortem_effort.clone().or(Some("high".into()));
            let mut pm_cost = 0.0;
            let pm = match postmortem::write_with(&input, &mut |p| {
                agent::one_shot(pa, pm_model.as_deref(), pm_effort.as_deref(), p, &jail, 1800, Some(&pm_log), opts.side.postmortem_max_turns, &agent_opts.agent_env).map(|(t, c)| {
                    pm_cost += c;
                    t
                })
            }) {
                Ok(pm) => pm,
                Err(e) => {
                    eprintln!("== post-mortem failed ({e}); recording the agent's own summary");
                    postmortem::fallback(&run.usage.last_message, accepted)
                }
            };
            log.spent_usd += pm_cost;
            rec.cost.usd = Some(rec.cost.usd.unwrap_or(0.0) + pm_cost);
            eprintln!("post-mortem [{}] {}: {}", pm.verdict, pm.title, pm.one_liner);
            if let Some(i) = idea_id.and_then(|id| log.ideas.iter_mut().find(|i| i.id == id)) {
                i.status = match pm.verdict.as_str() {
                    "confirmed" => "confirmed".into(),
                    "refuted" => "refuted".into(),
                    _ => "tried".into(),
                };
            }
            attempt.postmortem = Some(pm);
        } else if let Some(i) = idea_id.and_then(|id| log.ideas.iter_mut().find(|i| i.id == id)) {
            i.status = "tried".into();
        }
        log.attempts.push(attempt);
        log.save(cfg);
        if rec.held {
            held::save_pending(cfg, &rec)?;
            eprintln!("== round {cycle} is held: `cargo djinn optimize accept` lands it, `optimize reject` discards it (jail {})", jail.display());
        }
        let adopted = toolbox::adopt_newtools(&jail, &tools_dir);
        if !adopted.is_empty() {
            eprintln!("== toolbox: adopted {}", adopted.join(", "));
        }
        if let Some(a) = &analysis {
            previous_analysis = Some(a.clone());
            let d = cfg.state_dir().join("optimize").join("analysis");
            let _ = fs::create_dir_all(&d);
            let _ = fs::write(d.join(format!("{cycle:04}.md")), a);
        }
        let was_held = rec.held;
        last = Some((code, rec));
        // one held round at a time: the run ends on it
        if was_held {
            break;
        }
    }
    log.finished = Some(now());
    log.save(cfg);
    // report
    eprintln!("\n{:<6} {:<34} {:>12} {:>9} {:>10} {:>8}", "cycle", "verdict", "time/iter", "speedup", "cost", "wall");
    for a in &log.attempts {
        eprintln!(
            "{:<6} {:<34} {:>12} {:>9} {:>10} {:>8}",
            a.cycle,
            a.verdict.chars().take(34).collect::<String>(),
            a.ns.map(fmt_ns).unwrap_or("—".into()),
            a.ns.map(|n| format!("{:.2}×", log.baseline_ns / n)).unwrap_or("—".into()),
            a.cost_usd.map(|c| format!("{}${c:.2}", if a.cost_is_estimate { "~" } else { "" })).unwrap_or("n/a".into()),
            format!("{}m{:02}s", a.elapsed_secs / 60, a.elapsed_secs % 60)
        );
    }
    eprintln!("{}", log.summary_line());
    if api_stop {
        eprintln!("optimize: stopped because the agent hit an API error (see above); run again to resume this history");
    }
    let held_now = last.as_ref().is_some_and(|(c, _)| *c == held::EXIT_HELD);
    let code = if opts.round {
        last.as_ref().map(|(c, _)| *c).unwrap_or(if log.interrupted { held::EXIT_INTERRUPTED } else { held::EXIT_ERROR })
    } else if api_stop {
        EXIT_API_ERROR
    } else if held_now {
        held::EXIT_HELD
    } else if log.accepted > 0 {
        0
    } else {
        1
    };
    if opts.json {
        let msg = match &last {
            Some((_, r)) => format!("round {}: {}", r.cycle, r.verdict),
            None => "no round ran".to_string(),
        };
        let mut rep = held::Report::new("round", code, msg, last.map(|(_, r)| r));
        rep.optimize = Some(serde_json::json!({ "baseline_ns": log.baseline_ns, "current_ns": log.current_ns, "speedup": log.speedup(), "attempts": log.attempts.len(), "accepted": log.accepted, "spent_usd": log.spent_usd }));
        rep.print();
    }
    Ok(code)
}

#[cfg(test)]
mod resume_tests {
    use super::*;
    fn attempt(cycle: usize, verdict: &str) -> Attempt {
        Attempt { cycle, job: String::new(), verdict: verdict.into(), ns: None, points: vec![], summary: String::new(), cost_usd: Some(1.0), cost_is_estimate: false, tokens_in: 0, tokens_out: 0, elapsed_secs: 0, agent: String::new(), postmortem: None, analysis: None, idea_id: None }
    }

    #[test]
    fn a_restart_continues_the_history() {
        let log = OptimizeLog {
            started: 1,
            finished: Some(2),
            baseline_ns: 100.0,
            current_ns: 80.0,
            attempts: vec![attempt(1, "accepted (20.0% better)"), attempt(2, "not faster (+1.0%, needed 3.0%)"), attempt(3, API_ERROR_VERDICT)],
            accepted: 1,
            spent_usd: 3.0,
            interrupted: true,
            ..Default::default()
        };
        // through the file, as a restarted run sees it
        let back: OptimizeLog = serde_json::from_str(&serde_json::to_string(&log).unwrap()).unwrap();
        let r = back.resumed();
        assert_eq!((r.finished, r.interrupted), (None, false));
        assert_eq!((r.baseline_ns, r.accepted, r.spent_usd), (100.0, 1, 3.0));
        // the API-error cycle does not count toward --cycles; numbering goes on
        assert_eq!(r.cycles_done(), 2);
        assert_eq!(r.next_cycle(), 4);
        // nor do rounds Ctrl-C cut short before their verdict; a round over its time limit does
        let mut r = r;
        r.attempts.extend([attempt(4, "interrupted"), attempt(5, INTERRUPTED_VERIFY), attempt(6, "interrupted (during the measurement)"), attempt(7, "interrupted (round time limit: 1 min)")]);
        assert_eq!(r.cycles_done(), 3);
        assert!(interrupted_by_user(INTERRUPTED_VERIFY) && !interrupted_by_user("interrupted (round time limit: 1 min)"));
        assert_eq!(OptimizeLog::default().next_cycle(), 1);
    }

    #[test]
    fn a_resume_continues_only_a_session_the_agent_can() {
        let r = |agent: &str, s: Option<&str>| crate::held::Resumable { cycle: 4, agent: agent.into(), session_id: s.map(String::from), ..Default::default() };
        assert_eq!(resume_session(&r("claude", Some("S1")), Agent::Claude), (Some("S1".into()), None));
        assert_eq!(resume_session(&r("custom", Some("S1")), Agent::Custom).0.as_deref(), Some("S1"));
        assert_eq!(resume_session(&r("agy", Some("conv-1")), Agent::Agy), (Some("conv-1".into()), None));
        // a Codex round cut short: its thread id is not a session to continue; a fresh one in the same jail
        let (s, why) = resume_session(&r("codex", Some("thread-9")), Agent::Codex);
        assert!(s.is_none() && why.unwrap().contains("codex"));
        let (s, why) = resume_session(&r("omp", Some("x")), Agent::Omp);
        assert!(s.is_none() && why.is_some());
        // another agent than the one that ran the round
        let (s, why) = resume_session(&r("codex", Some("thread-9")), Agent::Claude);
        assert!(s.is_none() && why.unwrap().contains("ran under codex"));
        assert_eq!(resume_session(&r("codex", None), Agent::Codex), (None, None));
    }

    #[test]
    fn max_minutes_caps_a_round_over_its_resumes() {
        assert_eq!(resume_minutes(None, 10_000), Ok(None));
        assert_eq!(resume_minutes(Some(10.0), 120), Ok(Some(8.0)));
        assert!(resume_minutes(Some(2.0), 120).unwrap_err().contains("--max-minutes"));
    }

    #[test]
    fn a_usage_limit_is_an_api_error() {
        let dir = std::env::temp_dir().join(format!("djinn-opt-test-{}", std::process::id()));
        let _ = fs::create_dir_all(&dir);
        let log = dir.join("agent.log");
        fs::write(&log, "{\"type\":\"result\",\"subtype\":\"success\",\"is_error\":true,\"result\":\"You've hit your limit · resets 3pm\",\"total_cost_usd\":0}\n").unwrap();
        let u = status::summarize_log(&log, None);
        assert_eq!(u.api_error.as_deref(), Some("You've hit your limit · resets 3pm"));
        let _ = fs::remove_dir_all(&dir);
    }

    /// A crate whose report is a PASS of its files, checkpointed and recorded.
    fn verified_mini(name: &str) -> (PathBuf, Config) {
        let d = std::env::temp_dir().join(format!("djinn-opt-stamp-{name}-{}", std::process::id()));
        let _ = fs::remove_dir_all(&d);
        fs::create_dir_all(d.join("src")).unwrap();
        fs::write(d.join("Cargo.toml"), "[package]\nname = \"mini\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[package.metadata.djinn]\nnamespace = \"Mini\"\nbench = \"bench::workload\"\n\n[workspace]\n").unwrap();
        fs::write(d.join("src").join("lib.rs"), "pub mod bench { pub fn workload() {} }\n").unwrap();
        let cfg = crate::config::load_config(&d.join("Cargo.toml")).unwrap();
        fs::create_dir_all(cfg.solution_dir()).unwrap();
        fs::write(cfg.solution_dir().join("mod.rs"), "// v1\n").unwrap();
        fs::create_dir_all(cfg.proof_main().parent().unwrap()).unwrap();
        fs::write(cfg.proof_main(), "-- proofs\n").unwrap();
        let pass = |cfg: &Config| {
            verify::Report { time: now(), duration_secs: 1, pass: true, stage: "done".into(), obligations: Default::default(), declarations: Vec::new(), errors: Vec::new(), log_tail: Vec::new(), evidence: verify::evidence(cfg), backend: cfg.backend }.save(cfg)
        };
        pass(&cfg);
        checkpoint(&cfg).unwrap();
        record_verified(&cfg);
        (d, cfg)
    }

    #[test]
    fn a_verified_checkpoint_skips_the_confirm_until_anything_changes() {
        let (d, cfg) = verified_mini("skip");
        assert!(verified_unchanged(&cfg).is_ok(), "{:?}", verified_unchanged(&cfg));
        // the measurement is kept for this checkpoint only
        let m = Measurement { median_ns: 42.0, ..Default::default() };
        record_measurement(&cfg, &m);
        assert_eq!(verified_unchanged(&cfg).unwrap().measurement.map(|m| m.median_ns), Some(42.0));
        // a changed solution (the report no longer covers it)
        fs::write(cfg.solution_dir().join("mod.rs"), "// v2\n").unwrap();
        assert!(verified_unchanged(&cfg).unwrap_err().contains("stale"));
        fs::write(cfg.solution_dir().join("mod.rs"), "// v1\n").unwrap();
        assert!(verified_unchanged(&cfg).is_ok());
        // a changed specification or crate source (fingerprinted by the report, like the solution)
        fs::write(d.join("src").join("lib.rs"), "pub mod bench { pub fn workload() { } }\n").unwrap();
        assert!(verified_unchanged(&cfg).unwrap_err().contains("changed: src/lib.rs"), "{:?}", verified_unchanged(&cfg));
        fs::write(d.join("src").join("lib.rs"), "pub mod bench { pub fn workload() {} }\n").unwrap();
        assert!(verified_unchanged(&cfg).is_ok());
        // a FAILed report
        let mut r = verify::Report::load(&cfg).unwrap();
        r.pass = false;
        r.stage = "lake build".into();
        r.save(&cfg);
        assert!(verified_unchanged(&cfg).unwrap_err().contains("FAILed"));
        // a later PASS of the same files is another report: verify again
        r.pass = true;
        r.stage = "done".into();
        r.time += 1;
        r.save(&cfg);
        assert_eq!(verified_unchanged(&cfg).unwrap_err(), "the verify report changed");
        // a crate that differs from the checkpoint (verified, but not checkpointed) records nothing
        record_verified(&cfg);
        assert!(verified_unchanged(&cfg).is_ok());
        fs::write(checkpoint_dir(&cfg).join("solution").join("mod.rs"), "// other\n").unwrap();
        assert!(verified_unchanged(&cfg).is_err());
        record_verified(&cfg);
        assert!(!verified_path(&cfg).exists());
        // an unreadable record
        checkpoint(&cfg).unwrap();
        record_verified(&cfg);
        fs::write(verified_path(&cfg), "{").unwrap();
        assert!(verified_unchanged(&cfg).is_err());
        let _ = fs::remove_dir_all(&d);
    }

    #[test]
    fn a_new_checkpoint_drops_the_measurement() {
        let (d, cfg) = verified_mini("meas");
        record_measurement(&cfg, &Measurement { median_ns: 7.0, ..Default::default() });
        fs::write(cfg.solution_dir().join("mod.rs"), "// v2\n").unwrap();
        verify::Report { time: now(), duration_secs: 1, pass: true, stage: "done".into(), obligations: Default::default(), declarations: Vec::new(), errors: Vec::new(), log_tail: Vec::new(), evidence: verify::evidence(&cfg), backend: cfg.backend }.save(&cfg);
        checkpoint(&cfg).unwrap();
        record_verified(&cfg);
        let s = verified_unchanged(&cfg).unwrap();
        assert!(s.measurement.is_none());
        let _ = fs::remove_dir_all(&d);
    }

    #[test]
    fn a_failed_checkpoint_write_leaves_the_old_one() {
        use std::os::unix::fs::PermissionsExt;
        let (d, cfg) = verified_mini("ckfail");
        let before = crate::held::checkpoint_fingerprint(&cfg);
        fs::write(cfg.solution_dir().join("mod.rs"), "// v2\n").unwrap();
        // the optimize directory read-only: the new checkpoint cannot be staged beside the old
        let opt = checkpoint_dir(&cfg).parent().unwrap().to_path_buf();
        fs::set_permissions(&opt, fs::Permissions::from_mode(0o555)).unwrap();
        let r = checkpoint(&cfg);
        fs::set_permissions(&opt, fs::Permissions::from_mode(0o755)).unwrap();
        assert!(r.is_err());
        assert_eq!(crate::held::checkpoint_fingerprint(&cfg), before, "the old checkpoint stands");
        assert!(!checkpoint_dir(&cfg).with_extension("new").exists());
        // a retry works
        checkpoint(&cfg).unwrap();
        assert_ne!(crate::held::checkpoint_fingerprint(&cfg), before);
        assert_eq!(crate::held::checkpoint_fingerprint(&cfg), crate::held::crate_fingerprint(&cfg));
        assert!(!checkpoint_dir(&cfg).with_extension("old").exists());
        let _ = fs::remove_dir_all(&d);
    }

    /// A jail beside the mini crate with the crate's solution and proofs (as `jail::create` lays them out).
    fn mini_jail(d: &Path, cfg: &Config, name: &str) -> PathBuf {
        let j = d.join(".djinnscratch").join("jails").join(name);
        copy_tree(&cfg.solution_dir(), &crate::jail::sol_in(cfg, &j)).unwrap();
        copy_tree(&cfg.proof_main(), &j.join(cfg.proof_main_rel())).unwrap();
        j
    }

    /// `revert` without the verifier: the checkpoint's files back into the crate.
    fn files_back(cfg: &Config, _why: &str) -> Result<(), String> {
        let d = checkpoint_dir(cfg);
        let _ = fs::remove_dir_all(cfg.solution_dir());
        copy_tree(&d.join("solution"), &cfg.solution_dir())?;
        copy_tree(&d.join("Proofs.main"), &cfg.proof_main())?;
        let _ = fs::remove_dir_all(cfg.proof_helpers());
        if d.join("Proofs").is_dir() {
            copy_tree(&d.join("Proofs"), &cfg.proof_helpers())?;
        }
        Ok(())
    }

    #[test]
    fn a_jail_with_the_checkpoints_files_changed_nothing() {
        let (d, cfg) = verified_mini("nochange");
        let j = mini_jail(&d, &cfg, "20261222-000000-opt1-claude");
        assert!(changed_nothing(&cfg, &j), "the agent died at its start: the jail is the checkpoint");
        // an edit, then put back: still nothing
        fs::write(crate::jail::sol_in(&cfg, &j).join("mod.rs"), "// v2\n").unwrap();
        assert!(!changed_nothing(&cfg, &j));
        fs::write(crate::jail::sol_in(&cfg, &j).join("mod.rs"), "// v1\n").unwrap();
        assert!(changed_nothing(&cfg, &j));
        // a new helper file is a change
        fs::create_dir_all(j.join(cfg.proof_helpers_rel())).unwrap();
        fs::write(j.join(cfg.proof_helpers_rel()).join("H.lean"), "-- h\n").unwrap();
        assert!(!changed_nothing(&cfg, &j));
        assert!(NO_CHANGE_VERDICT.starts_with("no change"), "the scheduler classifies it as not judged by this prefix");
        let _ = fs::remove_dir_all(&d);
    }

    #[test]
    fn a_round_killed_before_its_verdict_is_never_adopted() {
        let (d, cfg) = verified_mini("killed");
        let ck = crate::held::checkpoint_fingerprint(&cfg);
        // the round starts, the agent's verify syncs its files into the crate, and the run is killed
        save_round_marker(&cfg, &RoundMarker { cycle: 7, started: now(), checkpoint: ck.clone() }).unwrap();
        fs::write(cfg.solution_dir().join("mod.rs"), "// the agent's, never judged\n").unwrap();
        let mut log = OptimizeLog { attempts: vec![], ..Default::default() };
        assert!(recover_killed_round_with(&cfg, Some(&mut log), &files_back).unwrap());
        assert_eq!(crate::held::crate_fingerprint(&cfg), ck, "the crate is the checkpoint again");
        assert_eq!(crate::held::checkpoint_fingerprint(&cfg), ck, "the checkpoint did not move");
        assert!(load_round_marker(&cfg).is_none());
        // the unjudged files are kept for a person, the round is in the history and does not count toward --cycles
        let kept: Vec<_> = fs::read_dir(cfg.state_dir().join("optimize").join("unjudged")).unwrap().flatten().collect();
        assert_eq!(kept.len(), 1);
        assert_eq!(fs::read_to_string(kept[0].path().join("solution").join("mod.rs")).unwrap(), "// the agent's, never judged\n");
        assert_eq!(log.attempts.len(), 1);
        assert_eq!((log.attempts[0].cycle, log.attempts[0].verdict.as_str()), (7, KILLED_VERDICT));
        assert_eq!(log.cycles_done(), 0);
        assert_eq!(log.next_cycle(), 8);
        // nothing under way: nothing to do
        assert!(!recover_killed_round_with(&cfg, Some(&mut log), &|_, _| panic!("no revert without a round under way")).unwrap());
        let _ = fs::remove_dir_all(&d);
    }

    #[test]
    fn a_finished_round_clears_its_marker() {
        let (d, cfg) = verified_mini("marker");
        let m = RoundMarker { cycle: 3, started: 1, checkpoint: crate::held::checkpoint_fingerprint(&cfg) };
        save_round_marker(&cfg, &m).unwrap();
        assert_eq!(load_round_marker(&cfg), Some(m.clone()));
        // a round accepted: the new checkpoint is the crate
        fs::write(cfg.solution_dir().join("mod.rs"), "// v2\n").unwrap();
        checkpoint(&cfg).unwrap();
        assert!(load_round_marker(&cfg).is_none());
        // killed with the crate equal to the checkpoint (before the agent synced anything): no revert, the round recorded
        save_round_marker(&cfg, &m).unwrap();
        let mut log = OptimizeLog::default();
        assert!(!recover_killed_round_with(&cfg, Some(&mut log), &|_, _| panic!("nothing to revert")).unwrap());
        assert!(load_round_marker(&cfg).is_none());
        assert_eq!(log.attempts.len(), 1);
        // a history that already has the round (the verdict was recorded before the kill) gets no second entry
        save_round_marker(&cfg, &m).unwrap();
        assert!(!recover_killed_round_with(&cfg, Some(&mut log), &|_, _| panic!("nothing to revert")).unwrap());
        assert_eq!(log.attempts.len(), 1);
        // without a checkpoint there is nothing to go back to
        let _ = fs::remove_dir_all(checkpoint_dir(&cfg));
        save_round_marker(&cfg, &m).unwrap();
        fs::write(cfg.solution_dir().join("mod.rs"), "// v3\n").unwrap();
        assert!(!recover_killed_round_with(&cfg, None, &|_, _| panic!("no checkpoint")).unwrap());
        assert!(load_round_marker(&cfg).is_none());
        let _ = fs::remove_dir_all(&d);
    }

    #[test]
    fn the_time_limit_judges_the_jails_last_verified_state() {
        let (d, cfg) = verified_mini("lastpass");
        let j = mini_jail(&d, &cfg, "20261222-000000-opt2-claude");
        let other = mini_jail(&d, &cfg, "20261222-000000-opt1-claude");
        // no verify of this jail yet
        assert_eq!(restore_last_pass(&cfg, &j).unwrap(), None);
        // a verify of the checkpoint's own files is no state to judge
        note_jail_pass(&cfg, &j, 100);
        assert!(last_pass_of(&cfg, &j).is_none());
        // the agent's version 2 verifies (the verify synced it into the crate)
        fs::write(crate::jail::sol_in(&cfg, &j).join("mod.rs"), "// v2 verified\n").unwrap();
        fs::write(cfg.solution_dir().join("mod.rs"), "// v2 verified\n").unwrap();
        note_jail_pass(&cfg, &j, 200);
        let v2 = crate::held::jail_fingerprint(&cfg, &j);
        assert_eq!(last_pass_of(&cfg, &j).map(|s| (s.fingerprint, s.report_time)), Some((v2.clone(), 200)));
        assert!(last_pass_of(&cfg, &other).is_none(), "another round's jail has no verified state");
        // then the agent works on (version 3, not verified) until the time limit
        fs::write(crate::jail::sol_in(&cfg, &j).join("mod.rs"), "// v3 half done\n").unwrap();
        fs::create_dir_all(j.join(cfg.proof_helpers_rel())).unwrap();
        fs::write(j.join(cfg.proof_helpers_rel()).join("New.lean"), "-- wip\n").unwrap();
        let s = restore_last_pass(&cfg, &j).unwrap().expect("a verified state to judge");
        assert_eq!(s.report_time, 200);
        assert_eq!(crate::held::jail_fingerprint(&cfg, &j), v2, "the jail holds what last verified");
        assert!(!j.join(cfg.proof_helpers_rel()).join("New.lean").exists());
        assert!(!changed_nothing(&cfg, &j));
        // the agent's own last files are kept
        let keep = cfg.state_dir().join("optimize").join("time-limit").join("20261222-000000-opt2-claude");
        assert_eq!(fs::read_to_string(keep.join("solution").join("mod.rs")).unwrap(), "// v3 half done\n");
        assert!(keep.join("Proofs").join("New.lean").exists());
        // a jail already at its verified state is left as it is
        assert!(restore_last_pass(&cfg, &j).unwrap().is_some());
        // a tampered copy is not used
        fs::write(last_pass_dir(&cfg).join("solution").join("mod.rs"), "// edited\n").unwrap();
        assert!(last_pass_of(&cfg, &j).is_none());
        let _ = fs::remove_dir_all(&d);
    }

    #[test]
    fn the_held_staleness_check_sees_the_workloads_own_code() {
        let (d, cfg) = verified_mini("wlstale");
        let jail = d.join("jail");
        fs::create_dir_all(&jail).unwrap();
        let fp = crate::held::Fingerprints::take(&cfg, crate::held::jail_fingerprint(&cfg, &jail));
        assert!(!fp.workload.is_empty());
        assert!(crate::held::stale(&cfg, &fp, &jail).is_empty());
        // the workload module changes: stale, as `workload`
        fs::write(d.join("src").join("lib.rs"), "pub mod bench { pub fn workload() { let _ = 1; } }\n").unwrap();
        let st = crate::held::stale(&cfg, &fp, &jail);
        assert!(st.iter().any(|(w, _)| w == "workload"), "{st:?}");
        fs::write(d.join("src").join("lib.rs"), "pub mod bench { pub fn workload() {} }\n").unwrap();
        assert!(crate::held::stale(&cfg, &fp, &jail).is_empty());
        // Cargo.lock and bench-data count; the verifier's outputs in the work directory do not
        fs::write(d.join("Cargo.lock"), "# lock\n").unwrap();
        assert!(crate::held::stale(&cfg, &fp, &jail).iter().any(|(w, _)| w == "workload"));
        fs::remove_file(d.join("Cargo.lock")).unwrap();
        fs::create_dir_all(d.join("bench-data")).unwrap();
        fs::write(d.join("bench-data").join("in.bin"), "x").unwrap();
        assert!(crate::held::stale(&cfg, &fp, &jail).iter().any(|(w, _)| w == "workload"));
        fs::remove_dir_all(d.join("bench-data")).unwrap();
        fs::write(cfg.work_dir.join("report-extra.toml"), "x").unwrap();
        assert!(crate::held::stale(&cfg, &fp, &jail).is_empty());
        // a record of an older version (no workload fingerprint, fewer toolchain parts) is not stale for that
        let mut old = fp.clone();
        old.workload.clear();
        old.toolchain_parts.remove("runner");
        old.toolchain_parts.remove("features");
        fs::write(d.join("src").join("lib.rs"), "pub mod bench { pub fn workload() { let _ = 2; } }\n").unwrap();
        assert!(crate::held::stale(&cfg, &old, &jail).is_empty());
        let _ = fs::remove_dir_all(&d);
    }

    #[test]
    fn trees_compare_by_content() {
        let dir = std::env::temp_dir().join(format!("djinn-opt-tree-{}", std::process::id()));
        let (a, b) = (dir.join("a"), dir.join("b"));
        for d in [&a, &b] {
            fs::create_dir_all(d.join("sub")).unwrap();
            fs::write(d.join("sub").join("f.rs"), "x").unwrap();
        }
        assert!(same_tree(&a, &b));
        assert!(same_tree(&dir.join("none1"), &dir.join("none2")));
        fs::write(b.join("sub").join("f.rs"), "y").unwrap();
        assert!(!same_tree(&a, &b));
        fs::write(b.join("sub").join("f.rs"), "x").unwrap();
        fs::write(b.join("g.rs"), "").unwrap();
        assert!(!same_tree(&a, &b));
        let _ = fs::remove_dir_all(&dir);
    }
}

#[cfg(test)]
mod history_tests {
    use super::*;

    #[test]
    fn prompt_templates_render_known_placeholders_only() {
        let mut vals = std::collections::BTreeMap::new();
        vals.insert("cycle", "7".to_string());
        vals.insert("history", String::new());
        assert_eq!(render_template("round {{cycle}}{{ history }} done", &vals).unwrap(), "round 7 done");
        let e = render_template("{{cycle}} {{nonsense}}", &vals).unwrap_err();
        assert!(e.contains("{{nonsense}}") && e.contains("history"), "{e}");
        assert!(check_template("no placeholders, an unclosed {{ brace").is_ok());
        // every documented placeholder is accepted
        let all: String = PROMPT_PLACEHOLDERS.iter().map(|(k, _)| format!("{{{{{k}}}}}")).collect();
        assert!(check_template(&all).is_ok());
    }

    #[test]
    fn post_mortems_replace_the_agents_summaries() {
        let pm = |t: &str| PostMortem { title: t.into(), one_liner: format!("{t} measured"), verdict: "refuted".into(), ..Default::default() };
        let mut attempts = Vec::new();
        for c in 1..=10 {
            attempts.push(Attempt { cycle: c, job: String::new(), verdict: "not faster".into(), ns: None, points: vec![], summary: format!("summary {c}"), cost_usd: None, cost_is_estimate: false, tokens_in: 0, tokens_out: 0, elapsed_secs: 0, agent: "claude".into(), postmortem: (c > 1).then(|| pm(&format!("t{c}"))), analysis: None, idea_id: None });
        }
        let log = OptimizeLog { baseline_ns: 100.0, attempts, ..Default::default() };
        let h = history_sections(&log);
        // the round without a post-mortem keeps its summary; the others point below
        assert!(h.contains("summary 1") && !h.contains("summary 2"), "{h}");
        // the newest FULL_POSTMORTEMS in full, the older one on a line
        assert!(h.contains("### Attempt 10 (claude; harness: not faster) — [refuted] t10"), "{h}");
        assert!(h.contains("### Older post-mortems") && h.contains("- attempt 2 (not faster) — [refuted] t2 measured"), "{h}");
        assert!(!h.contains("### Attempt 2 "), "{h}");
    }
}

#[cfg(test)]
mod verdict_tests {
    use super::*;
    use crate::bench::Point;
    /// points (id, size, batch timings)
    fn m(pts: &[(u64, Option<u64>, &[f64])]) -> Measurement {
        let points: Vec<Point> = pts
            .iter()
            .map(|&(id, size, ns)| {
                let mut s = ns.to_vec();
                s.sort_by(|a, b| a.partial_cmp(b).unwrap());
                Point { id, ns_per_iter: ns.to_vec(), median_ns: s[s.len() / 2], min_ns: s[0], max_ns: s[s.len() - 1], iters_per_batch: 1, size, ..Default::default() }
            })
            .collect();
        Measurement { ns_per_iter: vec![], median_ns: points.iter().map(|p| p.median_ns).sum(), min_ns: 0.0, max_ns: 0.0, iters_per_batch: 1, total_secs: 0.0, points, ..Default::default() }
    }

    #[test]
    fn equal_sizes_judge_every_point() {
        // the frontier of equal sizes is the fastest point alone: a much
        // slower other point must still reject
        let old = m(&[(1, Some(0), &[10.0; 5]), (2, Some(0), &[100.0; 5])]);
        let new = m(&[(1, Some(0), &[8.0; 5]), (2, Some(0), &[150.0; 5])]);
        assert!(old.independent_points());
        assert!(judge(&old, &new, 0.03, 0.005, true).unwrap_err().contains("slower at point 2"));
        let old = m(&[(1, None, &[10.0; 5]), (2, None, &[100.0; 5])]);
        let new = m(&[(1, None, &[8.0; 5]), (2, None, &[90.0; 5])]);
        assert!((judge(&old, &new, 0.03, 0.005, true).unwrap() - 12.0 / 110.0).abs() < 1e-9);
        // a short point a little slower does not veto a gain in total
        let new = m(&[(1, None, &[11.0; 5]), (2, None, &[90.0; 5])]);
        assert!(judge(&old, &new, 0.03, 0.005, true).is_ok());
        // but beyond the per-point cap it does
        let new = m(&[(1, None, &[12.0; 5]), (2, None, &[80.0; 5])]);
        assert!(judge(&old, &new, 0.03, 0.005, true).unwrap_err().contains("slower at point 1"));
        // a big gain at the short point alone is not enough in total
        let new = m(&[(1, None, &[8.0; 5]), (2, None, &[99.0; 5])]);
        assert!(judge(&old, &new, 0.03, 0.005, true).unwrap_err().contains("not faster in total"));
        // nothing faster beyond the threshold
        let new = m(&[(1, None, &[9.9; 5]), (2, None, &[99.0; 5])]);
        assert!(judge(&old, &new, 0.03, 0.005, true).is_err());
    }

    #[test]
    fn one_disturbed_batch_does_not_raise_the_bar() {
        // a 20% gain; one batch of five slowed 3x by load
        let old = m(&[(1, None, &[100.0, 101.0, 99.0, 300.0, 100.0])]);
        let new = m(&[(1, None, &[80.0, 81.0, 79.0, 80.0, 250.0])]);
        assert!(old.noise() < 0.05, "{}", old.noise());
        assert!(judge(&old, &new, 0.03, 0.005, true).is_ok());
        // a plain workload likewise
        let single = |ns: &[f64]| Measurement { ns_per_iter: ns.to_vec(), median_ns: { let mut s = ns.to_vec(); s.sort_by(|a, b| a.partial_cmp(b).unwrap()); s[s.len() / 2] }, min_ns: 0.0, max_ns: 0.0, iters_per_batch: 1, total_secs: 0.0, points: vec![], ..Default::default() };
        assert!(judge(&single(&[100.0, 101.0, 99.0, 300.0, 100.0]), &single(&[80.0, 81.0, 79.0, 80.0, 250.0]), 0.03, 0.005, true).is_ok());
    }

    #[test]
    fn a_borderline_result_is_told_apart() {
        // 10% faster, but the batches spread 20%: rejected with the noise,
        // accepted on the threshold alone — so it is re-measured
        let old = m(&[(1, None, &[100.0; 5])]);
        let new = m(&[(1, None, &[80.0, 85.0, 90.0, 100.0, 105.0])]);
        assert!(judge(&old, &new, 0.03, 0.005, true).is_err());
        assert!(judge(&old, &new, 0.03, 0.005, false).is_ok());
    }

    #[test]
    fn sized_points_keep_the_frontier_rule() {
        let old = m(&[(1, Some(100), &[10.0; 5]), (2, Some(80), &[40.0; 5])]);
        assert!(!old.independent_points());
        let new = m(&[(1, Some(100), &[9.0; 5]), (2, Some(80), &[36.0; 5])]);
        assert!(judge(&old, &new, 0.03, 0.005, true).is_ok());
    }
}
