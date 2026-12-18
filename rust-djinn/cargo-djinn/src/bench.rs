//! `cargo djinn bench`: time the crate's performance workload.
//!
//! The workload is a `pub fn workload()` in the crate, named by
//! `[package.metadata.djinn] bench = "bench::workload"`. A generated runner
//! crate under `.djinnscratch/bench/` depends on the crate by path, is built
//! in release mode, calibrates how many iterations take at least
//! `min_time / batches` seconds, then runs `batches` batches and reports
//! nanoseconds per iteration. The median is the measurement and the spread
//! between batches (the interquartile range, robust to a batch disturbed by
//! load) the noise. A workload module that defines `pub fn output_hash(id:
//! usize) -> u64` (with `bench_points`) has each point's output hash reported
//! next to its size.
//!
//! **Quality** (lossy workloads, `quality_source`): a workload with points
//! whose module defines `pub fn quality(id: usize) -> f64`, or prints
//! `djinn-metric POINT NAME VALUE [size BYTES]` lines when DJINN_BENCH_METRICS
//! is set, has each point's quality (PSNR, say) reported next to its size.
//! Each runner is run once more on this machine for it, one untimed call per
//! point (`read_quality`); the output does not depend on the machine.
//!
//! **Unpinned** (`UnpinnedJob`, paired only): some points can also be run
//! without CPU pinning, after the pinned rounds, and their rounds are
//! reported per point under `unpinned`, apart from the pinned ones.
//!
//! **Paired** (`measure_paired`, `--paired`): the candidate (the crate's
//! solution) is measured against a *yardstick* (a runner of another solution:
//! in `optimize`, the checkpoint's). Both runners are built from the same
//! build slot (`.djinnscratch/bench/slot`), so identical code gives an
//! identical binary. Per point, on one pinned CPU (`taskset`, one per physical
//! core), `rounds` rounds of yardstick, candidate, candidate, yardstick
//! (ABBA); each side's time in a round is the faster of its two runs, and
//! the round's ratio candidate / yardstick. Machine drift cancels in the
//! ratio. The protocol is `run_paired_job`.
//!
//! The bench backend: by default the runners run here. `--bench-wrapper "CMD
//! ARGS"` (or DJINN_BENCH_WRAPPER) runs them through a command instead:
//!
//! - unpaired: `CMD ARGS <runner> <min_time> <batches> <jobs>`; the last line
//!   of its standard output is the runner's report;
//! - paired: `CMD ARGS --djinn-paired-job <job.json>` (a `PairedJob`); the
//!   last line of its standard output is a `PairedResult`, per point and
//!   optionally per machine type. `cargo djinn paired-job <job.json>` runs a
//!   job here: what a remote wrapper runs on the other side.

use crate::config::Config;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

/// An output hash as JSON: 16 hex digits in a string (a u64 does not survive a double).
pub mod hex_opt {
    use serde::{Deserialize, Deserializer, Serializer};
    pub fn serialize<S: Serializer>(v: &Option<u64>, s: S) -> Result<S::Ok, S::Error> {
        match v {
            Some(h) => s.serialize_str(&format!("{h:016x}")),
            None => s.serialize_none(),
        }
    }
    pub fn deserialize<'de, D: Deserializer<'de>>(d: D) -> Result<Option<u64>, D::Error> {
        let v = serde_json::Value::deserialize(d)?;
        Ok(super::parse_hash(&v))
    }
}

/// The runner's `hash` field: 16 hex digits in a string (a JSON number is read too); absent or null: none.
pub fn parse_hash(v: &serde_json::Value) -> Option<u64> {
    v.as_str().and_then(|s| u64::from_str_radix(s.trim().trim_start_matches("0x"), 16).ok()).or_else(|| v.as_u64())
}

/// Paired rounds on one machine type: the yardstick's and the candidate's ns per iteration per round.
#[derive(Serialize, Deserialize, Clone, Debug, Default, PartialEq)]
pub struct TypeRounds {
    #[serde(deserialize_with = "crate::stats::nf::vec")]
    pub yard_ns: Vec<f64>,
    #[serde(deserialize_with = "crate::stats::nf::vec")]
    pub cand_ns: Vec<f64>,
}

impl TypeRounds {
    /// candidate / yardstick per round
    pub fn ratios(&self) -> Vec<f64> {
        self.cand_ns.iter().zip(&self.yard_ns).filter(|(c, y)| **c > 0.0 && **y > 0.0).map(|(c, y)| c / y).collect()
    }
}

fn is_false(b: &bool) -> bool {
    !*b
}

/// One measured point of the workload: a level, say. Sizes are exact; times have noise.
#[derive(Serialize, Deserialize, Clone, Debug, Default)]
pub struct Point {
    pub id: u64,
    /// ns per iteration per batch (paired: the candidate's per round)
    #[serde(deserialize_with = "crate::stats::nf::vec")]
    pub ns_per_iter: Vec<f64>,
    #[serde(deserialize_with = "crate::stats::nf::f64")]
    pub median_ns: f64,
    #[serde(deserialize_with = "crate::stats::nf::f64")]
    pub min_ns: f64,
    #[serde(deserialize_with = "crate::stats::nf::f64")]
    pub max_ns: f64,
    pub iters_per_batch: u64,
    /// what the workload returned: a size to be minimised (`None` for a plain `workload()`)
    pub size: Option<u64>,
    /// the output hash (`output_hash`), when the workload defines one
    #[serde(default, with = "hex_opt", skip_serializing_if = "Option::is_none")]
    pub hash: Option<u64>,
    /// paired: the yardstick's ns per iteration per round
    #[serde(default, skip_serializing_if = "Vec::is_empty", deserialize_with = "crate::stats::nf::vec")]
    pub yard_ns: Vec<f64>,
    /// paired: candidate / yardstick per round (over every machine type, when there are several)
    #[serde(default, skip_serializing_if = "Vec::is_empty", deserialize_with = "crate::stats::nf::vec")]
    pub ratios: Vec<f64>,
    /// paired: the yardstick's size and hash
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub yard_size: Option<u64>,
    #[serde(default, with = "hex_opt", skip_serializing_if = "Option::is_none")]
    pub yard_hash: Option<u64>,
    /// paired through a bench wrapper that reports machine types: the rounds per type
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub types: BTreeMap<String, TypeRounds>,
    /// the output's quality (`quality_source`; higher is better), and paired: the yardstick's
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub quality: Option<f64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub yard_quality: Option<f64>,
    /// paired, for the points run unpinned (`UnpinnedJob`): the unpinned rounds per machine type (`local` here);
    /// never part of `ratios` or the statistics
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub unpinned: BTreeMap<String, TypeRounds>,
    /// a runner reported different sizes or hashes for this point across its runs (the output is not a function of
    /// the input: a bug, or a time-dependent workload); `size` and `hash` are then the first run's
    #[serde(default, skip_serializing_if = "is_false")]
    pub unstable_output: bool,
    /// paired through a bench wrapper that runs per-point mechanical checks (allocations, address space): its report,
    /// as it gave it (`{"ok": bool, "failures": [..], ..}`); the caller judges
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub checks: Option<serde_json::Value>,
}

/// How a measurement's `quality` figures were obtained.
#[derive(Serialize, Deserialize, Clone, Debug, Default, PartialEq)]
pub struct QualityInfo {
    /// the metric's name as the workload reports it (`psnr`, say; `quality` for `pub fn quality`)
    pub metric: String,
    /// `quality_fn` (the workload module's `pub fn quality(id: usize) -> f64`), `metric_lines` (the workload's own
    /// `djinn-metric` lines under DJINN_BENCH_METRICS), or `wrapper` (the bench wrapper reported every figure)
    pub source: String,
    /// where and how, in words
    pub how: String,
}

/// Points also run without CPU pinning in a paired measurement (`--unpinned`), after the pinned rounds, one point at
/// a time: `warmup` rounds dropped, then `rounds` rounds of yardstick, candidate, candidate, yardstick. Part of the
/// paired job, so a bench wrapper can run them elsewhere (on whole machines, say).
#[derive(Serialize, Deserialize, Clone, Debug, Default, PartialEq)]
pub struct UnpinnedJob {
    pub points: Vec<u64>,
    pub rounds: usize,
    #[serde(default)]
    pub warmup: usize,
}

/// The relative spread of batch timings: the interquartile range over the
/// median (the full range for fewer than four batches). One batch slowed by
/// load does not move it, so it does not hide a real gain.
pub fn spread(ns: &[f64]) -> f64 {
    let mut v: Vec<f64> = ns.iter().copied().filter(|x| x.is_finite()).collect();
    if v.len() < 2 {
        return 0.0;
    }
    v.sort_by(|a, b| a.partial_cmp(b).unwrap());
    let n = v.len();
    let med = v[n / 2];
    if med <= 0.0 {
        return 0.0;
    }
    let (lo, hi) = if n < 4 { (v[0], v[n - 1]) } else { (v[n / 4], v[(3 * n) / 4]) };
    (hi - lo) / med
}

/// The middle value (the upper of two); NaN for none.
pub fn median(v: &[f64]) -> f64 {
    let mut s: Vec<f64> = v.iter().copied().filter(|x| !x.is_nan()).collect();
    s.sort_by(|a, b| a.total_cmp(b));
    s.get(s.len() / 2).copied().unwrap_or(f64::NAN)
}

/// The smallest and largest finite value, and the median; all zero for none (never ±∞ or NaN, which JSON cannot
/// carry as numbers).
pub fn min_med_max(v: &[f64]) -> (f64, f64, f64) {
    let f: Vec<f64> = v.iter().copied().filter(|x| x.is_finite()).collect();
    if f.is_empty() {
        return (0.0, 0.0, 0.0);
    }
    (f.iter().copied().fold(f64::INFINITY, f64::min), median(&f), f.iter().copied().fold(f64::NEG_INFINITY, f64::max))
}

impl Point {
    /// Paired: the spread of the ratios over the rounds; otherwise of the batches.
    pub fn noise(&self) -> f64 {
        if self.ratios.is_empty() {
            spread(&self.ns_per_iter)
        } else {
            spread(&self.ratios)
        }
    }
    /// Paired: the median of candidate / yardstick.
    pub fn ratio(&self) -> f64 {
        median(&self.ratios)
    }
    /// Paired: the yardstick's median time.
    pub fn yard_median(&self) -> f64 {
        median(&self.yard_ns)
    }
}

#[derive(Serialize, Deserialize, Clone, Debug, Default)]
pub struct Measurement {
    #[serde(deserialize_with = "crate::stats::nf::vec")]
    pub ns_per_iter: Vec<f64>,
    /// the sum over the points (the single point's, for a plain workload)
    #[serde(deserialize_with = "crate::stats::nf::f64")]
    pub median_ns: f64,
    #[serde(deserialize_with = "crate::stats::nf::f64")]
    pub min_ns: f64,
    #[serde(deserialize_with = "crate::stats::nf::f64")]
    pub max_ns: f64,
    pub iters_per_batch: u64,
    #[serde(deserialize_with = "crate::stats::nf::f64")]
    pub total_secs: f64,
    #[serde(default)]
    pub points: Vec<Point>,
    /// measured against a yardstick (`measure_paired`): every point has its rounds and ratios
    #[serde(default, skip_serializing_if = "is_false")]
    pub paired: bool,
    /// how the points' `quality` was obtained (absent: the workload reports none)
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub quality: Option<QualityInfo>,
    /// paired: the points that were also run unpinned, and how (absent: none)
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub unpinned: Option<UnpinnedJob>,
    /// paired under layout variants (`layout.rs`): how many, their seeds (absent: one layout, as cargo linked it)
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub layout: Option<crate::layout::LayoutInfo>,
    /// paired through a bench wrapper that reports it: the runs' environment beyond PATH and LANG (`GLIBC_TUNABLES=..`)
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub bench_env: Vec<String>,
}

impl Measurement {
    /// Relative spread between batches (`spread`): the worst point's.
    pub fn noise(&self) -> f64 {
        self.points.iter().map(|p| p.noise()).fold(spread(&self.ns_per_iter), f64::max)
    }
    /// Several points whose sizes do not trade off against time (all absent
    /// or all equal): each point is judged on its own.
    pub fn independent_points(&self) -> bool {
        self.points.len() > 1 && self.points.windows(2).all(|w| w[0].size == w[1].size)
    }
    /// Several points with sizes: the frontier rule applies.
    pub fn is_multi(&self) -> bool {
        self.points.len() > 1 || self.points.iter().any(|p| p.size.is_some())
    }
    pub fn line(&self) -> String {
        if self.paired {
            let (yt, ct) = self.points.iter().fold((0.0, 0.0), |(y, c), p| (y + p.yard_median(), c + p.yard_median() * p.ratio()));
            return format!(
                "{} per iteration over {} point(s), {:.4} × the yardstick's {} ({} round(s) of ABBA; noise {:.2}%)",
                fmt_ns(ct),
                self.points.len(),
                if yt > 0.0 { ct / yt } else { f64::NAN },
                fmt_ns(yt),
                self.points.first().map(|p| p.ratios.len()).unwrap_or(0),
                self.noise() * 100.0
            );
        }
        if self.is_multi() {
            return format!(
                "{} per iteration over {} points (median of {} batches each; worst spread {:.1}%)",
                fmt_ns(self.median_ns),
                self.points.len(),
                self.ns_per_iter.len().max(self.points.first().map(|p| p.ns_per_iter.len()).unwrap_or(0)),
                self.noise() * 100.0
            );
        }
        format!(
            "{} per iteration (median of {} batches × {} iterations; spread {:.1}%)",
            fmt_ns(self.median_ns),
            self.ns_per_iter.len(),
            self.iters_per_batch,
            self.noise() * 100.0
        )
    }
    /// The per-point table: id, size, time, spread (paired: candidate, yardstick, ratio).
    pub fn table(&self) -> String {
        if self.paired {
            let mut s = String::from("point        size      candidate      yardstick    ratio   spread\n");
            for p in &self.points {
                s.push_str(&format!(
                    "{:<5} {:>11} {:>14} {:>14} {:>8.4} {:>7.2}%\n",
                    p.id,
                    p.size.map(|z| z.to_string()).unwrap_or_else(|| "—".into()),
                    fmt_ns(p.median_ns),
                    fmt_ns(p.yard_median()),
                    p.ratio(),
                    p.noise() * 100.0
                ));
            }
            return self.with_quality(s);
        }
        let mut s = String::from("point        size      time/iter   spread\n");
        for p in &self.points {
            s.push_str(&format!(
                "{:<5} {:>11} {:>14} {:>7.1}%\n",
                p.id,
                p.size.map(|z| z.to_string()).unwrap_or_else(|| "—".into()),
                fmt_ns(p.median_ns),
                p.noise() * 100.0
            ));
        }
        self.with_quality(s)
    }
    /// The table with the quality column(s) appended, when the points report quality.
    fn with_quality(&self, table: String) -> String {
        let Some(q) = &self.quality else { return table };
        let f = |x: Option<f64>| x.map(|v| format!("{v:.4}")).unwrap_or_else(|| "—".into());
        let mut out = String::new();
        for (i, l) in table.lines().enumerate() {
            out.push_str(l);
            match i.checked_sub(1).and_then(|k| self.points.get(k)) {
                None if self.paired => out.push_str(&format!(" {:>12} {:>12}", q.metric, format!("yard {}", q.metric))),
                None => out.push_str(&format!(" {:>12}", q.metric)),
                Some(p) if self.paired => out.push_str(&format!(" {:>12} {:>12}", f(p.quality), f(p.yard_quality))),
                Some(p) => out.push_str(&format!(" {:>12}", f(p.quality))),
            }
            out.push('\n');
        }
        out
    }
    /// A paired measurement as two unpaired ones for the default rule (`optimize::judge`): the yardstick at its
    /// median time with no spread, the candidate as the yardstick's median times each round's ratio (its spread is
    /// the ratios'). Sizes: each side's own.
    pub fn paired_sides(&self) -> (Measurement, Measurement) {
        let side = |cand: bool| {
            let points: Vec<Point> = self
                .points
                .iter()
                .map(|p| {
                    let y = p.yard_median();
                    let ns: Vec<f64> = if cand { p.ratios.iter().map(|r| y * r).collect() } else { vec![y; p.ratios.len().max(1)] };
                    let (lo, med, hi) = min_med_max(&ns);
                    Point { id: p.id, min_ns: lo, max_ns: hi, median_ns: med, ns_per_iter: ns, iters_per_batch: p.iters_per_batch, size: if cand { p.size } else { p.yard_size }, hash: if cand { p.hash } else { p.yard_hash }, quality: if cand { p.quality } else { p.yard_quality }, ..Default::default() }
                })
                .collect();
            Measurement { median_ns: points.iter().map(|p| p.median_ns).sum(), min_ns: points.iter().map(|p| p.min_ns).sum(), max_ns: points.iter().map(|p| p.max_ns).sum(), iters_per_batch: self.iters_per_batch, total_secs: self.total_secs, ns_per_iter: Vec::new(), points, paired: false, quality: self.quality.clone(), unpinned: None, layout: None, bench_env: Vec::new() }
        };
        (side(false), side(true))
    }
    /// One side of a paired measurement in the unpaired form (its own times per round): what `optimize` keeps as the
    /// current timing. An unpaired measurement as it is.
    pub fn side(&self, yardstick: bool) -> Measurement {
        if !self.paired {
            return self.clone();
        }
        let points: Vec<Point> = self
            .points
            .iter()
            .map(|p| {
                let ns = if yardstick { p.yard_ns.clone() } else { p.ns_per_iter.clone() };
                let (lo, med, hi) = min_med_max(&ns);
                Point { id: p.id, median_ns: med, min_ns: lo, max_ns: hi, ns_per_iter: ns, iters_per_batch: p.iters_per_batch, size: if yardstick { p.yard_size } else { p.size }, hash: if yardstick { p.yard_hash } else { p.hash }, quality: if yardstick { p.yard_quality } else { p.quality }, ..Default::default() }
            })
            .collect();
        let single = points.len() == 1 && points[0].size.is_none();
        Measurement {
            median_ns: points.iter().map(|p| p.median_ns).sum(),
            min_ns: points.iter().map(|p| p.min_ns).sum(),
            max_ns: points.iter().map(|p| p.max_ns).sum(),
            iters_per_batch: self.iters_per_batch,
            total_secs: self.total_secs,
            ns_per_iter: if single { points[0].ns_per_iter.clone() } else { Vec::new() },
            points: if single { Vec::new() } else { points },
            paired: false,
            quality: self.quality.clone(),
            unpinned: None,
            layout: None,
            bench_env: Vec::new(),
        }
    }
}

/// Two measurements of the same code as one: per point, the samples of both (unpaired: the batches; paired: the
/// rounds, per machine type too), so that a re-measurement adds to the evidence instead of replacing it. Points in
/// one of them only are dropped; sizes, hashes and quality are the first's (`unstable_output` when they differ).
pub fn pool(a: &Measurement, b: &Measurement) -> Measurement {
    let cat = |x: &[f64], y: &[f64]| -> Vec<f64> { x.iter().chain(y).copied().collect() };
    let cat_types = |x: &BTreeMap<String, TypeRounds>, y: &BTreeMap<String, TypeRounds>| -> BTreeMap<String, TypeRounds> {
        let mut out = x.clone();
        for (t, r) in y {
            let e = out.entry(t.clone()).or_default();
            e.yard_ns.extend(&r.yard_ns);
            e.cand_ns.extend(&r.cand_ns);
        }
        out
    };
    let single = a.points.is_empty() && b.points.is_empty();
    let mut points = Vec::new();
    for p in &a.points {
        let Some(q) = b.points.iter().find(|q| q.id == p.id) else { continue };
        let ns = cat(&p.ns_per_iter, &q.ns_per_iter);
        let (lo, med, hi) = min_med_max(&ns);
        points.push(Point {
            id: p.id,
            median_ns: med,
            min_ns: lo,
            max_ns: hi,
            ns_per_iter: ns,
            yard_ns: cat(&p.yard_ns, &q.yard_ns),
            ratios: cat(&p.ratios, &q.ratios),
            types: cat_types(&p.types, &q.types),
            unpinned: cat_types(&p.unpinned, &q.unpinned),
            unstable_output: p.unstable_output || q.unstable_output || p.size != q.size || p.hash != q.hash || p.yard_size != q.yard_size || p.yard_hash != q.yard_hash,
            ..p.clone()
        });
    }
    let ns_per_iter = if single { cat(&a.ns_per_iter, &b.ns_per_iter) } else { Vec::new() };
    let (lo, med, hi) = if single { min_med_max(&ns_per_iter) } else { (points.iter().map(|p| p.min_ns).sum(), points.iter().map(|p| p.median_ns).sum(), points.iter().map(|p| p.max_ns).sum()) };
    Measurement { ns_per_iter, median_ns: med, min_ns: lo, max_ns: hi, total_secs: a.total_secs + b.total_secs, points, ..a.clone() }
}

pub fn fmt_ns(ns: f64) -> String {
    if ns >= 1e9 {
        format!("{:.3} s", ns / 1e9)
    } else if ns >= 1e6 {
        format!("{:.3} ms", ns / 1e6)
    } else if ns >= 1e3 {
        format!("{:.2} µs", ns / 1e3)
    } else {
        format!("{:.0} ns", ns)
    }
}

/// The workload's Rust path, e.g. `bench::workload`, and the crate's identifier.
pub fn workload_path(cfg: &Config) -> Result<(String, String), String> {
    let w = cfg.bench.clone().ok_or("no workload configured: set [package.metadata.djinn] bench = \"bench::workload\" (a `pub fn workload()` in the crate)")?;
    let krate = cfg.crate_name.replace('-', "_");
    Ok((krate, w.trim_start_matches("crate::").to_string()))
}

/// Source text of the module holding the workload, for the agent's prompt.
pub fn workload_source(cfg: &Config) -> Option<String> {
    let (_, w) = workload_path(cfg).ok()?;
    let module = w.rsplit_once("::").map(|(m, _)| m.to_string()).unwrap_or_default();
    let candidates = if module.is_empty() {
        vec![cfg.crate_dir.join("src").join("lib.rs")]
    } else {
        let rel = module.replace("::", "/");
        vec![cfg.crate_dir.join("src").join(format!("{rel}.rs")), cfg.crate_dir.join("src").join(&rel).join("mod.rs")]
    };
    candidates.into_iter().find_map(|p| fs::read_to_string(p).ok())
}

/// The workload module's code with its comments removed (string literals kept): what the features the runner
/// detects by text (`output_hash`, `quality`, DJINN_BENCH_METRICS) are looked for in, so that a mention in a
/// comment turns nothing on.
fn workload_code(cfg: &Config) -> Option<String> {
    workload_source(cfg).map(|s| strip_comments(&s))
}

/// Rust source without its `//` and (nested) `/* */` comments; string, raw string and character literals are kept
/// as they are (a `//` inside a string is not a comment).
pub fn strip_comments(src: &str) -> String {
    let c: Vec<char> = src.chars().collect();
    let mut out = String::with_capacity(src.len());
    let mut i = 0;
    while i < c.len() {
        let next = c.get(i + 1).copied();
        match c[i] {
            '/' if next == Some('/') => {
                while i < c.len() && c[i] != '\n' {
                    i += 1;
                }
            }
            '/' if next == Some('*') => {
                let mut depth = 0;
                while i < c.len() {
                    if c[i] == '/' && c.get(i + 1) == Some(&'*') {
                        depth += 1;
                        i += 2;
                    } else if c[i] == '*' && c.get(i + 1) == Some(&'/') {
                        depth -= 1;
                        i += 2;
                        if depth == 0 {
                            break;
                        }
                    } else {
                        i += 1;
                    }
                }
                out.push(' ');
            }
            // a raw string: r"...", r#"..."#, br"..."
            'r' if (next == Some('"') || next == Some('#')) && !c.get(i.wrapping_sub(1)).is_some_and(|p| p.is_alphanumeric() || *p == '_') => {
                let mut j = i + 1;
                let mut hashes = 0;
                while c.get(j) == Some(&'#') {
                    hashes += 1;
                    j += 1;
                }
                if c.get(j) != Some(&'"') {
                    out.push(c[i]);
                    i += 1;
                    continue;
                }
                j += 1;
                while j < c.len() && !(c[j] == '"' && (0..hashes).all(|k| c.get(j + 1 + k) == Some(&'#'))) {
                    j += 1;
                }
                let end = (j + 1 + hashes).min(c.len());
                out.extend(&c[i..end]);
                i = end;
            }
            '"' => {
                let mut j = i + 1;
                while j < c.len() && c[j] != '"' {
                    j += if c[j] == '\\' { 2 } else { 1 };
                }
                let end = (j + 1).min(c.len());
                out.extend(&c[i..end]);
                i = end;
            }
            // a character literal ('"', '\'', 'x'); a lifetime ('a) is copied as it is
            '\'' => {
                let end = if next == Some('\\') { c[i + 2..].iter().position(|&x| x == '\'').map(|p| i + 3 + p) } else if c.get(i + 2) == Some(&'\'') { Some(i + 3) } else { None };
                let end = end.unwrap_or(i + 1).min(c.len());
                out.extend(&c[i..end]);
                i = end;
            }
            ch => {
                out.push(ch);
                i += 1;
            }
        }
    }
    out
}

/// The path of the crate's `output_hash` when the workload's module defines `pub fn output_hash(id: usize) -> u64`
/// (found in its source text) and the workload has points; else `None`.
pub fn output_hash_fn(cfg: &Config) -> Option<String> {
    let (krate, w) = workload_path(cfg).ok()?;
    cfg.bench_points.as_ref().filter(|p| !p.is_empty())?;
    let src = workload_code(cfg)?;
    if !src.contains("pub fn output_hash(") {
        return None;
    }
    Some(match w.rsplit_once("::") {
        Some((m, _)) => format!("{krate}::{m}::output_hash"),
        None => format!("{krate}::output_hash"),
    })
}

/// Set in the environment of a runner run for its quality figures (`read_quality`): the workload prints
/// `djinn-metric POINT NAME VALUE [size BYTES]` lines (the generated runner does for `pub fn quality`).
pub const METRICS_ENV: &str = "DJINN_BENCH_METRICS";

/// The path of the crate's `quality` when the workload's module defines `pub fn quality(id: usize) -> f64` and the
/// workload has points; else `None`.
pub fn quality_fn(cfg: &Config) -> Option<String> {
    let (krate, w) = workload_path(cfg).ok()?;
    cfg.bench_points.as_ref().filter(|p| !p.is_empty())?;
    if !workload_code(cfg)?.contains("pub fn quality(") {
        return None;
    }
    Some(match w.rsplit_once("::") {
        Some((m, _)) => format!("{krate}::{m}::quality"),
        None => format!("{krate}::quality"),
    })
}

/// How the workload reports quality, if it does (it must have points): `quality_fn`, or `metric_lines` when its
/// module reads DJINN_BENCH_METRICS and prints `djinn-metric` lines itself.
pub fn quality_source(cfg: &Config) -> Option<&'static str> {
    if quality_fn(cfg).is_some() {
        return Some("quality_fn");
    }
    cfg.bench_points.as_ref().filter(|p| !p.is_empty())?;
    workload_code(cfg).filter(|s| s.contains(METRICS_ENV)).map(|_| "metric_lines")
}

/// `djinn-metric POINT NAME VALUE [size BYTES]` lines: per point (metric name, value, size). Other lines are skipped;
/// a point's first line wins.
pub fn parse_metric_lines(text: &str) -> BTreeMap<u64, (String, f64, Option<u64>)> {
    let mut m = BTreeMap::new();
    for l in text.lines() {
        let f: Vec<&str> = l.split_whitespace().collect();
        let (id, name, v, size) = match f[..] {
            ["djinn-metric", id, name, v] => (id, name, v, None),
            ["djinn-metric", id, name, v, "size", z] => (id, name, v, z.parse().ok()),
            _ => continue,
        };
        if let (Ok(id), Ok(v)) = (id.parse::<u64>(), v.parse::<f64>()) {
            if v.is_finite() {
                m.entry(id).or_insert((name.to_string(), v, size));
            }
        }
    }
    m
}

/// A runner's quality figures for `points`: one run here with DJINN_BENCH_METRICS set (one untimed call per point,
/// `jobs` at a time; its times are not used), its `djinn-metric` lines. Output in `dir/<tag>.out|err`.
pub fn read_quality(exe: &Path, points: &[u64], jobs: usize, dir: &Path, tag: &str) -> Result<BTreeMap<u64, (String, f64, Option<u64>)>, String> {
    let list = points.iter().map(|p| p.to_string()).collect::<Vec<_>>().join(",");
    let mut cmd = Command::new(exe);
    cmd.args(["0", "1", &jobs.max(1).to_string(), &list]).env(METRICS_ENV, "1");
    Ok(parse_metric_lines(&run_logged(cmd, dir, tag)?))
}

/// Attach `figures` to the points (`yard`: as the yardstick's). A figure whose size differs from the point's measured
/// size is dropped with a warning: quality is a function of the output, so the two runs disagree about the output.
fn attach_quality(points: &mut [Point], figures: &BTreeMap<u64, (String, f64, Option<u64>)>, yard: bool, log: &mut dyn FnMut(&str)) {
    for p in points.iter_mut() {
        let Some((_, q, z)) = figures.get(&p.id) else { continue };
        let size = if yard { p.yard_size } else { p.size };
        if let (Some(z), Some(s)) = (z, size) {
            if *z != s {
                log(&format!("warning: point {}: the quality run's output is {z} bytes, the measured one {s}: quality dropped", p.id));
                continue;
            }
        }
        if yard {
            p.yard_quality = Some(*q);
        } else {
            p.quality = Some(*q);
        }
    }
}

/// The metric's name from the figures (the first point's), `quality` without any.
fn metric_name(figures: &[&BTreeMap<u64, (String, f64, Option<u64>)>]) -> String {
    figures.iter().find_map(|f| f.values().next().map(|x| x.0.clone())).unwrap_or_else(|| "quality".into())
}

fn runner_dir(cfg: &Config) -> PathBuf {
    cfg.state_dir().join("bench")
}

/// The runner's `Cargo.toml`, depending on the crate at `crate_path`.
fn runner_manifest(cfg: &Config, crate_path: &Path) -> String {
    let mut dep_parts = vec![format!("path = \"{}\"", crate_path.display())];
    if cfg.no_default_features {
        dep_parts.push("default-features = false".into());
    }
    if !cfg.features_cli.is_empty() {
        let fs: Vec<String> = cfg
            .features_cli
            .iter()
            .flat_map(|s| s.split([',', ' ']))
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .map(|s| format!("\"{s}\""))
            .collect();
        if !fs.is_empty() {
            dep_parts.push(format!("features = [{}]", fs.join(", ")));
        }
    }
    format!(
        "[package]\nname = \"djinn-bench-runner\"\nversion = \"0.0.0\"\nedition = \"2021\"\n\n[dependencies]\n{} = {{ {} }}\n\n[profile.release]\n{}\n[workspace]\n",
        cfg.crate_name,
        dep_parts.join(", "),
        // the crate's own release profile, so the runner measures what `cargo build --release` ships
        cfg.release_profile.clone().unwrap_or_else(|| "opt-level = 3\ndebug = false\n".into())
    )
}

/// The runner's `main.rs`: arguments `<min_time> <batches> <jobs> [<point,point,...>]`; one JSON line out.
pub fn runner_main(cfg: &Config) -> Result<String, String> {
    let (krate, w) = workload_path(cfg)?;
    // a plain `workload()` is one point (id 0) returning no size; with points
    // the workload takes the point and returns a size
    let (points, call) = match &cfg.bench_points {
        // the workload through an opaque function pointer (`black_box`): never inlined into the timing loop, so nothing of
        // it is specialised on the point or merged across iterations
        Some(ps) if !ps.is_empty() => (ps.iter().map(|p| p.to_string()).collect::<Vec<_>>().join(", "), format!("Some((black_box({krate}::{w} as fn(_) -> _))(id as usize) as u64)")),
        _ => ("0".to_string(), format!("{{ (black_box({krate}::{w} as fn() -> _))(); None }}")),
    };
    let hash = match output_hash_fn(cfg) {
        Some(h) => format!("Some({h}(id as usize))"),
        None => "None".to_string(),
    };
    let quality = match quality_fn(cfg) {
        Some(q) => format!("Some({q}(id as usize) as f64)"),
        None => "None".to_string(),
    };
    Ok(format!(
        r#"// generated by `cargo djinn bench`; times {krate}::{w} at the points [{points}],
// `jobs` points at a time (each on its own thread)
use std::hint::black_box;
use std::sync::{{Arc, Mutex}};
use std::time::Instant;

// the point id is opaque too (black_box): the optimizer cannot treat repeated calls as one call with a known argument
// and hoist or fold them out of the timing loop; the result is black_boxed as before. Output BUFFERS are the workload's
// own (the crate's bench code must black_box what it builds before dropping it: the runner only sees the returned size)
fn run(id: u64) -> Option<u64> {{
    let id = black_box(id);
    black_box({call})
}}

#[allow(unused_variables)]
fn output_hash(id: u64) -> Option<u64> {{
    {hash}
}}

#[allow(unused_variables)]
fn quality(id: u64) -> Option<f64> {{
    {quality}
}}

// under {metrics_env}: one untimed call per point, for the quality figures (the workload's own
// `djinn-metric` lines, or `quality`'s); the times reported are zero
fn metrics(id: u64) -> (u64, Vec<f64>, Option<u64>, Option<u64>) {{
    let size = run(id);
    if let Some(q) = quality(id) {{
        match size {{
            Some(z) => println!("djinn-metric {{id}} quality {{q}} size {{z}}"),
            None => println!("djinn-metric {{id}} quality {{q}}"),
        }}
    }}
    (1, vec![0.0], size, None)
}}

fn measure(id: u64, per_batch: f64, batches: usize) -> (u64, Vec<f64>, Option<u64>, Option<u64>) {{
    let size = run(id);
    let hash = output_hash(id);
    // calibrate: double until one batch takes at least per_batch seconds
    let mut iters: u64 = 1;
    loop {{
        let t = Instant::now();
        for _ in 0..iters {{
            run(id);
        }}
        let el = t.elapsed().as_secs_f64();
        if el >= per_batch || iters >= 1u64 << 40 {{
            break;
        }}
        let factor = if el > 0.0 {{ (per_batch / el * 1.2).ceil() as u64 }} else {{ 10 }};
        iters = iters.saturating_mul(factor.max(2));
    }}
    let mut ns = Vec::new();
    for _ in 0..batches {{
        let t = Instant::now();
        for _ in 0..iters {{
            run(id);
        }}
        ns.push(t.elapsed().as_nanos() as f64 / iters as f64);
    }}
    (iters, ns, size, hash)
}}

fn main() {{
    let args: Vec<String> = std::env::args().collect();
    let min_secs: f64 = args.get(1).and_then(|s| s.parse().ok()).unwrap_or(5.0);
    let batches: usize = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(5);
    let jobs: usize = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(1).max(1);
    let per_batch = min_secs / batches as f64;
    let mut points: Vec<u64> = vec![{points}];
    // an optional fourth argument: only these points
    if let Some(only) = args.get(4) {{
        let only: Vec<u64> = only.split(',').filter_map(|s| s.trim().parse().ok()).collect();
        points.retain(|p| only.contains(p));
    }}
    let metrics_mode = std::env::var_os("{metrics_env}").is_some();
    let start = Instant::now();
    let queue = Arc::new(Mutex::new(points.clone()));
    let results = Arc::new(Mutex::new(Vec::new()));
    let mut handles = Vec::new();
    for _ in 0..jobs.min(points.len()) {{
        let queue = queue.clone();
        let results = results.clone();
        handles.push(std::thread::spawn(move || loop {{
            let id = {{ let mut q = queue.lock().unwrap(); if q.is_empty() {{ return; }} q.remove(0) }};
            let (iters, ns, size, hash) = if metrics_mode {{ metrics(id) }} else {{ measure(id, per_batch, batches) }};
            results.lock().unwrap().push((id, iters, ns, size, hash));
        }}));
    }}
    for h in handles {{
        h.join().unwrap();
    }}
    let total = start.elapsed().as_secs_f64();
    let mut results = results.lock().unwrap().clone();
    results.sort_by_key(|r| r.0);
    let items: Vec<String> = results
        .iter()
        .map(|(id, iters, ns, size, hash)| {{
            let list: Vec<String> = ns.iter().map(|x| format!("{{x}}")).collect();
            format!("{{{{\"id\":{{id}},\"iters\":{{iters}},\"ns_per_iter\":[{{}}],\"size\":{{}},\"hash\":{{}}}}}}", list.join(","), size.map(|z| z.to_string()).unwrap_or("null".into()), hash.map(|h| format!("\"{{h:016x}}\"")).unwrap_or("null".into()))
        }})
        .collect();
    println!("{{{{\"points\":[{{}}],\"total_secs\":{{total}}}}}}", items.join(","));
}}
"#,
        metrics_env = METRICS_ENV
    ))
}

fn write_if_changed(p: &Path, text: &str) -> Result<(), String> {
    if fs::read_to_string(p).ok().as_deref() != Some(text) {
        fs::write(p, text).map_err(|e| format!("{}: {e}", p.display()))?;
    }
    Ok(())
}

/// Write the runner crate in `dir`, depending on the crate at `crate_path`.
fn write_runner(cfg: &Config, dir: &Path, crate_path: &Path) -> Result<(), String> {
    fs::create_dir_all(dir.join("src")).map_err(|e| e.to_string())?;
    write_if_changed(&dir.join("Cargo.toml"), &runner_manifest(cfg, crate_path))?;
    write_if_changed(&dir.join("src").join("main.rs"), &runner_main(cfg)?)
}

/// `cargo build --release` of a runner crate; extra RUSTFLAGS appended to the environment's.
fn cargo_build_release(dir: &Path, extra_flags: &[String]) -> Result<(), String> {
    cargo_build_release_env(dir, extra_flags, &[])
}

/// `cargo_build_release` with more environment for the build (the link kit's directory).
fn cargo_build_release_env(dir: &Path, extra_flags: &[String], env: &[(&str, &Path)]) -> Result<(), String> {
    let mut cmd = Command::new("cargo");
    // the runner is looked for under `dir/target`, whatever CARGO_TARGET_DIR says
    cmd.args(["build", "--release", "--quiet", "--target-dir"]).arg(dir.join("target")).current_dir(dir).env_remove("CARGO_TARGET_DIR");
    for (k, v) in env {
        cmd.env(k, v);
    }
    if !extra_flags.is_empty() {
        let mut flags: Vec<String> = std::env::var("RUSTFLAGS").ok().filter(|s| !s.trim().is_empty()).into_iter().collect();
        flags.extend(extra_flags.iter().cloned());
        cmd.env("RUSTFLAGS", flags.join(" "));
    }
    let out = cmd.output().map_err(|e| format!("cargo: {e}"))?;
    if !out.status.success() {
        let text = String::from_utf8_lossy(&out.stderr);
        let tail: Vec<&str> = text.lines().rev().take(30).collect::<Vec<_>>().into_iter().rev().collect();
        return Err(format!("bench runner failed to build:\n{}", tail.join("\n")));
    }
    Ok(())
}

static WRAPPER: std::sync::OnceLock<Vec<String>> = std::sync::OnceLock::new();

/// `--bench-wrapper`: the bench backend for this process (overrides DJINN_BENCH_WRAPPER; empty: run here).
pub fn set_wrapper(argv: Vec<String>) {
    let _ = WRAPPER.set(argv);
}

/// The command the runners are run under (`--bench-wrapper`, else DJINN_BENCH_WRAPPER); `None`: directly.
pub fn wrapper() -> Option<Vec<String>> {
    let w = match WRAPPER.get() {
        Some(w) => w.clone(),
        None => std::env::var("DJINN_BENCH_WRAPPER").ok().map(|v| crate::agent::shell_words(&v)).unwrap_or_default(),
    };
    (!w.is_empty()).then_some(w)
}

/// The start of `measure`'s error when the runner ran past DJINN_BENCH_TIMEOUT.
pub const TIMED_OUT: &str = "the benchmark ran past its time limit";

/// DJINN_BENCH_TIMEOUT: the longest a workload run may take, in seconds.
pub fn timeout() -> Option<f64> {
    std::env::var("DJINN_BENCH_TIMEOUT").ok().and_then(|v| v.parse().ok()).filter(|v: &f64| *v > 0.0)
}

/// Run `cmd` with its output in `dir/<tag>.out|err`, under DJINN_BENCH_TIMEOUT; the stdout text.
fn run_logged(mut cmd: Command, dir: &Path, tag: &str) -> Result<String, String> {
    fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let (stdout, stderr) = (dir.join(format!("{tag}.out")), dir.join(format!("{tag}.err")));
    let mut child = cmd
        .stdout(fs::File::create(&stdout).map_err(|e| e.to_string())?)
        .stderr(fs::File::create(&stderr).map_err(|e| e.to_string())?)
        .spawn()
        .map_err(|e| format!("runner: {e}"))?;
    let limit = timeout();
    let start = std::time::Instant::now();
    let status = loop {
        if let Some(st) = child.try_wait().map_err(|e| format!("runner: {e}"))? {
            break st;
        }
        if limit.is_some_and(|l| start.elapsed().as_secs_f64() > l) {
            let _ = child.kill();
            let _ = child.wait();
            return Err(format!("{TIMED_OUT} ({:.0} s, DJINN_BENCH_TIMEOUT): the runner was stopped", limit.unwrap()));
        }
        std::thread::sleep(std::time::Duration::from_millis(50));
    };
    if !status.success() {
        return Err(format!("the workload runner failed: {}", fs::read_to_string(&stderr).unwrap_or_default()));
    }
    fs::read_to_string(&stdout).map_err(|e| format!("runner output: {e}"))
}

/// The last non-empty line of a command's output, as JSON (the workload may print too).
fn last_json(text: &str) -> Result<serde_json::Value, String> {
    let last = text.lines().rev().find(|l| !l.trim().is_empty()).unwrap_or("");
    serde_json::from_str(last.trim()).map_err(|e| format!("runner output: {e}: {}", text.chars().take(2000).collect::<String>()))
}

/// One point of a runner's report.
#[derive(Clone, Debug, PartialEq)]
pub struct RunnerPoint {
    pub id: u64,
    pub iters: u64,
    pub ns: Vec<f64>,
    pub size: Option<u64>,
    pub hash: Option<u64>,
}

fn parse_runner(json: &serde_json::Value) -> Result<(Vec<RunnerPoint>, f64), String> {
    let mut points = Vec::new();
    for pj in json["points"].as_array().into_iter().flatten() {
        let ns: Vec<f64> = pj["ns_per_iter"].as_array().into_iter().flatten().filter_map(|v| v.as_f64()).collect();
        if ns.is_empty() {
            return Err("runner produced no timings".into());
        }
        points.push(RunnerPoint { id: pj["id"].as_u64().unwrap_or(0), iters: pj["iters"].as_u64().unwrap_or(0), ns, size: pj["size"].as_u64(), hash: parse_hash(&pj["hash"]) });
    }
    if points.is_empty() {
        return Err("runner produced no timings".into());
    }
    Ok((points, json["total_secs"].as_f64().unwrap_or(0.0)))
}

/// `QualityInfo::how` for the figures this process measured.
pub const QUALITY_HOW: &str = "each runner run once more on this machine with DJINN_BENCH_METRICS=1: one untimed call per point";

/// Build the runner in release mode and run it: `jobs` points at a time.
pub fn measure(cfg: &Config, min_time: f64, batches: usize, jobs: usize, log: &mut dyn FnMut(&str)) -> Result<Measurement, String> {
    measure_points(cfg, min_time, batches, jobs, None, log)
}

/// `measure` at only some of the crate's points (`bench --points`): the runner's fourth argument, so a bench
/// wrapper receives the list after `<jobs>`.
pub fn measure_points(cfg: &Config, min_time: f64, batches: usize, jobs: usize, only: Option<&[u64]>, log: &mut dyn FnMut(&str)) -> Result<Measurement, String> {
    // no batches would make a batch infinitely long (the runner calibrates to
    // min_time / batches)
    let batches = batches.max(1);
    let dir = runner_dir(cfg);
    write_runner(cfg, &dir, &cfg.crate_dir)?;
    log("== bench: building the workload runner (release)");
    cargo_build_release(&dir, &[])?;
    let npoints = only.map(|o| o.len()).or(cfg.bench_points.as_ref().map(|p| p.len())).unwrap_or(1);
    log(&format!(
        "== bench: running the workload for at least {min_time} s ({batches} batches){}",
        if npoints > 1 { format!(" at each of {npoints} points, {} at a time", jobs.min(npoints)) } else { String::new() }
    ));
    let exe = dir.join("target").join("release").join("djinn-bench-runner");
    let mut cmd = match wrapper() {
        Some(w) => {
            log(&format!("== bench: through the bench wrapper `{}`", w.join(" ")));
            let mut c = Command::new(&w[0]);
            c.args(&w[1..]).arg(&exe);
            c
        }
        None => Command::new(&exe),
    };
    cmd.arg(format!("{min_time}")).arg(format!("{batches}")).arg(format!("{jobs}"));
    if let Some(o) = only {
        cmd.arg(o.iter().map(|p| p.to_string()).collect::<Vec<_>>().join(","));
    }
    let text = run_logged(cmd, &dir, "runner")?;
    let (raw, total) = parse_runner(&last_json(&text)?)?;
    let mut points: Vec<Point> = raw
        .into_iter()
        .map(|r| {
            let mut sorted = r.ns.clone();
            sorted.sort_by(|a, b| a.total_cmp(b));
            Point { id: r.id, median_ns: sorted[sorted.len() / 2], min_ns: sorted[0], max_ns: sorted[sorted.len() - 1], iters_per_batch: r.iters, size: r.size, hash: r.hash, ns_per_iter: r.ns, ..Default::default() }
        })
        .collect();
    let quality = match quality_source(cfg) {
        Some(source) => {
            log("== bench: the quality figures (one untimed call per point, here)");
            let ids: Vec<u64> = points.iter().map(|p| p.id).collect();
            let f = read_quality(&exe, &ids, jobs, &dir, "metrics")?;
            attach_quality(&mut points, &f, false, log);
            Some(QualityInfo { metric: metric_name(&[&f]), source: source.into(), how: QUALITY_HOW.into() })
        }
        None => None,
    };
    let single = points.len() == 1 && points[0].size.is_none();
    let m = Measurement {
        quality,
        unpinned: None,
        median_ns: points.iter().map(|p| p.median_ns).sum(),
        min_ns: points.iter().map(|p| p.min_ns).sum(),
        max_ns: points.iter().map(|p| p.max_ns).sum(),
        iters_per_batch: points[0].iters_per_batch,
        total_secs: total,
        ns_per_iter: if single { points[0].ns_per_iter.clone() } else { Vec::new() },
        points: if single { Vec::new() } else { points },
        paired: false,
        layout: None,
        bench_env: Vec::new(),
    };
    log(&format!("== bench: {}", m.line()));
    if m.is_multi() {
        for l in m.table().lines() {
            log(&format!("   {l}"));
        }
    }
    Ok(m)
}

// ------------------------------------------------------------------ paired

/// What a paired measurement runs: the wrapper contract's input (`--djinn-paired-job <file>`) and
/// `cargo djinn paired-job`'s.
#[derive(Serialize, Deserialize, Clone, Debug, PartialEq)]
pub struct PairedJob {
    /// `abba/1`: per point and round, yardstick, candidate, candidate, yardstick; each side's time the faster of its two
    pub protocol: String,
    /// the two runners: self-contained release executables taking `<min_time> <batches> <jobs> <point>`
    pub yardstick: PathBuf,
    pub candidate: PathBuf,
    /// seconds per run, split into `batches` batches
    pub min_time: f64,
    pub batches: usize,
    pub rounds: usize,
    /// points measured at once, each on its own pinned physical core
    pub jobs: usize,
    pub points: Vec<u64>,
    /// optional: points also run unpinned, after the pinned rounds (a wrapper that does not run them reports none)
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub unpinned: Option<UnpinnedJob>,
}

pub const PAIRED_PROTOCOL: &str = "abba/1";

/// One point of a paired result: the wrapper contract's output.
#[derive(Serialize, Deserialize, Clone, Debug, Default, PartialEq)]
pub struct PairedPoint {
    pub id: u64,
    /// per round (one machine type); may be empty when `types` holds the rounds
    #[serde(default, deserialize_with = "crate::stats::nf::vec")]
    pub yard_ns: Vec<f64>,
    #[serde(default, deserialize_with = "crate::stats::nf::vec")]
    pub cand_ns: Vec<f64>,
    /// per machine type, when the backend measured on several
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub types: BTreeMap<String, TypeRounds>,
    #[serde(default)]
    pub size: Option<u64>,
    #[serde(default)]
    pub yard_size: Option<u64>,
    #[serde(default, with = "hex_opt", skip_serializing_if = "Option::is_none")]
    pub hash: Option<u64>,
    #[serde(default, with = "hex_opt", skip_serializing_if = "Option::is_none")]
    pub yard_hash: Option<u64>,
    #[serde(default)]
    pub iters: u64,
    /// optional: the outputs' quality, when the wrapper measured it (else it is measured here)
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub quality: Option<f64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub yard_quality: Option<f64>,
    /// the job's unpinned points: the unpinned rounds per machine type
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub unpinned: BTreeMap<String, TypeRounds>,
    /// optional: a runner reported different sizes or hashes for this point across its runs (either side); `size`,
    /// `hash` and their yardstick counterparts are then the first round's
    #[serde(default, skip_serializing_if = "is_false")]
    pub unstable_output: bool,
    /// optional: the wrapper's per-point mechanical checks (allocations, address space), passed on as given
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub checks: Option<serde_json::Value>,
}

#[derive(Serialize, Deserialize, Clone, Debug, Default, PartialEq)]
pub struct PairedResult {
    pub points: Vec<PairedPoint>,
    /// optional: the environment the wrapper gave the runs beyond PATH and LANG
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub env: Vec<String>,
}

/// One CPU per physical core this process may run on (SMT siblings skipped).
pub fn physical_cores() -> Vec<usize> {
    let allowed: Vec<usize> = fs::read_to_string("/proc/self/status")
        .ok()
        .and_then(|s| s.lines().find(|l| l.starts_with("Cpus_allowed_list:")).map(|l| parse_cpu_list(l.split(':').nth(1).unwrap_or("").trim())))
        .unwrap_or_default();
    let allowed = if allowed.is_empty() { (0..std::thread::available_parallelism().map(|n| n.get()).unwrap_or(1)).collect() } else { allowed };
    let mut seen: Vec<Vec<usize>> = Vec::new();
    let mut cores = Vec::new();
    for &c in &allowed {
        if seen.iter().any(|g| g.contains(&c)) {
            continue;
        }
        seen.push(fs::read_to_string(format!("/sys/devices/system/cpu/cpu{c}/topology/thread_siblings_list")).map(|s| parse_cpu_list(s.trim())).unwrap_or_else(|_| vec![c]));
        cores.push(c);
    }
    cores
}

pub fn parse_cpu_list(s: &str) -> Vec<usize> {
    let mut v = Vec::new();
    for part in s.split(',') {
        let part = part.trim();
        if let Some((a, b)) = part.split_once('-') {
            if let (Ok(a), Ok(b)) = (a.parse::<usize>(), b.parse::<usize>()) {
                v.extend(a..=b);
            }
        } else if let Ok(x) = part.parse::<usize>() {
            v.push(x);
        }
    }
    v
}

fn have_taskset() -> bool {
    Command::new("taskset").arg("-V").output().map(|o| o.status.success()).unwrap_or(false)
}

/// A paired job's worker stopped because another one failed.
const CANCELLED: &str = "cancelled: another point of the paired job failed";

/// Run a paired job here (`abba/1`): per point, on its own pinned core, `rounds` rounds of y c c y. Output files go
/// to `dir`.
pub fn run_paired_job(job: &PairedJob, dir: &Path, log: &mut dyn FnMut(&str)) -> Result<PairedResult, String> {
    if job.protocol != PAIRED_PROTOCOL {
        return Err(format!("unknown paired protocol `{}` (this cargo-djinn runs `{PAIRED_PROTOCOL}`)", job.protocol));
    }
    for exe in [&job.yardstick, &job.candidate] {
        if !exe.is_file() {
            return Err(format!("runner {} does not exist", exe.display()));
        }
    }
    if job.points.is_empty() {
        return Err("a paired job without points".into());
    }
    let cores = physical_cores();
    let pin = have_taskset();
    let workers = job.jobs.max(1).min(cores.len().max(1)).min(job.points.len());
    log(&format!(
        "== bench: {} point(s) against the yardstick, {workers} at a time{}: {} round(s) of ABBA, {} s / {} batch(es) per run",
        job.points.len(),
        if pin { format!(" on pinned CPUs {:?}", &cores[..workers.min(cores.len())]) } else { " (taskset not found: unpinned)".into() },
        job.rounds.max(1),
        job.min_time,
        job.batches.max(1)
    ));
    let queue = std::sync::Arc::new(std::sync::Mutex::new(job.points.clone()));
    // set by the first worker that fails: the queue hands out no more points and the others stop after their
    // current run, so a failed point does not leave the rest of the job running
    let cancel = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
    let mut handles = Vec::new();
    for w in 0..workers {
        let (queue, job, dir, cancel) = (queue.clone(), job.clone(), dir.to_path_buf(), cancel.clone());
        let cpu = if pin { cores.get(w).copied() } else { None };
        handles.push(std::thread::spawn(move || -> Result<Vec<PairedPoint>, String> {
            let cancelled = || cancel.load(std::sync::atomic::Ordering::SeqCst);
            let mut out = Vec::new();
            let r = (|| -> Result<(), String> {
                loop {
                    if cancelled() {
                        return Ok(());
                    }
                    let Some(id) = ({ let mut q = queue.lock().unwrap_or_else(|e| e.into_inner()); if q.is_empty() { None } else { Some(q.remove(0)) } }) else { return Ok(()) };
                    let one = |exe: &Path, tag: &str| -> Result<RunnerPoint, String> {
                        if cancelled() {
                            return Err(CANCELLED.into());
                        }
                        let mut cmd = match cpu {
                            Some(c) => {
                                let mut t = Command::new("taskset");
                                t.arg("-c").arg(c.to_string()).arg(exe);
                                t
                            }
                            None => Command::new(exe),
                        };
                        cmd.arg(format!("{}", job.min_time)).arg(format!("{}", job.batches.max(1))).arg("1").arg(id.to_string());
                        let text = run_logged(cmd, &dir, tag)?;
                        let (pts, _) = parse_runner(&last_json(&text)?)?;
                        pts.into_iter().find(|p| p.id == id).ok_or_else(|| format!("the runner did not measure point {id}"))
                    };
                    let (yt, ct) = (format!("paired-{id}-y"), format!("paired-{id}-c"));
                    let mut p = PairedPoint { id, ..Default::default() };
                    // every run's output (size, hash) per side: a side whose runs disagree is reported
                    let (mut yo, mut co): (Vec<(Option<u64>, Option<u64>)>, Vec<(Option<u64>, Option<u64>)>) = (Vec::new(), Vec::new());
                    for _ in 0..job.rounds.max(1) {
                        let y1 = one(&job.yardstick, &yt)?;
                        let c1 = one(&job.candidate, &ct)?;
                        let c2 = one(&job.candidate, &ct)?;
                        let y2 = one(&job.yardstick, &yt)?;
                        p.cand_ns.push(median(&c1.ns).min(median(&c2.ns)));
                        p.yard_ns.push(median(&y1.ns).min(median(&y2.ns)));
                        if yo.is_empty() {
                            (p.size, p.yard_size, p.hash, p.yard_hash, p.iters) = (c1.size, y1.size, c1.hash, y1.hash, c1.iters);
                        }
                        yo.extend([(y1.size, y1.hash), (y2.size, y2.hash)]);
                        co.extend([(c1.size, c1.hash), (c2.size, c2.hash)]);
                    }
                    let varies = |o: &[(Option<u64>, Option<u64>)]| o.windows(2).any(|w| w[0] != w[1]);
                    for (side, o) in [("yardstick", &yo), ("candidate", &co)] {
                        if varies(o) {
                            let mut seen: Vec<String> = o.iter().map(|(z, h)| format!("{}/{}", z.map(|z| z.to_string()).unwrap_or("-".into()), h.map(|h| format!("{h:016x}")).unwrap_or("-".into()))).collect();
                            seen.dedup();
                            eprintln!("warning: point {id}: the {side}'s output varies across its runs (size/hash: {}); the first run's is reported", seen.join(", "));
                            p.unstable_output = true;
                        }
                    }
                    out.push(p);
                }
            })();
            match r {
                Ok(()) => Ok(out),
                Err(e) => {
                    cancel.store(true, std::sync::atomic::Ordering::SeqCst);
                    Err(e)
                }
            }
        }));
    }
    // every worker is joined before returning, whatever happened; the first real error wins (a worker that stopped
    // because another failed reports `CANCELLED`)
    let mut points: Vec<PairedPoint> = Vec::new();
    let mut first_err: Option<String> = None;
    for h in handles {
        match h.join() {
            Ok(Ok(ps)) => points.extend(ps),
            Ok(Err(e)) => {
                if first_err.as_deref().map_or(true, |f| f == CANCELLED) {
                    first_err = Some(e);
                }
            }
            Err(_) => {
                cancel.store(true, std::sync::atomic::Ordering::SeqCst);
                if first_err.as_deref().map_or(true, |f| f == CANCELLED) {
                    first_err = Some("a measurement thread panicked".into());
                }
            }
        }
    }
    if let Some(e) = first_err {
        return Err(e);
    }
    points.sort_by_key(|p| p.id);
    if let Some(u) = &job.unpinned {
        run_unpinned(job, u, &mut points, dir, log)?;
    }
    Ok(PairedResult { points, env: Vec::new() })
}

/// The job's unpinned points, after the pinned rounds, one point at a time with no CPU pinning: `warmup` rounds
/// dropped, then `rounds` rounds of y c c y (each side's time the faster of its two runs), as machine type `local`.
fn run_unpinned(job: &PairedJob, u: &UnpinnedJob, points: &mut [PairedPoint], dir: &Path, log: &mut dyn FnMut(&str)) -> Result<(), String> {
    let ids: Vec<u64> = u.points.iter().copied().filter(|id| points.iter().any(|p| p.id == *id)).collect();
    if ids.len() < u.points.len() {
        log(&format!("warning: unpinned points not in the job are skipped: {:?}", u.points.iter().filter(|id| !ids.contains(id)).collect::<Vec<_>>()));
    }
    if ids.is_empty() {
        return Ok(());
    }
    log(&format!("== bench: point(s) {ids:?} unpinned: {} warm-up round(s), then {} round(s) of ABBA", u.warmup, u.rounds.max(1)));
    for id in ids {
        let one = |exe: &Path, tag: &str| -> Result<f64, String> {
            let mut cmd = Command::new(exe);
            cmd.arg(format!("{}", job.min_time)).arg(format!("{}", job.batches.max(1))).arg("1").arg(id.to_string());
            let text = run_logged(cmd, dir, tag)?;
            let (pts, _) = parse_runner(&last_json(&text)?)?;
            pts.into_iter().find(|p| p.id == id).map(|p| median(&p.ns)).ok_or_else(|| format!("the runner did not measure point {id}"))
        };
        let (yt, ct) = (format!("unpinned-{id}-y"), format!("unpinned-{id}-c"));
        let mut tr = TypeRounds::default();
        for r in 0..u.warmup + u.rounds.max(1) {
            let y1 = one(&job.yardstick, &yt)?;
            let c1 = one(&job.candidate, &ct)?;
            let c2 = one(&job.candidate, &ct)?;
            let y2 = one(&job.yardstick, &yt)?;
            if r >= u.warmup {
                tr.cand_ns.push(c1.min(c2));
                tr.yard_ns.push(y1.min(y2));
            }
        }
        if let Some(p) = points.iter_mut().find(|p| p.id == id) {
            p.unpinned.insert("local".into(), tr);
        }
    }
    Ok(())
}

/// A paired result as a measurement: per point the candidate's rounds, the yardstick's, the ratios (over every
/// machine type), sizes and hashes.
pub fn paired_measurement(r: &PairedResult, total_secs: f64) -> Result<Measurement, String> {
    let mut points = Vec::new();
    for pp in &r.points {
        let mut yard = pp.yard_ns.clone();
        let mut cand = pp.cand_ns.clone();
        if yard.len() != cand.len() {
            return Err(format!("point {}: {} yardstick and {} candidate rounds", pp.id, yard.len(), cand.len()));
        }
        let mut ratios = TypeRounds { yard_ns: yard.clone(), cand_ns: cand.clone() }.ratios();
        for (t, tr) in &pp.types {
            if tr.yard_ns.len() != tr.cand_ns.len() {
                return Err(format!("point {} type {t}: {} yardstick and {} candidate rounds", pp.id, tr.yard_ns.len(), tr.cand_ns.len()));
            }
            ratios.extend(tr.ratios());
            if pp.yard_ns.is_empty() {
                yard.extend(&tr.yard_ns);
                cand.extend(&tr.cand_ns);
            }
        }
        if ratios.is_empty() {
            return Err(format!("point {} has no paired rounds", pp.id));
        }
        let (lo, med, hi) = min_med_max(&cand);
        points.push(Point {
            id: pp.id,
            median_ns: med,
            min_ns: lo,
            max_ns: hi,
            iters_per_batch: pp.iters,
            size: pp.size,
            hash: pp.hash,
            ns_per_iter: cand,
            yard_ns: yard,
            ratios,
            yard_size: pp.yard_size,
            yard_hash: pp.yard_hash,
            types: pp.types.clone(),
            quality: pp.quality,
            yard_quality: pp.yard_quality,
            unpinned: pp.unpinned.clone(),
            unstable_output: pp.unstable_output,
            checks: pp.checks.clone(),
        });
    }
    if points.is_empty() {
        return Err("the paired measurement has no points".into());
    }
    Ok(Measurement {
        ns_per_iter: Vec::new(),
        median_ns: points.iter().map(|p| p.median_ns).sum(),
        min_ns: points.iter().map(|p| p.min_ns).sum(),
        max_ns: points.iter().map(|p| p.max_ns).sum(),
        iters_per_batch: points[0].iters_per_batch,
        total_secs,
        points,
        paired: true,
        quality: None,
        unpinned: None,
        layout: None,
        bench_env: r.env.clone(),
    })
}

fn copy_tree(src: &Path, dst: &Path) -> Result<(), String> {
    if src.is_dir() {
        fs::create_dir_all(dst).map_err(|e| format!("{}: {e}", dst.display()))?;
        for e in fs::read_dir(src).map_err(|e| format!("{}: {e}", src.display()))?.flatten() {
            let name = e.file_name();
            if name == "target" || name == ".lake" || name == ".djinnscratch" {
                continue;
            }
            copy_tree(&e.path(), &dst.join(name))?;
        }
    } else {
        if let Some(p) = dst.parent() {
            fs::create_dir_all(p).map_err(|e| e.to_string())?;
        }
        fs::copy(src, dst).map_err(|e| format!("{}: {e}", src.display()))?;
    }
    Ok(())
}

/// FNV-1a over the relative names and contents of every file under `p` (a single file alone), 16 hex digits.
pub fn tree_hash(p: &Path) -> String {
    fn walk(p: &Path, out: &mut Vec<PathBuf>) {
        if p.is_dir() {
            let mut es: Vec<PathBuf> = fs::read_dir(p).into_iter().flatten().flatten().map(|e| e.path()).collect();
            es.sort();
            for e in es {
                walk(&e, out);
            }
        } else if p.exists() {
            out.push(p.to_path_buf());
        }
    }
    let mut files = Vec::new();
    walk(p, &mut files);
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    let mut feed = |b: &[u8]| {
        for &x in b {
            h ^= x as u64;
            h = h.wrapping_mul(0x0000_0100_0000_01b3);
        }
    };
    for f in &files {
        feed(f.strip_prefix(p).unwrap_or(f).to_string_lossy().as_bytes());
        feed(&[0]);
        if let Ok(b) = fs::read(f) {
            feed(&b);
        }
        feed(&[0]);
    }
    format!("{h:016x}")
}

/// Make `dst` a copy of `src` only when their contents differ, so that cargo's fingerprints survive a no-op sync.
fn sync_if_changed(src: &Path, dst: &Path) -> Result<(), String> {
    if dst.exists() && tree_hash(src) == tree_hash(dst) {
        return Ok(());
    }
    if dst.is_dir() {
        fs::remove_dir_all(dst).map_err(|e| format!("{}: {e}", dst.display()))?;
    } else if dst.exists() {
        fs::remove_file(dst).map_err(|e| format!("{}: {e}", dst.display()))?;
    }
    if src.exists() {
        copy_tree(src, dst)?;
    }
    Ok(())
}

/// The build slot: every paired runner of the crate is built from `<slot>/crate` + `<slot>/runner`, whichever
/// solution it holds, so that the same code gives the same binary (a path dependency's location goes into its
/// symbols and shifts the layout; the paths are remapped too).
fn slot_dir(cfg: &Config) -> PathBuf {
    cfg.state_dir().join("bench").join("slot")
}

/// Is `rel` (relative to the crate) left out of the build slot's copy (and of the yardstick key's hash of it)? The
/// build output and state (`target/` and `.djinnscratch/` at the top, `.git/`, `.lake/` and `node_modules/` at any
/// depth), the manifest (the jail's is written instead), `bench-data` (linked, not copied) and the solution (the
/// runner's own is put there). Everything else, `build.rs` and files read by `include_bytes!` / `include_str!`
/// outside `src/` among them, is what the crate builds from, as the unpaired runner (built in place) sees it.
/// Also left out: hand backups beside the sources (`bench.rs.before-...`, never compiled) and, unless this is the
/// held-out build (`bench --heldout`), the crate's `heldout_paths`: the slot lies in the crate's state directory,
/// which an optimize jail can reach.
pub(crate) fn slot_skip(cfg: &Config, rel: &Path) -> bool {
    let name = rel.file_name().map(|n| n.to_string_lossy().into_owned()).unwrap_or_default();
    let top = rel.components().count() == 1;
    let backup = rel.starts_with("src") && (name.contains(".before-") || name.ends_with(".bak") || name.ends_with(".orig") || name.ends_with('~'));
    let heldout_build = cfg.bench.is_some() && cfg.bench == cfg.bench_heldout;
    let held = !heldout_build && cfg.heldout_paths.iter().any(|h| rel.starts_with(h));
    (top && matches!(name.as_str(), "target" | ".djinnscratch" | "Cargo.toml" | "bench-data")) || matches!(name.as_str(), ".git" | ".lake" | "node_modules") || rel == Path::new(&cfg.sol_rel()) || cfg.crate_dir.join(rel) == cfg.state_dir() || backup || held
}

/// Make the file `dst` a copy of `src`, unless it holds the same bytes already (cargo's fingerprints go by
/// modification times: a no-op sync must leave them).
fn sync_file(src: &Path, dst: &Path) -> Result<(), String> {
    let (sm, dm) = (fs::metadata(src).map_err(|e| format!("{}: {e}", src.display()))?, fs::metadata(dst).ok());
    if let Some(dm) = &dm {
        // copied earlier and not touched since: the same size, and not newer than the copy
        if dm.is_file() && dm.len() == sm.len() && matches!((sm.modified(), dm.modified()), (Ok(a), Ok(b)) if a <= b) {
            return Ok(());
        }
        if dm.is_file() && dm.len() == sm.len() && fs::read(src).ok() == fs::read(dst).ok() {
            return Ok(());
        }
        if dm.is_dir() {
            fs::remove_dir_all(dst).map_err(|e| format!("{}: {e}", dst.display()))?;
        } else {
            // an earlier copy of a read-only source (the jail's generated proofs are read-only) is read-only
            // itself: `fs::copy` cannot open it for writing, so replace it instead of writing over it
            fs::remove_file(dst).map_err(|e| format!("{}: {e}", dst.display()))?;
        }
    }
    fs::copy(src, dst).map(|_| ()).map_err(|e| format!("{} -> {}: {e}", src.display(), dst.display()))
}

/// Mirror the crate's tree under `rel` into `dst_root` (`slot_skip` aside): files copied when changed, entries the
/// crate no longer has removed. Skipped entries in the slot (the manifest, the solution, the `bench-data` link) are
/// left to their own sync.
fn mirror(cfg: &Config, dst_root: &Path, rel: &Path) -> Result<(), String> {
    let (src, dst) = (cfg.crate_dir.join(rel), dst_root.join(rel));
    if dst.is_file() || fs::symlink_metadata(&dst).map(|m| m.file_type().is_symlink()).unwrap_or(false) {
        fs::remove_file(&dst).map_err(|e| format!("{}: {e}", dst.display()))?;
    }
    fs::create_dir_all(&dst).map_err(|e| format!("{}: {e}", dst.display()))?;
    let mut names = std::collections::BTreeSet::new();
    for e in fs::read_dir(&src).map_err(|e| format!("{}: {e}", src.display()))?.flatten() {
        let r = rel.join(e.file_name());
        if slot_skip(cfg, &r) {
            continue;
        }
        names.insert(e.file_name());
        let p = e.path();
        if p.is_dir() {
            mirror(cfg, dst_root, &r)?;
        } else if p.is_file() {
            sync_file(&p, &dst_root.join(&r))?;
        }
    }
    for e in fs::read_dir(&dst).map_err(|e| format!("{}: {e}", dst.display()))?.flatten() {
        let r = rel.join(e.file_name());
        if names.contains(&e.file_name()) || slot_skip(cfg, &r) {
            continue;
        }
        let p = e.path();
        let gone = if p.is_dir() && !fs::symlink_metadata(&p).map(|m| m.file_type().is_symlink()).unwrap_or(false) { fs::remove_dir_all(&p) } else { fs::remove_file(&p) };
        gone.map_err(|e| format!("{}: {e}", p.display()))?;
    }
    Ok(())
}

/// Bring `<slot>/crate` in line with the crate, with `solution` as its solution: the jail's manifest (absolute
/// paths, the build gate off), the whole crate as `slot_skip` has it (`src/`, `build.rs`, `Cargo.lock`, data
/// files...), `bench-data` (a link) and the solution; each only when changed.
fn sync_slot(cfg: &Config, slot: &Path, solution: &Path) -> Result<(), String> {
    let dst = slot.join("crate");
    fs::create_dir_all(&dst).map_err(|e| e.to_string())?;
    let manifest = if cfg.in_jail { fs::read_to_string(cfg.crate_dir.join("Cargo.toml")).map_err(|e| e.to_string())? } else { crate::jail::jail_cargo_toml(cfg)? };
    write_if_changed(&dst.join("Cargo.toml"), &manifest)?;
    mirror(cfg, &dst, Path::new(""))?;
    if let Ok(real) = cfg.crate_dir.join("bench-data").canonicalize() {
        let link = dst.join("bench-data");
        if fs::read_link(&link).ok().as_deref() != Some(real.as_path()) {
            let _ = fs::remove_file(&link);
            let _ = std::os::unix::fs::symlink(&real, &link);
        }
    }
    if let Some(p) = dst.join(cfg.sol_rel()).parent() {
        fs::create_dir_all(p).map_err(|e| format!("{}: {e}", p.display()))?;
    }
    sync_if_changed(solution, &dst.join(cfg.sol_rel()))
}

/// Build the runner of `solution` in the build slot and copy it to `dest`.
pub fn build_slot_runner(cfg: &Config, solution: &Path, dest: &Path, log: &mut dyn FnMut(&str)) -> Result<PathBuf, String> {
    let slot = slot_dir(cfg);
    log(&format!("== bench: build slot {} ← {}", slot.display(), solution.display()));
    sync_slot(cfg, &slot, solution)?;
    let dir = slot.join("runner");
    write_runner(cfg, &dir, &slot.join("crate"))?;
    let canon = |p: &Path| p.canonicalize().unwrap_or_else(|_| p.to_path_buf());
    let mut flags = vec![format!("--remap-path-prefix={}=/djinn-runner", canon(&dir).display()), format!("--remap-path-prefix={}=/djinn-crate", canon(&slot.join("crate")).display())];
    let built = dir.join("target").join("release").join("djinn-bench-runner");
    // layout variants: linked through `djinn-link`, which keeps the link's inputs (the kit) for the relinks
    let kit = dir.join("linkkit");
    if crate::layout::variants()? > 0 {
        flags.push(format!("-Clinker={}", crate::layout::linker_script(&dir)?.display()));
        cargo_build_release_env(&dir, &flags, &[(crate::layout::KIT_ENV, &kit)])?;
        // a runner cargo did not link again (nothing changed) may have another build's kit: link it once more
        let fresh = || -> bool { crate::layout::read_kit(&kit).ok().zip(crate::layout::file_hash(&built).ok()).is_some_and(|(k, h)| k.output_hash == h) };
        if !fresh() {
            let _ = fs::remove_file(&built);
            cargo_build_release_env(&dir, &flags, &[(crate::layout::KIT_ENV, &kit)])?;
            if !fresh() {
                return Err(format!("layout variants: the runner's link left no link kit in {}", kit.display()));
            }
        }
    } else {
        cargo_build_release(&dir, &flags)?;
    }
    if let Some(p) = dest.parent() {
        fs::create_dir_all(p).map_err(|e| format!("{}: {e}", p.display()))?;
    }
    let tmp = dest.with_extension("tmp");
    fs::copy(&built, &tmp).map_err(|e| format!("{}: {e}", built.display()))?;
    fs::rename(&tmp, dest).map_err(|e| format!("{}: {e}", dest.display()))?;
    if crate::layout::variants()? > 0 {
        let to = kit_of(dest);
        let _ = fs::remove_dir_all(&to);
        copy_tree(&kit, &to)?;
    }
    Ok(dest.to_path_buf())
}

/// The link kit kept beside a runner built under layout variants.
pub fn kit_of(runner: &Path) -> PathBuf {
    runner.with_file_name("linkkit")
}

/// FNV-1a over what the build slot copies of the crate (`slot_skip`), by relative path and content, and the
/// crate's own manifest.
fn slot_inputs_hash(cfg: &Config) -> String {
    crate_inputs_hash(cfg, false)
}

/// `slot_inputs_hash`; with `without_work_dirs`, the Djinn work directories (the solution, the proofs, the
/// verifier's report and generated code) left out too: what the workload's own code is built from
/// (`held::workload_fingerprint`).
pub(crate) fn crate_inputs_hash(cfg: &Config, without_work_dirs: bool) -> String {
    fn walk(cfg: &Config, rel: &Path, h: &mut crate::held::Fnv, without_work_dirs: bool) {
        let mut es: Vec<std::ffi::OsString> = fs::read_dir(cfg.crate_dir.join(rel)).into_iter().flatten().flatten().map(|e| e.file_name()).collect();
        es.sort();
        for n in es {
            let r = rel.join(&n);
            if slot_skip(cfg, &r) {
                continue;
            }
            let p = cfg.crate_dir.join(&r);
            if without_work_dirs && (p == cfg.work_dir || p == cfg.verus_dir) {
                continue;
            }
            if p.is_dir() {
                walk(cfg, &r, h, without_work_dirs);
            } else if let Ok(b) = fs::read(&p) {
                h.eat(r.to_string_lossy().as_bytes());
                h.eat(&[0]);
                h.eat(&b);
                h.eat(&[0xff]);
            }
        }
    }
    let mut h = crate::held::Fnv::new();
    h.eat(&fs::read(cfg.crate_dir.join("Cargo.toml")).unwrap_or_default());
    h.eat(&[0xff]);
    walk(cfg, Path::new(""), &mut h, without_work_dirs);
    h.hex()
}

/// What the generated runner is made of beyond the crate: the runner's source and manifest templates (as this
/// cargo-djinn writes them for this crate, which covers the workload, its points, `output_hash` and `quality`, the
/// features and the release profile) and cargo-djinn's version. A part of `held::toolchain_parts`.
pub fn runner_template_id(cfg: &Config) -> String {
    format!("{} | {} | {}", env!("CARGO_PKG_VERSION"), runner_manifest(cfg, Path::new("/djinn-crate")), runner_main(cfg).unwrap_or_else(|e| format!("(no runner: {e})")))
}

/// The yardstick runner's cache key: the parts of `held::toolchain_parts` (rustc, cargo, RUSTFLAGS, the release
/// profile, the workload, the features, the runner template and cargo-djinn's version, the verifier's toolchain),
/// what the build slot copies of the crate (`Cargo.toml`, `Cargo.lock`, `build.rs`, `src/`, data files...), and
/// the solution. The same parts as the held round's staleness check, so a cached runner is never staler than an
/// `accept` would allow.
pub(crate) fn yardstick_key(cfg: &Config, solution: &Path) -> String {
    let parts = crate::held::toolchain_parts(cfg);
    tree_hash_str(&format!("{}|{}|{}", crate::held::toolchain_fingerprint(&parts), slot_inputs_hash(cfg), tree_hash(solution)))
}

/// The yardstick runner of `solution`, cached by `yardstick_key`.
pub fn yardstick_exe(cfg: &Config, solution: &Path, log: &mut dyn FnMut(&str)) -> Result<PathBuf, String> {
    let exe = runner_dir(cfg).join("yardsticks").join(yardstick_key(cfg, solution)).join("djinn-bench-runner");
    // under layout variants a cached runner needs its link kit too
    if exe.is_file() && (crate::layout::variants()? == 0 || kit_of(&exe).join("kit.json").is_file()) {
        return Ok(exe);
    }
    log("== bench: building the yardstick runner (release)");
    build_slot_runner(cfg, solution, &exe, log)
}

/// The yardstick runner's quality figures, cached beside it per point list (the runner is cached by its inputs).
fn yard_quality(exe: &Path, points: &[u64], jobs: usize, dir: &Path) -> Result<BTreeMap<u64, (String, f64, Option<u64>)>, String> {
    let key = points.iter().map(|p| p.to_string()).collect::<Vec<_>>().join(",");
    let cache = exe.with_file_name(format!("quality-{}.json", tree_hash_str(&key)));
    if let Some(f) = fs::read_to_string(&cache).ok().and_then(|t| serde_json::from_str(&t).ok()) {
        return Ok(f);
    }
    let f = read_quality(exe, points, jobs, dir, "metrics-y")?;
    let _ = fs::write(&cache, serde_json::to_string(&f).unwrap_or_default());
    Ok(f)
}

fn tree_hash_str(s: &str) -> String {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for &x in s.as_bytes() {
        h ^= x as u64;
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    format!("{h:016x}")
}

/// What `measure_paired` measures.
#[derive(Clone, Debug)]
pub struct PairedOpts {
    pub min_time: f64,
    pub batches: usize,
    pub rounds: usize,
    pub jobs: usize,
    /// points also run unpinned (`--unpinned`)
    pub unpinned: Option<UnpinnedJob>,
    /// only these of the crate's points (`bench --points`); `None`: every point
    pub points: Option<Vec<u64>>,
}

/// The crate's solution against the yardstick built from `yard_solution`: built in the build slot, run here
/// (`run_paired_job`) or through the bench wrapper's paired contract.
pub fn measure_paired(cfg: &Config, yard_solution: &Path, opts: &PairedOpts, log: &mut dyn FnMut(&str)) -> Result<Measurement, String> {
    let start = std::time::Instant::now();
    let dir = runner_dir(cfg);
    let yard = yardstick_exe(cfg, yard_solution, log)?;
    log("== bench: building the candidate runner (release)");
    let cand = build_slot_runner(cfg, &cfg.solution_dir(), &dir.join("candidate").join("djinn-bench-runner"), log)?;
    let points = match (&opts.points, &cfg.bench_points) {
        (Some(o), _) => o.clone(),
        (None, Some(p)) if !p.is_empty() => p.clone(),
        _ => vec![0],
    };
    let job = PairedJob { protocol: PAIRED_PROTOCOL.into(), yardstick: yard.clone(), candidate: cand.clone(), min_time: opts.min_time, batches: opts.batches.max(1), rounds: opts.rounds.max(1), jobs: opts.jobs.max(1), points, unpinned: opts.unpinned.clone() };
    let k = crate::layout::variants()?;
    let mut m = if k == 0 {
        let result = match wrapper() {
            Some(w) => {
                let jf = dir.join("paired-job.json");
                fs::write(&jf, serde_json::to_string_pretty(&job).map_err(|e| e.to_string())?).map_err(|e| format!("{}: {e}", jf.display()))?;
                log(&format!("== bench: paired job through the bench wrapper `{}`", w.join(" ")));
                let mut c = Command::new(&w[0]);
                c.args(&w[1..]).arg("--djinn-paired-job").arg(&jf);
                let text = run_logged(c, &dir, "paired-wrapper")?;
                serde_json::from_value::<PairedResult>(last_json(&text)?).map_err(|e| format!("the bench wrapper's paired result: {e}"))?
            }
            None => run_paired_job(&job, &dir, log)?,
        };
        paired_measurement(&result, start.elapsed().as_secs_f64())?
    } else {
        measure_variants(&job, k, &dir, log)?
    };
    m.total_secs = start.elapsed().as_secs_f64();
    m.unpinned = opts.unpinned.clone();
    for p in &m.points {
        if let Some(c) = &p.checks {
            if c.get("ok").and_then(|v| v.as_bool()) == Some(false) {
                let why: Vec<String> = c.get("failures").and_then(|f| f.as_array()).map(|a| a.iter().filter_map(|x| x.as_str().map(String::from)).collect()).unwrap_or_default();
                log(&format!("CHECK FAILED: point {}: {}", p.id, why.join("; ")));
            }
        }
    }
    if let Some(source) = quality_source(cfg) {
        // the wrapper's figures stand; the missing ones are measured here (the yardstick's once per runner)
        let missing = |yard: bool| -> Vec<u64> { m.points.iter().filter(|p| if yard { p.yard_quality.is_none() } else { p.quality.is_none() }).map(|p| p.id).collect() };
        let (my, mc) = (missing(true), missing(false));
        let from_wrapper = my.is_empty() && mc.is_empty();
        if !from_wrapper {
            log("== bench: the quality figures (one untimed call per point, here)");
        }
        let fy = if my.is_empty() { BTreeMap::new() } else { yard_quality(&yard, &my, opts.jobs, &dir)? };
        let fc = if mc.is_empty() { BTreeMap::new() } else { read_quality(&cand, &mc, opts.jobs, &dir, "metrics-c")? };
        attach_quality(&mut m.points, &fy, true, log);
        attach_quality(&mut m.points, &fc, false, log);
        m.quality = Some(QualityInfo {
            metric: metric_name(&[&fc, &fy]),
            source: if from_wrapper { "wrapper".into() } else { source.into() },
            how: if from_wrapper { "reported by the bench wrapper".into() } else { QUALITY_HOW.into() },
        });
    }
    log(&format!("== bench: {}", m.line()));
    for l in m.table().lines() {
        log(&format!("   {l}"));
    }
    Ok(m)
}

/// `job` under `k` layout variants (`layout.rs`): both runners relinked per variant with one fresh seed, each
/// variant a paired job of ⌈rounds / k⌉ rounds (the unpinned points with the first only), the jobs through the
/// bench wrapper concurrently (DJINN_BENCH_VARIANT=`i/k` in its environment) or here one after the other, the
/// variants' measurements pooled. Sizes, hashes and quality are the first variant's (`unstable_output` when a variant
/// disagrees).
fn measure_variants(job: &PairedJob, k: usize, dir: &Path, log: &mut dyn FnMut(&str)) -> Result<Measurement, String> {
    let seeds = crate::layout::seeds(k)?;
    let cseeds = crate::layout::cand_seeds(&seeds)?;
    let rpv = job.rounds.max(1).div_ceil(k).max(1);
    log(&format!("== bench: layout randomised: {k} variant(s), sections shuffled with seeds {seeds:?}{}, {rpv} round(s) each", if cseeds != seeds { format!(" (the candidate's: {cseeds:?})") } else { String::new() }));
    let (ykit, ckit) = (kit_of(&job.yardstick), kit_of(&job.candidate));
    let mut jobs = Vec::new();
    for (i, (&seed, &cseed)) in seeds.iter().zip(&cseeds).enumerate() {
        let vd = dir.join("variants").join(i.to_string());
        let (vy, vc) = (vd.join("yardstick").join("djinn-bench-runner"), vd.join("candidate").join("djinn-bench-runner"));
        crate::layout::relink(&ykit, seed, &vy)?;
        crate::layout::relink(&ckit, cseed, &vc)?;
        jobs.push(PairedJob { yardstick: vy, candidate: vc, rounds: rpv, unpinned: if i == 0 { job.unpinned.clone() } else { None }, ..job.clone() });
    }
    let results: Vec<Result<PairedResult, String>> = match wrapper() {
        Some(w) => {
            log(&format!("== bench: {k} paired jobs through the bench wrapper `{}`", w.join(" ")));
            let mut files = Vec::new();
            for (i, j) in jobs.iter().enumerate() {
                // the first keeps the name a single job has (tools read it)
                let jf = if i == 0 { dir.join("paired-job.json") } else { dir.join(format!("paired-job-{i}.json")) };
                fs::write(&jf, serde_json::to_string_pretty(j).map_err(|e| e.to_string())?).map_err(|e| format!("{}: {e}", jf.display()))?;
                files.push(jf);
            }
            std::thread::scope(|sc| {
                let hs: Vec<_> = files
                    .iter()
                    .enumerate()
                    .map(|(i, jf)| {
                        let w = &w;
                        sc.spawn(move || -> Result<PairedResult, String> {
                            let mut c = Command::new(&w[0]);
                            c.args(&w[1..]).arg("--djinn-paired-job").arg(jf).env(crate::layout::VARIANT_ENV, format!("{}/{k}", i + 1));
                            let tag = if i == 0 { "paired-wrapper".to_string() } else { format!("paired-wrapper-{i}") };
                            let text = run_logged(c, dir, &tag)?;
                            serde_json::from_value::<PairedResult>(last_json(&text)?).map_err(|e| format!("the bench wrapper's paired result (layout variant {}): {e}", i + 1))
                        })
                    })
                    .collect();
                hs.into_iter().map(|h| h.join().unwrap_or_else(|_| Err("a layout variant's thread panicked".into()))).collect()
            })
        }
        None => jobs.iter().map(|j| run_paired_job(j, dir, log)).collect(),
    };
    let mut pooled: Option<Measurement> = None;
    let mut env = std::collections::BTreeSet::new();
    for r in results {
        let r = r?;
        env.extend(r.env.iter().cloned());
        let m = paired_measurement(&r, 0.0)?;
        pooled = Some(match pooled {
            None => m,
            Some(p) => {
                let q = pool(&p, &m);
                if q.points.len() != p.points.len() {
                    return Err("a layout variant measured other points than the first".into());
                }
                q
            }
        });
    }
    let mut m = pooled.ok_or("no layout variant was measured")?;
    m.layout = Some(crate::layout::LayoutInfo { variants: k, cand_seeds: if cseeds != seeds { cseeds } else { Vec::new() }, seeds, rounds_per_variant: rpv });
    m.bench_env = env.into_iter().collect();
    Ok(m)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn hashes_travel_as_hex_strings() {
        let p = Point { id: 1, hash: Some(u64::MAX - 1), ..Default::default() };
        let v = serde_json::to_value(&p).unwrap();
        assert_eq!(v["hash"], "fffffffffffffffe");
        assert!(v.get("yard_ns").is_none() && v.get("types").is_none(), "{v}");
        let back: Point = serde_json::from_value(v).unwrap();
        assert_eq!(back.hash, Some(u64::MAX - 1));
        // a measurement written before these fields reads back
        let old: Measurement = serde_json::from_str(r#"{"ns_per_iter":[1.0],"median_ns":1.0,"min_ns":1.0,"max_ns":1.0,"iters_per_batch":1,"total_secs":0.1,"points":[]}"#).unwrap();
        assert!(!old.paired);
    }

    #[test]
    fn a_paired_result_with_machine_types() {
        let mut types = BTreeMap::new();
        types.insert("a".to_string(), TypeRounds { yard_ns: vec![100.0, 100.0], cand_ns: vec![90.0, 92.0] });
        types.insert("b".to_string(), TypeRounds { yard_ns: vec![200.0], cand_ns: vec![180.0] });
        let r = PairedResult { points: vec![PairedPoint { id: 3, types, size: Some(10), yard_size: Some(11), hash: Some(1), yard_hash: Some(2), ..Default::default() }], ..Default::default() };
        let m = paired_measurement(&r, 1.0).unwrap();
        let p = &m.points[0];
        assert!(m.paired);
        assert_eq!(p.ratios.len(), 3);
        assert_eq!(p.yard_ns.len(), 3);
        assert_eq!((p.size, p.yard_size, p.hash, p.yard_hash), (Some(10), Some(11), Some(1), Some(2)));
        let (old, new) = m.paired_sides();
        assert_eq!(old.points[0].size, Some(11));
        assert!(new.points[0].median_ns < old.points[0].median_ns);
        assert_eq!(old.noise(), 0.0);
        // unequal rounds are an error
        let bad = PairedResult { points: vec![PairedPoint { id: 1, yard_ns: vec![1.0], cand_ns: vec![], ..Default::default() }], ..Default::default() };
        assert!(paired_measurement(&bad, 0.0).is_err());
        // the wrapper's JSON, as documented
        let j: PairedResult = serde_json::from_str(r#"{"points":[{"id":0,"yard_ns":[10,11],"cand_ns":[9,10],"hash":"00000000000000ff","yard_hash":null}]}"#).unwrap();
        assert_eq!(j.points[0].hash, Some(255));
        assert_eq!(paired_measurement(&j, 0.0).unwrap().points[0].ratios.len(), 2);
    }

    #[test]
    fn a_re_measurement_is_pooled_with_the_first() {
        let r = |y: Vec<f64>, c: Vec<f64>| paired_measurement(&PairedResult { points: vec![PairedPoint { id: 1, yard_ns: y, cand_ns: c, size: Some(5), yard_size: Some(5), ..Default::default() }], ..Default::default() }, 1.0).unwrap();
        let p = pool(&r(vec![10.0, 10.0], vec![9.0, 9.0]), &r(vec![10.0; 4], vec![9.5; 4]));
        assert!(p.paired);
        assert_eq!((p.points[0].ratios.len(), p.points[0].yard_ns.len(), p.points[0].ns_per_iter.len()), (6, 6, 6));
        assert!(!p.points[0].unstable_output);
        assert_eq!(p.total_secs, 2.0);
        // unpaired, a plain workload: the batches of both
        let single = |ns: Vec<f64>| Measurement { ns_per_iter: ns, iters_per_batch: 1, ..Default::default() };
        let p = pool(&single(vec![1.0, 2.0]), &single(vec![3.0]));
        assert_eq!((p.ns_per_iter.len(), p.median_ns, p.min_ns, p.max_ns), (3, 2.0, 1.0, 3.0));
    }

    #[test]
    fn features_are_not_turned_on_by_comments() {
        let src = "// pub fn quality(id: usize) -> f64 -- not yet\n/* DJINN_BENCH_METRICS /* nested */ still a comment */\npub fn workload() { let s = \"// kept\"; let r = r#\"/* kept */\"#; let q = '\"'; let e = '\\''; }\nfn f<'a>(x: &'a str) {}\n";
        let code = strip_comments(src);
        assert!(!code.contains("pub fn quality(") && !code.contains(METRICS_ENV), "{code}");
        assert!(code.contains("\"// kept\"") && code.contains("r#\"/* kept */\"#") && code.contains("pub fn workload()") && code.contains("fn f<'a>(x: &'a str)"), "{code}");
        // a mention in a string stays: a workload that reads the variable
        assert!(strip_comments("let on = std::env::var_os(\"DJINN_BENCH_METRICS\").is_some();").contains(METRICS_ENV));
    }

    #[test]
    fn metric_lines_and_wrapper_extras() {
        let m = parse_metric_lines("noise\ndjinn-metric 3 psnr 38.25 size 1200\ndjinn-metric 4 quality 0.5\ndjinn-metric 3 psnr 1 size 1\ndjinn-metric x psnr 1\n");
        assert_eq!(m[&3], ("psnr".to_string(), 38.25, Some(1200)));
        assert_eq!(m[&4], ("quality".to_string(), 0.5, None));
        assert_eq!(m.len(), 2);
        // a wrapper may report quality and unpinned rounds; an old job without `unpinned` still reads
        let j: PairedResult = serde_json::from_str(r#"{"points":[{"id":1,"yard_ns":[10],"cand_ns":[9],"quality":35.5,"yard_quality":36.0,"unpinned":{"c7i":{"yard_ns":[10,11],"cand_ns":[9,10]}}}]}"#).unwrap();
        let p = &paired_measurement(&j, 0.0).unwrap().points[0];
        assert_eq!((p.quality, p.yard_quality), (Some(35.5), Some(36.0)));
        assert_eq!(p.unpinned["c7i"].cand_ns, vec![9.0, 10.0]);
        assert_eq!(p.ratios.len(), 1);
        let old: PairedJob = serde_json::from_str(r#"{"protocol":"abba/1","yardstick":"/y","candidate":"/c","min_time":1,"batches":1,"rounds":1,"jobs":1,"points":[1]}"#).unwrap();
        assert!(old.unpinned.is_none());
        assert!(!serde_json::to_string(&old).unwrap().contains("unpinned"));
    }

    #[test]
    fn the_yardstick_key_covers_what_the_runner_is_built_from() {
        let d = std::env::temp_dir().join(format!("djinn-yardkey-{}", std::process::id()));
        let _ = fs::remove_dir_all(&d);
        fs::create_dir_all(d.join("src")).unwrap();
        fs::write(d.join("Cargo.toml"), "[package]\nname = \"mini\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[features]\nfast = []\n\n[package.metadata.djinn]\nnamespace = \"Mini\"\nbench = \"bench::workload\"\nbench_points = [1]\n\n[workspace]\n").unwrap();
        fs::write(d.join("src").join("lib.rs"), "pub mod bench;\n").unwrap();
        fs::write(d.join("src").join("bench.rs"), "pub fn workload(id: usize) -> usize { id }\n").unwrap();
        fs::write(d.join("Cargo.lock"), "# v1\n").unwrap();
        let mut cfg = crate::config::load_config(&d.join("Cargo.toml")).unwrap();
        fs::create_dir_all(cfg.solution_dir()).unwrap();
        fs::write(cfg.solution_dir().join("mod.rs"), "// a\n").unwrap();
        let sol = cfg.solution_dir();
        let k0 = yardstick_key(&cfg, &sol);
        assert_eq!(k0, yardstick_key(&cfg, &sol), "stable");
        // build output and state do not count
        fs::create_dir_all(d.join("target")).unwrap();
        fs::write(d.join("target").join("x"), "1").unwrap();
        fs::create_dir_all(d.join(".djinnscratch")).unwrap();
        fs::write(d.join(".djinnscratch").join("x"), "1").unwrap();
        assert_eq!(k0, yardstick_key(&cfg, &sol));
        let changed = |cfg: &Config, what: &str| {
            let k = yardstick_key(cfg, &sol);
            assert_ne!(k, k0, "{what} must change the key");
        };
        fs::write(d.join("Cargo.lock"), "# v2\n").unwrap();
        changed(&cfg, "Cargo.lock");
        fs::write(d.join("Cargo.lock"), "# v1\n").unwrap();
        fs::write(d.join("build.rs"), "fn main() {}\n").unwrap();
        changed(&cfg, "build.rs");
        fs::remove_file(d.join("build.rs")).unwrap();
        fs::create_dir_all(d.join("data")).unwrap();
        fs::write(d.join("data").join("t.txt"), "x").unwrap();
        changed(&cfg, "a data file outside src/");
        fs::remove_dir_all(d.join("data")).unwrap();
        assert_eq!(k0, yardstick_key(&cfg, &sol));
        cfg.features_cli = vec!["fast".into()];
        changed(&cfg, "--features");
        cfg.features_cli.clear();
        cfg.no_default_features = true;
        changed(&cfg, "--no-default-features");
        cfg.no_default_features = false;
        // the runner template: an output hash makes the runner report one
        fs::write(d.join("src").join("bench.rs"), "pub fn workload(id: usize) -> usize { id }\npub fn output_hash(id: usize) -> u64 { id as u64 }\n").unwrap();
        changed(&cfg, "the runner template");
        let _ = fs::remove_dir_all(&d);
    }

    #[test]
    fn cpu_lists_parse() {
        assert_eq!(parse_cpu_list("0-2,5, 7-8"), vec![0, 1, 2, 5, 7, 8]);
        assert!(!physical_cores().is_empty());
    }

    #[test]
    fn a_failed_point_stops_the_paired_job() {
        // point 1 fails at once; the others are slow. The job must fail, hand out no more points, and have joined
        // every worker when it returns (nothing runs after it)
        let d = std::env::temp_dir().join(format!("djinn-paired-cancel-{}", std::process::id()));
        let _ = fs::remove_dir_all(&d);
        fs::create_dir_all(&d).unwrap();
        let count = d.join("runs");
        let p = d.join("r.sh");
        fs::write(&p, format!("#!/bin/sh\necho $4 >> {c}\n[ \"$4\" = 1 ] && {{ echo boom >&2; exit 3; }}\nsleep 0.3\necho '{{\"points\":[{{\"id\":'$4',\"iters\":1,\"ns_per_iter\":[1]}}],\"total_secs\":0}}'\n", c = count.display())).unwrap();
        Command::new("chmod").arg("+x").arg(&p).status().unwrap();
        let job = PairedJob { protocol: PAIRED_PROTOCOL.into(), yardstick: p.clone(), candidate: p.clone(), min_time: 0.0, batches: 1, rounds: 5, jobs: 2, points: vec![1, 2, 3, 4, 5, 6], unpinned: None };
        let t = std::time::Instant::now();
        let e = run_paired_job(&job, &d, &mut |_| {}).unwrap_err();
        assert!(e.contains("boom"), "{e}");
        let runs = || fs::read_to_string(&count).unwrap_or_default().lines().count();
        let n = runs();
        // without the cancel: 5 points × 5 rounds × 4 runs of 0.3 s on one worker
        assert!(n <= 4, "{n} runs: the queue went on after the failure");
        assert!(t.elapsed().as_secs_f64() < 3.0);
        std::thread::sleep(std::time::Duration::from_millis(700));
        assert_eq!(runs(), n, "a worker was still running after the job returned");
        let _ = fs::remove_dir_all(&d);
    }

    #[test]
    fn the_paired_protocol_runs_two_runners() {
        // two fake runners: the candidate reports half the yardstick's time, sizes and a hash
        let d = std::env::temp_dir().join(format!("djinn-paired-{}", std::process::id()));
        let _ = fs::remove_dir_all(&d);
        fs::create_dir_all(&d).unwrap();
        let mk = |name: &str, ns: f64| {
            let p = d.join(name);
            fs::write(&p, format!("#!/bin/sh\necho noise\necho '{{\"points\":[{{\"id\":'$4',\"iters\":10,\"ns_per_iter\":[{ns},{ns}],\"size\":'$4'0,\"hash\":\"00000000000000aa\"}}],\"total_secs\":0}}'\n")).unwrap();
            Command::new("chmod").arg("+x").arg(&p).status().unwrap();
            p
        };
        let job = PairedJob { protocol: PAIRED_PROTOCOL.into(), yardstick: mk("y.sh", 100.0), candidate: mk("c.sh", 50.0), min_time: 0.0, batches: 2, rounds: 3, jobs: 2, points: vec![1, 2], unpinned: None };
        let r = run_paired_job(&job, &d, &mut |_| {}).unwrap();
        assert_eq!(r.points.len(), 2);
        assert_eq!(r.points[1].cand_ns, vec![50.0; 3]);
        assert_eq!(r.points[1].yard_ns, vec![100.0; 3]);
        assert_eq!((r.points[1].size, r.points[1].hash), (Some(20), Some(0xaa)));
        let m = paired_measurement(&r, 0.0).unwrap();
        assert!((m.points[0].ratio() - 0.5).abs() < 1e-12);
        assert!(!r.points[0].unstable_output);
        assert!(run_paired_job(&PairedJob { protocol: "other".into(), ..job.clone() }, &d, &mut |_| {}).is_err());
        // a candidate whose output changes from run to run is reported, over every round and both runs
        let flaky = d.join("f.sh");
        fs::write(&flaky, format!("#!/bin/sh\nn=$(cat {c} 2>/dev/null || echo 0); n=$((n+1)); echo $n > {c}\nh=aa; [ $n -eq 3 ] && h=bb\necho '{{\"points\":[{{\"id\":'$4',\"iters\":1,\"ns_per_iter\":[50],\"size\":10,\"hash\":\"00000000000000'$h'\"}}],\"total_secs\":0}}'\n", c = d.join("n").display())).unwrap();
        Command::new("chmod").arg("+x").arg(&flaky).status().unwrap();
        let r = run_paired_job(&PairedJob { candidate: flaky, points: vec![1], jobs: 1, ..job.clone() }, &d, &mut |_| {}).unwrap();
        assert!(r.points[0].unstable_output);
        assert!(paired_measurement(&r, 0.0).unwrap().points[0].unstable_output);
        let _ = fs::remove_dir_all(&d);
    }
}

#[cfg(test)]
mod sync_file_tests {
    use super::*;
    #[test]
    fn a_read_only_copy_is_replaced() {
        let d = std::env::temp_dir().join(format!("syncfile-{}", std::process::id()));
        let _ = fs::remove_dir_all(&d);
        fs::create_dir_all(&d).unwrap();
        let (src, dst) = (d.join("a.lean"), d.join("b.lean"));
        fs::write(&src, b"one").unwrap();
        let mut p = fs::metadata(&src).unwrap().permissions();
        p.set_readonly(true);
        fs::set_permissions(&src, p.clone()).unwrap();
        sync_file(&src, &dst).unwrap();
        assert!(fs::metadata(&dst).unwrap().permissions().readonly());
        let mut w = p.clone();
        #[allow(clippy::permissions_set_readonly_false)]
        w.set_readonly(false);
        fs::set_permissions(&src, w).unwrap();
        fs::write(&src, b"two, longer").unwrap();
        fs::set_permissions(&src, p).unwrap();
        sync_file(&src, &dst).unwrap();
        assert_eq!(fs::read(&dst).unwrap(), b"two, longer");
        let mut w = fs::metadata(&src).unwrap().permissions();
        #[allow(clippy::permissions_set_readonly_false)]
        w.set_readonly(false);
        fs::set_permissions(&src, w.clone()).unwrap();
        fs::set_permissions(&dst, w).unwrap();
        fs::remove_dir_all(&d).unwrap();
    }
}
