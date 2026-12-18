//! Statistics for comparing two measurements of the workload: per-point
//! confidence intervals and an overall gain, summed or weighted.
//!
//! Every point (a plain `workload()` is one point, id 0) has a few batches per
//! side, each the time per iteration of one batch. A point's estimate is the
//! ratio of the medians, new over old; its gain is `1 - ratio`. The overall
//! gain is
//!
//! - **summed** (no weights): `1 - Σ new medians / Σ old medians`, the gain in
//!   the summed time of the points, so long points count for more;
//! - **weighted** (a weights file, `bench-weights.tsv` or `--weights FILE`):
//!   `1 - exp(Σ w_p ln ratio_p)`, a weighted geometric mean of the ratios.
//!   Every class has the same total weight, split equally among its points; a
//!   point's own weight (in the same units: one class = 1) overrides its
//!   share; weights are normalised to sum 1.
//!
//! Intervals are Student-t intervals on a bootstrap standard error: the
//! samples of every point and side (batches; paired: rounds) are resampled
//! with replacement, `RESAMPLES` times, from a fixed seed, and the statistic
//! (in ln ratio) recomputed. Its standard deviation, times `sqrt(n / (n - 1))`
//! (the bootstrap's small-sample shrinkage of a mean's spread), is the
//! standard error; the bounds are the estimate ∓ the one-sided `CONFIDENCE`
//! quantile of Student's t with `n - 1` degrees of freedom, `n` the fewest
//! samples of any part of the statistic (`Stats::samples`). A percentile
//! bootstrap of a few samples is far too narrow (3 rounds: the bar is cleared
//! about 15% of the time at a true gain exactly at it); the t interval keeps
//! the nominal level for paired rounds whose ln ratios are near normal.
//!
//! `weighted_verdict` is the acceptance rule `--judge weighted` uses: at least
//! `MIN_SAMPLES` samples, the lower bound of the overall gain must clear the
//! bar, and no class may be slower with confidence by more than the class
//! slack. Sizes, where the workload reports them, may not grow at any point.
//! Unpaired, the old side is a measurement taken at another time (the run's
//! baseline): drift between the two is not in the interval, so the verdict is
//! advisory there.

use crate::bench::{Measurement, Point};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

pub const RESAMPLES: usize = 2000;
pub const SEED: u64 = 0x6a09_e667_f3bc_c908;
/// One-sided.
pub const CONFIDENCE: f64 = 0.95;
/// `weighted_verdict` accepts nothing on fewer samples per side (batches; paired: rounds) than this.
pub const MIN_SAMPLES: usize = 3;
/// `Stats::interval` of these statistics: Student's t on the bootstrap standard error.
pub const INTERVAL: &str = "t";

/// The confidence of the second look at a borderline result (re-measured and pooled with the first): stricter than
/// `CONFIDENCE`, so that the two looks together keep a false accept at a gain exactly at the bar near 5% (two
/// looks at 95% each come to about 8.5%; 95% then 97.5% to about 6%, by simulation).
pub const REMEASURE_CONFIDENCE: f64 = 0.975;

/// The one-sided 95% quantile of Student's t with `df` degrees of freedom (`df` ≥ 1).
pub fn t95(df: usize) -> f64 {
    t_quantile(CONFIDENCE, df)
}

/// The one-sided `conf` quantile of Student's t with `df` degrees of freedom, for `conf` 0.95 or 0.975.
pub fn t_quantile(conf: f64, df: usize) -> f64 {
    const T95: [f64; 30] = [6.314, 2.920, 2.353, 2.132, 2.015, 1.943, 1.895, 1.860, 1.833, 1.812, 1.796, 1.782, 1.771, 1.761, 1.753, 1.746, 1.740, 1.734, 1.729, 1.725, 1.721, 1.717, 1.714, 1.711, 1.708, 1.706, 1.703, 1.701, 1.699, 1.697];
    const T975: [f64; 30] = [12.706, 4.303, 3.182, 2.776, 2.571, 2.447, 2.365, 2.306, 2.262, 2.228, 2.201, 2.179, 2.160, 2.145, 2.131, 2.120, 2.110, 2.101, 2.093, 2.086, 2.080, 2.074, 2.069, 2.064, 2.060, 2.056, 2.052, 2.048, 2.045, 2.042];
    let strict = conf > 0.96;
    let (table, z) = if strict { (&T975, 1.959_964) } else { (&T95, 1.644_854) };
    match df {
        0 => f64::INFINITY,
        1..=30 => table[df - 1],
        // Cornish-Fisher: z + (z³ + z) / 4df
        _ => z + (z * z * z + z) / (4.0 * df as f64),
    }
}
/// `--class-slack`: a class slower with confidence by more than this rejects (`--judge weighted`).
pub const CLASS_SLACK: f64 = 0.01;
/// The crate's weights file, in the crate directory.
pub const WEIGHTS_FILE: &str = "bench-weights.tsv";

/// Floats that may be non-finite in the JSON records. serde_json writes NaN and ±∞ as `null`, and a plain `f64`
/// field cannot read `null` back, which would make a record (`pending.json`, `optimize.json`) unreadable. These
/// read `null` as NaN; the producers avoid non-finite values in the first place, so this is the safety net.
pub mod nf {
    use serde::{Deserialize, Deserializer};
    /// An `f64` that may be `null` (read as NaN).
    pub fn f64<'de, D: Deserializer<'de>>(d: D) -> Result<f64, D::Error> {
        Ok(Option::<f64>::deserialize(d)?.unwrap_or(f64::NAN))
    }
    /// A list of `f64` whose entries may be `null` (read as NaN).
    pub fn vec<'de, D: Deserializer<'de>>(d: D) -> Result<Vec<f64>, D::Error> {
        Ok(Vec::<Option<f64>>::deserialize(d)?.into_iter().map(|x| x.unwrap_or(f64::NAN)).collect())
    }
    /// (point, size, median ns) triples whose time may be `null` (the optimize history's `points`).
    pub fn points<'de, D: Deserializer<'de>>(d: D) -> Result<Vec<(u64, Option<u64>, f64)>, D::Error> {
        Ok(Vec::<(u64, Option<u64>, Option<f64>)>::deserialize(d)?.into_iter().map(|(a, b, c)| (a, b, c.unwrap_or(f64::NAN))).collect())
    }
    /// Five quantiles whose entries may be `null`.
    pub fn quantiles<'de, D: Deserializer<'de>>(d: D) -> Result<Option<[f64; 5]>, D::Error> {
        Ok(Option::<[Option<f64>; 5]>::deserialize(d)?.map(|q| q.map(|x| x.unwrap_or(f64::NAN))))
    }
}

/// One line of the weights file: the point's class and optional own weight.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Row {
    pub class: String,
    pub weight: Option<f64>,
}

/// `point<TAB>class[<TAB>weight]` per line (any further columns are ignored);
/// `#` comments, a header line starting with `point`, and `-` or empty for none.
pub fn parse_weights(text: &str) -> Result<BTreeMap<u64, Row>, String> {
    let mut out = BTreeMap::new();
    for (n, line) in text.lines().enumerate() {
        let l = line.trim_end();
        if l.trim().is_empty() || l.trim_start().starts_with('#') || l.starts_with("point") {
            continue;
        }
        let f: Vec<&str> = l.split('\t').map(|s| s.trim()).collect();
        let bad = |what: &str| format!("weights line {}: {what}: {line}", n + 1);
        let id: u64 = f[0].parse().map_err(|_| bad("not a point id"))?;
        let class = f.get(1).filter(|s| !s.is_empty() && **s != "-").ok_or_else(|| bad("no class"))?.to_string();
        let weight = match f.get(2).filter(|s| !s.is_empty() && **s != "-") {
            Some(s) => Some(s.parse::<f64>().ok().filter(|w| w.is_finite() && *w >= 0.0).ok_or_else(|| bad("bad weight"))?),
            None => None,
        };
        if out.insert(id, Row { class, weight }).is_some() {
            return Err(bad("point listed twice"));
        }
    }
    Ok(out)
}

/// What looks wrong in a weights file without being an error: a class whose points' own weights add up to more
/// than the class's 1 (its other points then get nothing, and the class weighs more than the others).
pub fn weight_warnings(rows: &BTreeMap<u64, Row>) -> Vec<String> {
    let mut sums: BTreeMap<&str, f64> = BTreeMap::new();
    for r in rows.values() {
        *sums.entry(r.class.as_str()).or_default() += r.weight.unwrap_or(0.0);
    }
    sums.into_iter().filter(|(_, w)| *w > 1.0 + 1e-9).map(|(c, w)| format!("class {c}: its points' own weights add up to {w} (a class weighs 1; the free points of the class get nothing)")).collect()
}

/// The class and normalised weight of every point. A point the file does not
/// name is a class of its own (`point N`).
pub fn resolve_weights(ids: &[u64], rows: &BTreeMap<u64, Row>) -> BTreeMap<u64, (String, f64)> {
    let class_of = |id: &u64| rows.get(id).map(|r| r.class.clone()).unwrap_or_else(|| format!("point {id}"));
    let mut by_class: BTreeMap<String, Vec<u64>> = BTreeMap::new();
    for id in ids {
        by_class.entry(class_of(id)).or_default().push(*id);
    }
    let mut out = BTreeMap::new();
    for (c, members) in &by_class {
        let explicit: f64 = members.iter().filter_map(|id| rows.get(id).and_then(|r| r.weight)).sum();
        let free = members.iter().filter(|id| rows.get(id).and_then(|r| r.weight).is_none()).count();
        let share = if free > 0 { (1.0 - explicit).max(0.0) / free as f64 } else { 0.0 };
        for id in members {
            out.insert(*id, (c.clone(), rows.get(id).and_then(|r| r.weight).unwrap_or(share)));
        }
    }
    let sum: f64 = out.values().map(|(_, w)| w).sum();
    if sum > 0.0 {
        for (_, w) in out.values_mut() {
            *w /= sum;
        }
    }
    out
}

/// Five quantiles of a sample: min, 25%, median, 75%, max.
pub type Quantiles = [f64; 5];

fn quantiles(v: &[f64]) -> Option<Quantiles> {
    let mut s: Vec<f64> = v.iter().copied().filter(|x| x.is_finite()).collect();
    if s.is_empty() {
        return None;
    }
    s.sort_by(|a, b| a.total_cmp(b));
    Some([s[0], quantile(&s, 0.25), s[s.len() / 2], quantile(&s, 0.75), s[s.len() - 1]])
}

fn is_zero(n: &usize) -> bool {
    *n == 0
}

/// One machine type of a paired point.
#[derive(Serialize, Deserialize, Clone, Debug)]
pub struct TypeStat {
    pub machine_type: String,
    pub rounds: usize,
    /// `1 - exp(mean ln(candidate / yardstick))` over the type's rounds, and its bounds
    #[serde(deserialize_with = "nf::f64")]
    pub gain: f64,
    #[serde(deserialize_with = "nf::f64")]
    pub lo: f64,
    #[serde(deserialize_with = "nf::f64")]
    pub hi: f64,
    #[serde(default, deserialize_with = "nf::quantiles")]
    pub yard_q: Option<Quantiles>,
    #[serde(default, deserialize_with = "nf::quantiles")]
    pub cand_q: Option<Quantiles>,
}

/// One point compared.
#[derive(Serialize, Deserialize, Clone, Debug)]
pub struct PointStat {
    pub id: u64,
    pub class: String,
    /// normalised weight in the overall gain (summed: the point's share of the old summed time)
    #[serde(deserialize_with = "nf::f64")]
    pub weight: f64,
    /// paired: the yardstick's median, and the candidate's estimate (the yardstick's median × the ratio)
    #[serde(deserialize_with = "nf::f64")]
    pub old_ns: f64,
    #[serde(deserialize_with = "nf::f64")]
    pub new_ns: f64,
    pub old_size: Option<u64>,
    pub new_size: Option<u64>,
    /// output hashes (16 hex digits), when the workload reports them
    #[serde(default, with = "crate::bench::hex_opt", skip_serializing_if = "Option::is_none")]
    pub old_hash: Option<u64>,
    #[serde(default, with = "crate::bench::hex_opt", skip_serializing_if = "Option::is_none")]
    pub new_hash: Option<u64>,
    /// `1 - new / old`, and its one-sided bounds
    #[serde(deserialize_with = "nf::f64")]
    pub gain: f64,
    #[serde(deserialize_with = "nf::f64")]
    pub lo: f64,
    #[serde(deserialize_with = "nf::f64")]
    pub hi: f64,
    /// the samples' interquartile spread over the median, per side (paired: per round)
    #[serde(deserialize_with = "nf::f64")]
    pub old_spread: f64,
    #[serde(deserialize_with = "nf::f64")]
    pub new_spread: f64,
    /// number of samples per side (unpaired: batches; paired: rounds over every type)
    pub old_batches: usize,
    pub new_batches: usize,
    /// min, 25%, median, 75%, max of each side's samples
    #[serde(default, deserialize_with = "nf::quantiles")]
    pub old_q: Option<Quantiles>,
    #[serde(default, deserialize_with = "nf::quantiles")]
    pub new_q: Option<Quantiles>,
    /// paired: the spread of the ratios, and the ratios' quantiles
    #[serde(default, skip_serializing_if = "is_zero")]
    pub rounds: usize,
    #[serde(default, skip_serializing_if = "Option::is_none", deserialize_with = "nf::quantiles")]
    pub ratio_q: Option<Quantiles>,
    /// paired through a wrapper that reports machine types: per type
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub types: Vec<TypeStat>,
    /// the outputs' quality per side, when the workload reports it (`bench::QualityInfo`); not judged here
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub old_quality: Option<f64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub new_quality: Option<f64>,
}

/// One class compared (weighted only).
#[derive(Serialize, Deserialize, Clone, Debug)]
pub struct ClassStat {
    pub class: String,
    #[serde(deserialize_with = "nf::f64")]
    pub weight: f64,
    #[serde(deserialize_with = "nf::f64")]
    pub gain: f64,
    #[serde(deserialize_with = "nf::f64")]
    pub lo: f64,
    #[serde(deserialize_with = "nf::f64")]
    pub hi: f64,
}

/// The comparison of two measurements.
#[derive(Serialize, Deserialize, Clone, Debug)]
pub struct Stats {
    /// `summed` or `weighted`
    pub method: String,
    /// the measurement was paired (`--paired`): per-round ratios against a yardstick
    #[serde(default)]
    pub paired: bool,
    /// overall gain and its one-sided bounds
    #[serde(deserialize_with = "nf::f64")]
    pub gain: f64,
    #[serde(deserialize_with = "nf::f64")]
    pub lo: f64,
    #[serde(deserialize_with = "nf::f64")]
    pub hi: f64,
    #[serde(deserialize_with = "nf::f64")]
    pub confidence: f64,
    pub resamples: usize,
    pub points: Vec<PointStat>,
    pub classes: Vec<ClassStat>,
    /// how the bounds were formed: `t` (Student's t on the bootstrap standard error, `n - 1` degrees of freedom);
    /// absent in records of older versions (a percentile bootstrap)
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub interval: String,
    /// the fewest samples of any part of the overall statistic (unpaired: batches per side; paired: rounds per
    /// machine type); `weighted_verdict` needs `MIN_SAMPLES`
    #[serde(default)]
    pub samples: usize,
}

/// SplitMix64.
struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
    fn below(&mut self, n: usize) -> usize {
        ((self.next() >> 11) as f64 / (1u64 << 53) as f64 * n as f64) as usize % n.max(1)
    }
}

fn median(v: &mut [f64]) -> f64 {
    if v.is_empty() {
        return f64::NAN;
    }
    v.sort_by(|a, b| a.total_cmp(b));
    v[v.len() / 2]
}

fn quantile(sorted: &[f64], q: f64) -> f64 {
    if sorted.is_empty() {
        return f64::NAN;
    }
    sorted[(((sorted.len() - 1) as f64) * q).round() as usize]
}

/// The points of a measurement (a plain workload: one point, id 0).
fn points_of(m: &Measurement) -> Vec<Point> {
    if !m.points.is_empty() {
        return m.points.clone();
    }
    vec![Point { id: 0, ns_per_iter: m.ns_per_iter.clone(), median_ns: m.median_ns, min_ns: m.min_ns, max_ns: m.max_ns, iters_per_batch: m.iters_per_batch, size: None, ..Default::default() }]
}

/// What the bootstrap resamples, per point.
enum Samples {
    /// two independent samples of times: the estimate is ln(median new / median old), the base the old median
    Unpaired { old: Vec<f64>, new: Vec<f64> },
    /// ln ratios per round, per machine type (types count equally): the estimate is the mean over types of the mean
    /// over rounds, the base the yardstick's median
    Paired { base: f64, cells: Vec<Vec<f64>> },
}

impl Samples {
    /// The fewest samples of any part: the degrees of freedom are one less.
    fn n(&self) -> usize {
        match self {
            Samples::Unpaired { old, new } => old.len().min(new.len()),
            Samples::Paired { cells, .. } => cells.iter().map(|c| c.len()).min().unwrap_or(0),
        }
    }
    /// (base time, ln ratio) from the samples, resampled with `rng` (or as they are)
    fn eval(&self, rng: Option<&mut Rng>, buf: &mut Vec<f64>) -> (f64, f64) {
        let draw = |v: &[f64], rng: &mut Option<&mut Rng>, buf: &mut Vec<f64>| -> Vec<f64> {
            buf.clear();
            match rng {
                Some(r) if v.len() > 1 => buf.extend((0..v.len()).map(|_| v[r.below(v.len())])),
                _ => buf.extend_from_slice(v),
            }
            buf.clone()
        };
        let mut rng = rng;
        match self {
            Samples::Unpaired { old, new } => {
                let o = median(&mut draw(old, &mut rng, buf));
                let n = median(&mut draw(new, &mut rng, buf));
                (o, (n / o).ln())
            }
            Samples::Paired { base, cells } => {
                let mut sum = 0.0;
                for c in cells {
                    let d = draw(c, &mut rng, buf);
                    sum += d.iter().sum::<f64>() / d.len() as f64;
                }
                (*base, sum / cells.len() as f64)
            }
        }
    }
}

/// Compare `new` against `old`. `weights`: the weights file's rows (weighted), or
/// `None` (summed). Points present on one side only are left out.
pub fn compare(old: &Measurement, new: &Measurement, weights: Option<&BTreeMap<u64, Row>>) -> Stats {
    compare_with(old, new, weights, RESAMPLES, SEED)
}

/// The statistics of a paired measurement (`bench::measure_paired`): candidate against the yardstick per round.
pub fn compare_paired(m: &Measurement, weights: Option<&BTreeMap<u64, Row>>) -> Stats {
    compare_paired_with(m, weights, RESAMPLES, SEED)
}

/// A per-point sample set and what the report shows of it.
struct PointIn {
    id: u64,
    samples: Samples,
    stat: PointStat,
    /// paired with types: (name, ln ratios, yardstick ns, candidate ns)
    types: Vec<(String, Vec<f64>, Vec<f64>, Vec<f64>)>,
}

pub(crate) fn blank_stat(id: u64) -> PointStat {
    PointStat { id, class: String::new(), weight: 0.0, old_ns: 0.0, new_ns: 0.0, old_size: None, new_size: None, old_hash: None, new_hash: None, gain: 0.0, lo: 0.0, hi: 0.0, old_spread: 0.0, new_spread: 0.0, old_batches: 0, new_batches: 0, old_q: None, new_q: None, rounds: 0, ratio_q: None, types: Vec::new(), old_quality: None, new_quality: None }
}

pub fn compare_with(old: &Measurement, new: &Measurement, weights: Option<&BTreeMap<u64, Row>>, resamples: usize, seed: u64) -> Stats {
    let (op, np) = (points_of(old), points_of(new));
    let batches = |p: &Point| -> Vec<f64> {
        let v: Vec<f64> = p.ns_per_iter.iter().copied().filter(|x| x.is_finite() && *x > 0.0).collect();
        if v.is_empty() && p.median_ns > 0.0 {
            vec![p.median_ns]
        } else {
            v
        }
    };
    let ins: Vec<PointIn> = op
        .iter()
        .filter_map(|o| np.iter().find(|n| n.id == o.id).map(|n| (o, n)))
        .map(|(o, n)| (o, n, batches(o), batches(n)))
        // a point without samples on a side has no estimate: left out, as a point on one side only is
        .filter(|(_, _, ob, nb)| !ob.is_empty() && !nb.is_empty())
        .map(|(o, n, ob, nb)| {
            let mut st = blank_stat(o.id);
            (st.old_size, st.new_size, st.old_hash, st.new_hash) = (o.size, n.size, o.hash, n.hash);
            (st.old_quality, st.new_quality) = (o.quality, n.quality);
            (st.old_spread, st.new_spread, st.old_batches, st.new_batches) = (crate::bench::spread(&ob), crate::bench::spread(&nb), ob.len(), nb.len());
            (st.old_q, st.new_q) = (quantiles(&ob), quantiles(&nb));
            PointIn { id: o.id, samples: Samples::Unpaired { old: ob, new: nb }, stat: st, types: Vec::new() }
        })
        .collect();
    finish(ins, weights, resamples, seed, false)
}

pub fn compare_paired_with(m: &Measurement, weights: Option<&BTreeMap<u64, Row>>, resamples: usize, seed: u64) -> Stats {
    let logs = |r: &[f64]| -> Vec<f64> { r.iter().filter(|x| x.is_finite() && **x > 0.0).map(|x| x.ln()).collect() };
    let ins: Vec<PointIn> = m
        .points
        .iter()
        .filter(|p| !logs(&p.ratios).is_empty() && p.yard_median().is_finite() && p.yard_median() > 0.0)
        .map(|p| {
            let types: Vec<(String, Vec<f64>, Vec<f64>, Vec<f64>)> = p.types.iter().map(|(t, tr)| (t.clone(), logs(&tr.ratios()), tr.yard_ns.clone(), tr.cand_ns.clone())).filter(|t| !t.1.is_empty()).collect();
            let cells: Vec<Vec<f64>> = if types.is_empty() { vec![logs(&p.ratios)] } else { types.iter().map(|t| t.1.clone()).collect() };
            let mut st = blank_stat(p.id);
            (st.old_size, st.new_size, st.old_hash, st.new_hash) = (p.yard_size, p.size, p.yard_hash, p.hash);
            (st.old_quality, st.new_quality) = (p.yard_quality, p.quality);
            (st.old_spread, st.new_spread, st.old_batches, st.new_batches) = (crate::bench::spread(&p.yard_ns), crate::bench::spread(&p.ns_per_iter), p.yard_ns.len(), p.ns_per_iter.len());
            (st.old_q, st.new_q, st.ratio_q, st.rounds) = (quantiles(&p.yard_ns), quantiles(&p.ns_per_iter), quantiles(&p.ratios), p.ratios.len());
            PointIn { id: p.id, samples: Samples::Paired { base: p.yard_median(), cells }, stat: st, types }
        })
        .collect();
    finish(ins, weights, resamples, seed, true)
}

/// The weights, the bootstrap, and the report, for either kind of samples.
fn finish(mut ins: Vec<PointIn>, weights: Option<&BTreeMap<u64, Row>>, resamples: usize, seed: u64, paired: bool) -> Stats {
    let ids: Vec<u64> = ins.iter().map(|p| p.id).collect();
    let weighted = weights.is_some();
    if ins.is_empty() {
        // nothing to compare: no estimate (`weighted_verdict` rejects), and no NaN in the record
        return Stats { method: if weighted { "weighted" } else { "summed" }.into(), paired, gain: 0.0, lo: 0.0, hi: 0.0, confidence: CONFIDENCE, resamples, points: Vec::new(), classes: Vec::new(), interval: INTERVAL.into(), samples: 0 };
    }
    let mut buf = Vec::new();
    let base: Vec<(f64, f64)> = ins.iter().map(|p| p.samples.eval(None, &mut buf)).collect();
    let resolved = match weights {
        Some(rows) => resolve_weights(&ids, rows),
        None => {
            let total: f64 = base.iter().map(|b| b.0).sum();
            ids.iter().zip(&base).map(|(id, b)| (*id, (format!("point {id}"), if total > 0.0 { b.0 / total } else { 0.0 }))).collect()
        }
    };
    let w: Vec<f64> = ids.iter().map(|id| resolved.get(id).map(|x| x.1).unwrap_or(0.0)).collect();
    let class: Vec<String> = ids.iter().map(|id| resolved.get(id).map(|x| x.0.clone()).unwrap_or_default()).collect();
    // a class whose points all weigh nothing has no estimate (0/0): it is left out of the classes (its points stay,
    // with weight 0)
    let mut classes: Vec<String> = class.iter().enumerate().filter(|(i, _)| w[*i] > 0.0).map(|(_, c)| c.clone()).collect();
    classes.sort();
    classes.dedup();

    // overall ln ratio and per class, from per-point (base, ln ratio)
    let eval = |pts: &[(f64, f64)]| -> (f64, Vec<f64>) {
        let overall = if weighted {
            pts.iter().zip(&w).map(|((_, l), w)| w * l).sum::<f64>()
        } else {
            let (so, sn): (f64, f64) = pts.iter().fold((0.0, 0.0), |a, (b, l)| (a.0 + b, a.1 + b * l.exp()));
            (sn / so).ln()
        };
        let per_class = classes
            .iter()
            .map(|c| {
                let (mut a, mut b) = (0.0, 0.0);
                for (i, (_, l)) in pts.iter().enumerate() {
                    if &class[i] == c {
                        a += w[i] * l;
                        b += w[i];
                    }
                }
                if b > 0.0 {
                    a / b
                } else {
                    f64::NAN
                }
            })
            .collect();
        (overall, per_class)
    };
    let (l0, c0) = eval(&base);

    let mut rng = Rng(seed);
    let (mut lb, mut cb, mut pb) = (Vec::with_capacity(resamples), vec![Vec::with_capacity(resamples); classes.len()], vec![Vec::with_capacity(resamples); ins.len()]);
    // per point and type, the resampled mean ln ratio
    let mut tb: Vec<Vec<Vec<f64>>> = ins.iter().map(|p| vec![Vec::with_capacity(resamples); p.types.len()]).collect();
    let mut cur = vec![(0.0, 0.0); ins.len()];
    for _ in 0..resamples {
        for (k, p) in ins.iter().enumerate() {
            cur[k] = p.samples.eval(Some(&mut rng), &mut buf);
        }
        let (l, cs) = eval(&cur);
        lb.push(l);
        for (v, x) in cb.iter_mut().zip(cs) {
            v.push(x);
        }
        for (v, (_, l)) in pb.iter_mut().zip(&cur) {
            v.push(*l);
        }
        for (k, p) in ins.iter().enumerate() {
            for (j, t) in p.types.iter().enumerate() {
                let n = t.1.len();
                let m = if n == 1 { t.1[0] } else { (0..n).map(|_| t.1[rng.below(n)]).sum::<f64>() / n as f64 };
                tb[k][j].push(m);
            }
        }
    }
    // gain bounds (lo, hi) from a ln-ratio statistic's resamples, `n` the fewest samples of its parts: the estimate
    // ∓ t(n - 1) × the bootstrap's standard deviation, corrected by sqrt(n / (n - 1)) for its shrinkage (the
    // bootstrap variance of a mean of n is (n - 1) / n of the textbook one). One sample: no spread, zero width
    // (`weighted_verdict` needs `MIN_SAMPLES` anyway).
    let bounds = |mut v: Vec<f64>, x0: f64, n: usize| -> (f64, f64) {
        v.retain(|x| x.is_finite());
        if v.len() < 2 || n < 2 || !x0.is_finite() {
            return (1.0 - x0.exp(), 1.0 - x0.exp());
        }
        let mean = v.iter().sum::<f64>() / v.len() as f64;
        let sd = (v.iter().map(|x| (x - mean) * (x - mean)).sum::<f64>() / (v.len() - 1) as f64).sqrt();
        let half = t95(n - 1) * sd * (n as f64 / (n - 1) as f64).sqrt();
        (1.0 - (x0 + half).exp(), 1.0 - (x0 - half).exp())
    };
    let pn: Vec<usize> = ins.iter().map(|p| p.samples.n()).collect();
    // the fewest samples among the points that count (weighted: weight above 0)
    let npts = ins.len();
    let fewest = |pick: &dyn Fn(usize) -> bool| -> usize { (0..npts).filter(|&i| pick(i) && (!weighted || w[i] > 0.0)).map(|i| pn[i]).min().unwrap_or(0) };
    let samples = fewest(&|_| true);
    let (lo, hi) = bounds(lb, l0, samples);
    let mut points = Vec::new();
    for (k, p) in ins.iter_mut().enumerate() {
        let x0 = base[k].1;
        let (plo, phi) = bounds(std::mem::take(&mut pb[k]), x0, pn[k]);
        let mut st = p.stat.clone();
        st.class = class[k].clone();
        st.weight = w[k];
        st.old_ns = base[k].0;
        st.new_ns = base[k].0 * x0.exp();
        (st.gain, st.lo, st.hi) = (1.0 - x0.exp(), plo, phi);
        for (j, t) in p.types.iter().enumerate() {
            let t0 = t.1.iter().sum::<f64>() / t.1.len() as f64;
            let (tlo, thi) = bounds(std::mem::take(&mut tb[k][j]), t0, t.1.len());
            st.types.push(TypeStat { machine_type: t.0.clone(), rounds: t.1.len(), gain: 1.0 - t0.exp(), lo: tlo, hi: thi, yard_q: quantiles(&t.2), cand_q: quantiles(&t.3) });
        }
        points.push(st);
    }
    let classes_out = if weighted {
        classes
            .iter()
            .enumerate()
            .map(|(k, c)| {
                let (clo, chi) = bounds(cb[k].clone(), c0[k], fewest(&|i| &class[i] == c));
                ClassStat { class: c.clone(), weight: (0..ids.len()).filter(|&i| &class[i] == c).map(|i| w[i]).sum(), gain: 1.0 - c0[k].exp(), lo: clo, hi: chi }
            })
            .collect()
    } else {
        Vec::new()
    };
    Stats { method: if weighted { "weighted" } else { "summed" }.into(), paired, gain: 1.0 - l0.exp(), lo, hi, confidence: CONFIDENCE, resamples, points, classes: classes_out, interval: INTERVAL.into(), samples }
}

fn pct(x: f64) -> String {
    format!("{:+.2}%", x * 100.0)
}

impl Stats {
    /// One line: the overall gain with its interval.
    pub fn line(&self) -> String {
        format!("{} gain {} [{}, {}] ({:.0}% one-sided, {} points)", self.method, pct(self.gain), pct(self.lo), pct(self.hi), self.confidence * 100.0, self.points.len())
    }
    /// The per-point table.
    pub fn table(&self) -> String {
        let mut s = String::from("point  class            weight        old          new       gain   interval\n");
        for p in &self.points {
            s.push_str(&format!(
                "{:<6} {:<14} {:>8.3} {:>12} {:>12} {:>9}   [{}, {}]\n",
                p.id,
                p.class.chars().take(14).collect::<String>(),
                p.weight,
                crate::bench::fmt_ns(p.old_ns),
                crate::bench::fmt_ns(p.new_ns),
                pct(p.gain),
                pct(p.lo),
                pct(p.hi)
            ));
        }
        s
    }
    /// Does the interval contain `bar`: more batches could change a verdict on it.
    pub fn straddles(&self, bar: f64) -> bool {
        self.lo < bar && self.hi >= bar
    }
    /// Could more samples turn a rejection on `bar` into an acceptance: the interval contains it, or there were too
    /// few samples to decide and the estimate clears it.
    pub fn more_samples_could_pass(&self, bar: f64) -> bool {
        self.straddles(bar) || (self.samples < MIN_SAMPLES && self.gain >= bar)
    }
}

/// `--judge weighted`: accepted iff no point's size grew, no class is slower with
/// confidence by more than `class_slack` (its gain's upper bound below
/// `-class_slack`), and the overall gain's lower bound is at least `threshold`.
/// `Ok(gain)` or `Err(why)`.
pub fn weighted_verdict(s: &Stats, threshold: f64, class_slack: f64) -> Result<f64, String> {
    weighted_verdict_at(s, threshold, class_slack, CONFIDENCE)
}

/// `weighted_verdict` with the overall gain's lower bound at `confidence` (0.95 or 0.975; the class guard stays at
/// `CONFIDENCE`): `REMEASURE_CONFIDENCE` for the second look at a borderline result.
pub fn weighted_verdict_at(s: &Stats, threshold: f64, class_slack: f64, confidence: f64) -> Result<f64, String> {
    if s.points.is_empty() {
        return Err("no points to compare".into());
    }
    // records of older versions carry no count: their samples are in the points
    let samples = if s.interval.is_empty() { s.points.iter().map(|p| if p.rounds > 0 { p.rounds } else { p.old_batches.min(p.new_batches) }).min().unwrap_or(0) } else { s.samples };
    if samples < MIN_SAMPLES {
        return Err(format!("too few samples to decide: {samples} per side (at least {MIN_SAMPLES}: more --batches, or paired more --rounds); {}", s.line()));
    }
    for p in &s.points {
        if let (Some(o), Some(n)) = (p.old_size, p.new_size) {
            if n > o {
                return Err(format!("output grew at point {}: {o} → {n} bytes", p.id));
            }
        }
        if p.old_size.is_some() && p.new_size.is_none() {
            return Err(format!("point {} no longer reports its output size", p.id));
        }
    }
    // per class when weighted; per point when summed (each point is its own class there)
    let groups: Vec<(String, f64, f64)> = if s.classes.is_empty() { s.points.iter().map(|p| (format!("point {}", p.id), p.gain, p.hi)).collect() } else { s.classes.iter().map(|c| (format!("class {}", c.class), c.gain, c.hi)).collect() };
    for (name, gain, hi) in &groups {
        // slower with confidence: even the optimistic bound is a loss beyond the slack
        if *hi < -class_slack {
            return Err(format!("{name} slower: {} (upper bound {}, allowed -{:.1}%)", pct(*gain), pct(*hi), class_slack * 100.0));
        }
    }
    // the lower bound at `confidence`: the t interval's half-width scales with the quantile
    let lo = if confidence > s.confidence && s.interval == INTERVAL && samples >= 2 {
        let x0 = (1.0 - s.gain).ln();
        let half = ((1.0 - s.lo).ln() - x0) * t_quantile(confidence, samples - 1) / t_quantile(s.confidence, samples - 1);
        1.0 - (x0 + half).exp()
    } else {
        s.lo
    };
    if lo >= threshold {
        Ok(s.gain)
    } else if confidence > s.confidence {
        Err(format!("not faster with confidence: {} (lower bound {} at {:.1}%, the re-measure's level), bar {:.2}%", s.line(), pct(lo), confidence * 100.0, threshold * 100.0))
    } else {
        Err(format!("not faster with confidence: {}, bar {:.2}%", s.line(), threshold * 100.0))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn pt(id: u64, size: Option<u64>, ns: &[f64]) -> Point {
        let mut s = ns.to_vec();
        s.sort_by(|a, b| a.total_cmp(b));
        Point { id, ns_per_iter: ns.to_vec(), median_ns: s[s.len() / 2], min_ns: s[0], max_ns: s[s.len() - 1], iters_per_batch: 1, size, ..Default::default() }
    }
    fn m(points: Vec<Point>) -> Measurement {
        Measurement { ns_per_iter: vec![], median_ns: points.iter().map(|p| p.median_ns).sum(), min_ns: 0.0, max_ns: 0.0, iters_per_batch: 1, total_secs: 0.0, points, ..Default::default() }
    }

    #[test]
    fn weights_parse_and_resolve() {
        let rows = parse_weights("point\tclass\tweight\n# comment\n1\ta\n2\ta\n3\tb\n4\tb\t0\n").unwrap();
        assert_eq!(rows[&4].weight, Some(0.0));
        let w = resolve_weights(&[1, 2, 3, 4, 5], &rows);
        // classes a, b, `point 5` weigh 1 each; a splits in two; b's free point takes all of it
        assert!((w[&1].1 - 1.0 / 6.0).abs() < 1e-12 && (w[&3].1 - 1.0 / 3.0).abs() < 1e-12 && w[&4].1 == 0.0);
        assert_eq!(w[&5].0, "point 5");
        assert!((w.values().map(|x| x.1).sum::<f64>() - 1.0).abs() < 1e-12);
        assert!(parse_weights("x\ta\n").is_err());
        assert!(parse_weights("1\n").is_err());
        assert!(parse_weights("1\ta\n1\tb\n").unwrap_err().contains("listed twice"));
        assert!(weight_warnings(&rows).is_empty());
        let heavy = parse_weights("1\ta\t0.7\n2\ta\t0.6\n3\ta\n").unwrap();
        assert_eq!(weight_warnings(&heavy).len(), 1);
    }

    #[test]
    fn summed_gain_and_intervals() {
        let old = m(vec![pt(1, None, &[100.0, 101.0, 99.0, 100.0, 100.5]), pt(2, None, &[10.0, 10.1, 9.9, 10.0, 10.0])]);
        let new = m(vec![pt(1, None, &[80.0, 81.0, 79.0, 80.0, 80.5]), pt(2, None, &[10.0, 10.1, 9.9, 10.0, 10.0])]);
        let s = compare(&old, &new, None);
        assert_eq!(s.method, "summed");
        assert!((s.gain - 20.0 / 110.0).abs() < 1e-9, "{}", s.gain);
        assert!(s.lo <= s.gain && s.gain <= s.hi && s.lo > 0.15, "{s:?}");
        assert!((s.points[0].gain - 0.2).abs() < 1e-9 && s.points[1].gain.abs() < 1e-9);
        // weights are the old time shares
        assert!((s.points[0].weight - 100.0 / 110.0).abs() < 1e-9);
        assert!(weighted_verdict(&s, 0.03, CLASS_SLACK).is_ok());
        // deterministic: the same seed, the same interval
        let t = compare(&old, &new, None);
        assert_eq!((s.lo, s.hi), (t.lo, t.hi));
    }

    #[test]
    fn noise_widens_the_interval_and_identical_code_straddles_zero() {
        let old = m(vec![pt(1, None, &[100.0, 120.0, 90.0, 110.0, 95.0])]);
        let new = m(vec![pt(1, None, &[95.0, 115.0, 100.0, 105.0, 120.0])]);
        let s = compare(&old, &new, None);
        assert!(s.lo < 0.0 && s.hi > 0.0, "{s:?}");
        assert!(weighted_verdict(&s, 0.03, CLASS_SLACK).is_err());
        assert!(s.straddles(0.0));
    }

    #[test]
    fn weighted_classes_guard() {
        let rows = parse_weights("1\tfast\n2\tfast\n3\tslow\n").unwrap();
        let tight = |x: f64| [x, x * 1.001, x * 0.999, x, x];
        let old = m(vec![pt(1, None, &tight(100.0)), pt(2, None, &tight(100.0)), pt(3, None, &tight(100.0))]);
        // class fast 30% faster, class slow 10% slower: the overall gain is positive, the guard rejects
        let new = m(vec![pt(1, None, &tight(70.0)), pt(2, None, &tight(70.0)), pt(3, None, &tight(110.0))]);
        let s = compare(&old, &new, Some(&rows));
        assert_eq!(s.method, "weighted");
        assert_eq!(s.classes.len(), 2);
        assert!(s.gain > 0.03, "{}", s.gain);
        let e = weighted_verdict(&s, 0.03, CLASS_SLACK).unwrap_err();
        assert!(e.contains("class slow slower"), "{e}");
        // within the slack: accepted
        let new = m(vec![pt(1, None, &tight(70.0)), pt(2, None, &tight(70.0)), pt(3, None, &tight(100.5))]);
        assert!(weighted_verdict(&compare(&old, &new, Some(&rows)), 0.03, CLASS_SLACK).is_ok());
    }

    #[test]
    fn a_class_of_zero_weight_has_no_estimate_and_no_nan() {
        // class b's only point weighs 0: the class is left out of the classes, the point stays with weight 0
        let rows = parse_weights("1\ta\n2\tb\t0\n").unwrap();
        let old = m(vec![pt(1, None, &[100.0, 101.0, 99.0, 100.0, 100.5]), pt(2, None, &[10.0, 10.1, 9.9, 10.0, 10.0])]);
        let new = m(vec![pt(1, None, &[80.0, 81.0, 79.0, 80.0, 80.5]), pt(2, None, &[20.0, 20.1, 19.9, 20.0, 20.0])]);
        let s = compare(&old, &new, Some(&rows));
        assert_eq!(s.classes.iter().map(|c| c.class.as_str()).collect::<Vec<_>>(), vec!["a"]);
        assert_eq!(s.points.len(), 2);
        assert_eq!(s.points[1].weight, 0.0);
        let text = serde_json::to_string(&s).unwrap();
        let v: serde_json::Value = serde_json::from_str(&text).unwrap();
        assert!(v["gain"].is_number() && v["classes"][0]["gain"].is_number() && v["points"][1]["gain"].is_number(), "{text}");
        let back: Stats = serde_json::from_str(&text).unwrap();
        assert!((back.gain - 0.2).abs() < 1e-9);
        // a point without samples on one side is left out; nothing to compare gives zeros, not NaN
        let empty = m(vec![Point { id: 1, ..Default::default() }]);
        let s = compare(&empty, &new, None);
        assert!(s.points.is_empty() && s.gain == 0.0 && s.lo == 0.0);
        assert!(weighted_verdict(&s, 0.03, CLASS_SLACK).is_err());
        // an empty paired side gives zero times, never ±∞
        let side = crate::bench::Measurement { paired: true, points: vec![Point { id: 1, ratios: vec![1.0], ..Default::default() }], ..Default::default() }.side(true);
        assert!(side.min_ns.is_finite() && side.median_ns.is_finite());
    }

    #[test]
    fn sizes_may_not_grow() {
        let old = m(vec![pt(1, Some(100), &[10.0; 5]), pt(2, Some(100), &[10.0; 5])]);
        let new = m(vec![pt(1, Some(101), &[5.0; 5]), pt(2, Some(100), &[5.0; 5])]);
        assert!(weighted_verdict(&compare(&old, &new, None), 0.03, CLASS_SLACK).unwrap_err().contains("output grew at point 1"));
    }

    #[test]
    fn paired_statistics_cancel_drift() {
        use crate::bench::{PairedPoint, PairedResult, TypeRounds};
        // the machine drifts 2x over the rounds; the candidate is 10% faster in every round
        let yard = vec![100.0, 150.0, 200.0, 120.0, 180.0];
        let cand: Vec<f64> = yard.iter().map(|y| y * 0.9).collect();
        let r = PairedResult { points: vec![PairedPoint { id: 1, yard_ns: yard.clone(), cand_ns: cand, size: Some(5), yard_size: Some(5), hash: Some(7), yard_hash: Some(7), ..Default::default() }], ..Default::default() };
        let m = crate::bench::paired_measurement(&r, 0.0).unwrap();
        let s = compare_paired(&m, None);
        assert!(s.paired);
        assert!((s.gain - 0.1).abs() < 1e-9 && (s.lo - 0.1).abs() < 1e-9, "{s:?}");
        let p = &s.points[0];
        assert_eq!((p.rounds, p.old_hash, p.new_hash), (5, Some(7), Some(7)));
        assert_eq!(p.old_q.unwrap()[0], 100.0);
        assert_eq!(p.old_q.unwrap()[4], 200.0);
        assert!(weighted_verdict(&s, 0.03, CLASS_SLACK).is_ok());
        // unpaired, the same numbers are noise
        let u = compare(&m.side(true), &m.side(false), None);
        assert!(u.lo < 0.03, "{u:?}");
        // machine types: each its own interval; types count equally
        let mut types = BTreeMap::new();
        types.insert("fast".to_string(), TypeRounds { yard_ns: vec![10.0, 10.1, 9.9], cand_ns: vec![8.0, 8.1, 7.9] });
        types.insert("slow".to_string(), TypeRounds { yard_ns: vec![20.0, 20.2, 19.8], cand_ns: vec![20.0, 20.2, 19.8] });
        let r = PairedResult { points: vec![PairedPoint { id: 2, types, ..Default::default() }], ..Default::default() };
        let s = compare_paired(&crate::bench::paired_measurement(&r, 0.0).unwrap(), None);
        let p = &s.points[0];
        assert_eq!(p.types.len(), 2);
        assert!((p.types[0].gain - 0.2).abs() < 1e-3 && p.types[1].gain.abs() < 1e-9, "{:?}", p.types);
        assert!((p.gain - (1.0 - 0.8f64.sqrt())).abs() < 1e-3, "{}", p.gain);
        let v = serde_json::to_value(&s).unwrap();
        assert_eq!(v["points"][0]["types"][0]["machine_type"], "fast");
        assert!(v["points"][0]["types"][0]["yard_q"].is_array());
    }

    /// A paired measurement of one point whose candidate's ln ratio per round is N(ln(1 - gain), sd²).
    fn sim_paired(rng: &mut Rng, rounds: usize, gain: f64, sd: f64) -> Measurement {
        use crate::bench::{PairedPoint, PairedResult};
        let normal = |rng: &mut Rng| {
            // Box-Muller
            let (u, v) = (((rng.next() >> 11) as f64 + 0.5) / (1u64 << 53) as f64, ((rng.next() >> 11) as f64) / (1u64 << 53) as f64);
            (-2.0 * u.ln()).sqrt() * (2.0 * std::f64::consts::PI * v).cos()
        };
        let yard: Vec<f64> = (0..rounds).map(|_| 1000.0 * (1.0 + 0.3 * normal(rng)).abs().max(0.1)).collect();
        let cand: Vec<f64> = yard.iter().map(|y| y * ((1.0 - gain).ln() + sd * normal(rng)).exp()).collect();
        crate::bench::paired_measurement(&PairedResult { points: vec![PairedPoint { id: 1, yard_ns: yard, cand_ns: cand, ..Default::default() }], ..Default::default() }, 0.0).unwrap()
    }

    #[test]
    fn the_weighted_judge_keeps_its_nominal_level_at_the_bar() {
        // a true gain exactly at the bar must be accepted at most ~5% of the time: once at the default 3 rounds,
        // and over the whole protocol (a borderline result re-measured with twice the rounds and pooled)
        let (bar, trials) = (0.03, 600);
        let mut rng = Rng(0x5eed);
        let (mut once, mut protocol) = (0, 0);
        for _ in 0..trials {
            let m = sim_paired(&mut rng, 3, bar, 0.02);
            let s = compare_paired_with(&m, None, 500, rng.next());
            let first = weighted_verdict(&s, bar, CLASS_SLACK);
            once += first.is_ok() as usize;
            let accepted = match first {
                Ok(_) => true,
                Err(_) if s.more_samples_could_pass(bar) => {
                    let pooled = crate::bench::pool(&m, &sim_paired(&mut rng, 6, bar, 0.02));
                    weighted_verdict_at(&compare_paired_with(&pooled, None, 500, rng.next()), bar, CLASS_SLACK, REMEASURE_CONFIDENCE).is_ok()
                }
                Err(_) => false,
            };
            protocol += accepted as usize;
        }
        let (r1, r2) = (once as f64 / trials as f64, protocol as f64 / trials as f64);
        eprintln!("false accepts at the bar: {r1:.3} once, {r2:.3} with the re-measure");
        assert!(r1 <= 0.07, "one look: {r1}");
        assert!(r2 <= 0.07, "with the pooled re-measure: {r2}");
        // and a real gain well above the bar is still found
        let mut found = 0;
        for _ in 0..100 {
            let s = compare_paired_with(&sim_paired(&mut rng, 3, 0.10, 0.02), None, 500, rng.next());
            found += weighted_verdict(&s, bar, CLASS_SLACK).is_ok() as usize;
        }
        assert!(found >= 80, "power at a 10% gain: {found}/100");
    }

    #[test]
    fn too_few_samples_never_accept() {
        // one batch per side: no spread to speak of, so no verdict on it, however large the gain looks
        let old = m(vec![pt(1, None, &[100.0])]);
        let new = m(vec![pt(1, None, &[96.0])]);
        let s = compare(&old, &new, None);
        assert_eq!(s.samples, 1);
        let e = weighted_verdict(&s, 0.03, CLASS_SLACK).unwrap_err();
        assert!(e.contains("too few samples"), "{e}");
        assert!(s.more_samples_could_pass(0.03));
        assert_eq!(t95(2), 2.920);
        assert!((t95(1000) - 1.646).abs() < 0.001);
    }

    #[test]
    fn a_plain_workload_is_point_zero() {
        let single = |ns: &[f64]| Measurement { ns_per_iter: ns.to_vec(), median_ns: ns[ns.len() / 2], min_ns: 0.0, max_ns: 0.0, iters_per_batch: 1, total_secs: 0.0, points: vec![], ..Default::default() };
        let s = compare(&single(&[100.0; 5]), &single(&[50.0; 5]), None);
        assert_eq!(s.points.len(), 1);
        assert_eq!(s.points[0].id, 0);
        assert!((s.gain - 0.5).abs() < 1e-12 && (s.lo - 0.5).abs() < 1e-12);
    }
}
