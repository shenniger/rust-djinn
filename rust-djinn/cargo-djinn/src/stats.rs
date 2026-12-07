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
//! Intervals come from a bootstrap: the batches of every point and side are
//! resampled with replacement, `RESAMPLES` times, from a fixed seed, and the
//! statistic recomputed; the bounds are the one-sided `CONFIDENCE` quantiles
//! (5% and 95%). Batches are independent here (the runner times the two
//! sides apart), so the interval reflects the batch-to-batch noise of both.
//!
//! `weighted_verdict` is the acceptance rule `--judge weighted` uses: the
//! lower bound of the overall gain must clear the bar, and no class may be
//! slower with confidence by more than the class slack. Sizes, where the
//! workload reports them, may not grow at any point.

use crate::bench::{Measurement, Point};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

pub const RESAMPLES: usize = 2000;
pub const SEED: u64 = 0x6a09_e667_f3bc_c908;
/// One-sided.
pub const CONFIDENCE: f64 = 0.95;
/// `--class-slack`: a class slower with confidence by more than this rejects (`--judge weighted`).
pub const CLASS_SLACK: f64 = 0.01;
/// The crate's weights file, in the crate directory.
pub const WEIGHTS_FILE: &str = "bench-weights.tsv";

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
        out.insert(id, Row { class, weight });
    }
    Ok(out)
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

/// One point compared.
#[derive(Serialize, Deserialize, Clone, Debug)]
pub struct PointStat {
    pub id: u64,
    pub class: String,
    /// normalised weight in the overall gain (summed: the point's share of the old summed time)
    pub weight: f64,
    pub old_ns: f64,
    pub new_ns: f64,
    pub old_size: Option<u64>,
    pub new_size: Option<u64>,
    /// `1 - new / old`, and its one-sided bounds
    pub gain: f64,
    pub lo: f64,
    pub hi: f64,
    /// the batches' interquartile spread over the median, per side
    pub old_spread: f64,
    pub new_spread: f64,
    pub old_batches: usize,
    pub new_batches: usize,
}

/// One class compared (weighted only).
#[derive(Serialize, Deserialize, Clone, Debug)]
pub struct ClassStat {
    pub class: String,
    pub weight: f64,
    pub gain: f64,
    pub lo: f64,
    pub hi: f64,
}

/// The comparison of two measurements.
#[derive(Serialize, Deserialize, Clone, Debug)]
pub struct Stats {
    /// `summed` or `weighted`
    pub method: String,
    /// overall gain and its one-sided bounds
    pub gain: f64,
    pub lo: f64,
    pub hi: f64,
    pub confidence: f64,
    pub resamples: usize,
    pub points: Vec<PointStat>,
    pub classes: Vec<ClassStat>,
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
    vec![Point { id: 0, ns_per_iter: m.ns_per_iter.clone(), median_ns: m.median_ns, min_ns: m.min_ns, max_ns: m.max_ns, iters_per_batch: m.iters_per_batch, size: None }]
}

/// Compare `new` against `old`. `weights`: the weights file's rows (weighted), or
/// `None` (summed). Points present on one side only are left out.
pub fn compare(old: &Measurement, new: &Measurement, weights: Option<&BTreeMap<u64, Row>>) -> Stats {
    compare_with(old, new, weights, RESAMPLES, SEED)
}

pub fn compare_with(old: &Measurement, new: &Measurement, weights: Option<&BTreeMap<u64, Row>>, resamples: usize, seed: u64) -> Stats {
    let (op, np) = (points_of(old), points_of(new));
    let pairs: Vec<(&Point, &Point)> = op.iter().filter_map(|o| np.iter().find(|n| n.id == o.id).map(|n| (o, n))).collect();
    let batches = |p: &Point| -> Vec<f64> {
        let v: Vec<f64> = p.ns_per_iter.iter().copied().filter(|x| x.is_finite() && *x > 0.0).collect();
        if v.is_empty() && p.median_ns > 0.0 {
            vec![p.median_ns]
        } else {
            v
        }
    };
    let sides: Vec<(Vec<f64>, Vec<f64>)> = pairs.iter().map(|(o, n)| (batches(o), batches(n))).collect();
    let ids: Vec<u64> = pairs.iter().map(|(o, _)| o.id).collect();
    let weighted = weights.is_some();
    let resolved = match weights {
        Some(rows) => resolve_weights(&ids, rows),
        None => {
            let total: f64 = sides.iter().map(|(o, _)| median(&mut o.clone())).sum();
            ids.iter().zip(&sides).map(|(id, (o, _))| (*id, (format!("point {id}"), if total > 0.0 { median(&mut o.clone()) / total } else { 0.0 }))).collect()
        }
    };
    let w: Vec<f64> = ids.iter().map(|id| resolved.get(id).map(|x| x.1).unwrap_or(0.0)).collect();
    let class: Vec<String> = ids.iter().map(|id| resolved.get(id).map(|x| x.0.clone()).unwrap_or_default()).collect();
    let mut classes: Vec<String> = class.clone();
    classes.sort();
    classes.dedup();

    // the statistics from per-point medians (old, new): overall ln ratio, per class ln ratio
    let eval = |meds: &[(f64, f64)]| -> (f64, Vec<f64>) {
        let overall = if weighted {
            meds.iter().zip(&w).map(|((o, n), w)| w * (n / o).ln()).sum::<f64>()
        } else {
            let (so, sn): (f64, f64) = meds.iter().fold((0.0, 0.0), |a, (o, n)| (a.0 + o, a.1 + n));
            (sn / so).ln()
        };
        let per_class = classes
            .iter()
            .map(|c| {
                let (mut a, mut b) = (0.0, 0.0);
                for (i, (o, n)) in meds.iter().enumerate() {
                    if &class[i] == c {
                        a += w[i] * (n / o).ln();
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
    let base: Vec<(f64, f64)> = sides.iter().map(|(o, n)| (median(&mut o.clone()), median(&mut n.clone()))).collect();
    let (l0, c0) = eval(&base);

    let mut rng = Rng(seed);
    let (mut lb, mut cb, mut pb) = (Vec::with_capacity(resamples), vec![Vec::with_capacity(resamples); classes.len()], vec![Vec::with_capacity(resamples); sides.len()]);
    let mut buf = Vec::new();
    let mut draw = |v: &[f64], rng: &mut Rng| -> f64 {
        if v.len() == 1 {
            return v[0];
        }
        buf.clear();
        buf.extend((0..v.len()).map(|_| v[rng.below(v.len())]));
        median(&mut buf)
    };
    let mut meds = vec![(0.0, 0.0); sides.len()];
    for _ in 0..resamples {
        for (k, (o, n)) in sides.iter().enumerate() {
            meds[k] = (draw(o, &mut rng), draw(n, &mut rng));
        }
        let (l, cs) = eval(&meds);
        lb.push(l);
        for (v, x) in cb.iter_mut().zip(cs) {
            v.push(x);
        }
        for (v, (o, n)) in pb.iter_mut().zip(&meds) {
            v.push((n / o).ln());
        }
    }
    // gain bounds (lo, hi) from a ln-ratio statistic's resamples
    let bounds = |mut v: Vec<f64>, x0: f64| -> (f64, f64) {
        v.retain(|x| x.is_finite());
        v.sort_by(|a, b| a.total_cmp(b));
        if v.is_empty() {
            return (1.0 - x0.exp(), 1.0 - x0.exp());
        }
        let (llo, lhi) = (quantile(&v, 1.0 - CONFIDENCE).min(x0), quantile(&v, CONFIDENCE).max(x0));
        (1.0 - lhi.exp(), 1.0 - llo.exp())
    };
    let (lo, hi) = bounds(lb, l0);
    let points = pairs
        .iter()
        .enumerate()
        .map(|(k, (o, n))| {
            let x0 = (base[k].1 / base[k].0).ln();
            let (plo, phi) = bounds(pb[k].clone(), x0);
            PointStat {
                id: o.id,
                class: class[k].clone(),
                weight: w[k],
                old_ns: base[k].0,
                new_ns: base[k].1,
                old_size: o.size,
                new_size: n.size,
                gain: 1.0 - x0.exp(),
                lo: plo,
                hi: phi,
                old_spread: crate::bench::spread(&sides[k].0),
                new_spread: crate::bench::spread(&sides[k].1),
                old_batches: sides[k].0.len(),
                new_batches: sides[k].1.len(),
            }
        })
        .collect();
    let classes_out = if weighted {
        classes
            .iter()
            .enumerate()
            .map(|(k, c)| {
                let (clo, chi) = bounds(cb[k].clone(), c0[k]);
                ClassStat { class: c.clone(), weight: (0..ids.len()).filter(|&i| &class[i] == c).map(|i| w[i]).sum(), gain: 1.0 - c0[k].exp(), lo: clo, hi: chi }
            })
            .collect()
    } else {
        Vec::new()
    };
    Stats { method: if weighted { "weighted" } else { "summed" }.into(), gain: 1.0 - l0.exp(), lo, hi, confidence: CONFIDENCE, resamples, points, classes: classes_out }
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
}

/// `--judge weighted`: accepted iff no point's size grew, no class is slower with
/// confidence by more than `class_slack` (its gain's upper bound below
/// `-class_slack`), and the overall gain's lower bound is at least `threshold`.
/// `Ok(gain)` or `Err(why)`.
pub fn weighted_verdict(s: &Stats, threshold: f64, class_slack: f64) -> Result<f64, String> {
    if s.points.is_empty() {
        return Err("no points to compare".into());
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
    if s.lo >= threshold {
        Ok(s.gain)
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
        Point { id, ns_per_iter: ns.to_vec(), median_ns: s[s.len() / 2], min_ns: s[0], max_ns: s[s.len() - 1], iters_per_batch: 1, size }
    }
    fn m(points: Vec<Point>) -> Measurement {
        Measurement { ns_per_iter: vec![], median_ns: points.iter().map(|p| p.median_ns).sum(), min_ns: 0.0, max_ns: 0.0, iters_per_batch: 1, total_secs: 0.0, points }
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
    fn sizes_may_not_grow() {
        let old = m(vec![pt(1, Some(100), &[10.0; 5]), pt(2, Some(100), &[10.0; 5])]);
        let new = m(vec![pt(1, Some(101), &[5.0; 5]), pt(2, Some(100), &[5.0; 5])]);
        assert!(weighted_verdict(&compare(&old, &new, None), 0.03, CLASS_SLACK).unwrap_err().contains("output grew at point 1"));
    }

    #[test]
    fn a_plain_workload_is_point_zero() {
        let single = |ns: &[f64]| Measurement { ns_per_iter: ns.to_vec(), median_ns: ns[ns.len() / 2], min_ns: 0.0, max_ns: 0.0, iters_per_batch: 1, total_secs: 0.0, points: vec![] };
        let s = compare(&single(&[100.0; 5]), &single(&[50.0; 5]), None);
        assert_eq!(s.points.len(), 1);
        assert_eq!(s.points[0].id, 0);
        assert!((s.gain - 0.5).abs() < 1e-12 && (s.lo - 0.5).abs() < 1e-12);
    }
}
