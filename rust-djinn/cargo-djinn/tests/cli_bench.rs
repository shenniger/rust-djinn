//! `cargo djinn bench --json` and `bench --paired --against DIR --json`, here and through a bench wrapper, on a tiny
//! crate with two solutions (no verifier needed: bench builds the crate with the solution as it is).

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

fn bin() -> &'static str {
    env!("CARGO_BIN_EXE_cargo-djinn")
}

const SLOW: &str = "pub fn work(n: usize) -> usize { let mut s = 0usize; for i in 0..n * 4000 { s = s.wrapping_add(std::hint::black_box(i) % 7); } s }\n";
const FAST: &str = "pub fn work(n: usize) -> usize { let mut s = 0usize; for i in 0..n * 400 { s = s.wrapping_add(std::hint::black_box(i) % 7); } s }\n";

/// A crate whose workload has two points, sizes and an output hash; its solution is `FAST`, `slow/` holds `SLOW`.
fn crate_dir(name: &str) -> PathBuf {
    crate_with(name, "pub fn workload(id: usize) -> usize { crate::solution::work(id); 100 * id }\npub fn output_hash(id: usize) -> u64 { 0xabcd0000 + id as u64 }\n", "", "")
}

/// The same crate with its own bench module, and lines appended to the two solutions.
fn crate_with(name: &str, bench: &str, fast_extra: &str, slow_extra: &str) -> PathBuf {
    let d = std::env::temp_dir().join(format!("djinn-cli-bench-{name}-{}", std::process::id()));
    let _ = fs::remove_dir_all(&d);
    fs::create_dir_all(d.join("src")).unwrap();
    fs::create_dir_all(d.join("djinn").join("solution")).unwrap();
    fs::create_dir_all(d.join("slow")).unwrap();
    fs::write(d.join("Cargo.toml"), "[package]\nname = \"benchy\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[package.metadata.djinn]\nnamespace = \"Benchy\"\nbench = \"bench::workload\"\nbench_points = [1, 2]\n\n[workspace]\n").unwrap();
    fs::write(d.join("src").join("lib.rs"), "#[path = \"../djinn/solution/mod.rs\"]\npub mod solution;\npub mod bench;\n").unwrap();
    fs::write(d.join("src").join("bench.rs"), bench).unwrap();
    fs::write(d.join("djinn").join("solution").join("mod.rs"), format!("{FAST}{fast_extra}")).unwrap();
    fs::write(d.join("slow").join("mod.rs"), format!("{SLOW}{slow_extra}")).unwrap();
    d
}

fn run(dir: &Path, args: &[&str], env: &[(&str, &str)]) -> (i32, serde_json::Value, String) {
    let out = Command::new(bin()).arg("djinn").args(args).arg("--manifest-path").arg(dir.join("Cargo.toml")).envs(env.iter().copied()).env_remove("DJINN_BENCH_WRAPPER").output().unwrap();
    let err = String::from_utf8_lossy(&out.stderr).into_owned();
    let v = serde_json::from_slice(&out.stdout).unwrap_or_else(|e| panic!("not JSON ({e}): {}\n{err}", String::from_utf8_lossy(&out.stdout)));
    (out.status.code().unwrap_or(-1), v, err)
}

#[test]
fn bench_json_reports_samples_sizes_and_hashes() {
    let d = crate_dir("plain");
    let (c, v, err) = run(&d, &["bench", "--json", "--min-time", "0.2", "--batches", "3"], &[]);
    assert_eq!(c, 0, "{err}");
    assert_eq!((v["schema"].as_str(), v["paired"].as_bool()), (Some("cargo-djinn.bench/1"), Some(false)));
    let p = &v["measurement"]["points"];
    assert_eq!(p.as_array().unwrap().len(), 2);
    assert_eq!(p[1]["size"], 200);
    assert_eq!(p[1]["hash"], "00000000abcd0002");
    assert_eq!(p[0]["ns_per_iter"].as_array().unwrap().len(), 3);
    let _ = fs::remove_dir_all(&d);
}

#[test]
fn paired_against_a_directory_here_and_through_a_wrapper() {
    let d = crate_dir("paired");
    let slow = d.join("slow");
    let (c, v, err) = run(&d, &["bench", "--paired", "--against", slow.to_str().unwrap(), "--rounds", "2", "--min-time", "0.1", "--batches", "2", "--json"], &[]);
    assert_eq!(c, 0, "{err}");
    assert_eq!(v["paired"], true);
    let m = &v["measurement"];
    assert_eq!(m["paired"], true);
    let p = &m["points"][0];
    assert_eq!(p["ratios"].as_array().unwrap().len(), 2);
    assert_eq!(p["yard_ns"].as_array().unwrap().len(), 2);
    assert_eq!((p["hash"].as_str(), p["yard_hash"].as_str()), (Some("00000000abcd0001"), Some("00000000abcd0001")));
    let st = &v["stats"];
    assert_eq!(st["paired"], true);
    // ten times less work: far more than half the time saved
    assert!(st["gain"].as_f64().unwrap() > 0.5, "{st}");
    assert_eq!(st["points"][0]["rounds"], 2);
    assert!(st["points"][0]["ratio_q"].is_array());

    // the same job through a wrapper that hands it to `cargo djinn paired-job` and reports two machine types
    let w = d.join("wrap.sh");
    fs::write(
        &w,
        format!(
            "#!/bin/sh\necho \"$@\" >> {log}\n[ \"$1\" = --djinn-paired-job ] || exit 9\nr=$({bin} paired-job \"$2\") || exit 1\n# the one-type result, reported as two machine types\necho \"$r\" | sed -e 's/\"yard_ns\":\\(\\[[^]]*\\]\\),\"cand_ns\":\\(\\[[^]]*\\]\\)/\"types\":{{\"m1\":{{\"yard_ns\":\\1,\"cand_ns\":\\2}},\"m2\":{{\"yard_ns\":\\1,\"cand_ns\":\\2}}}}/g' | tee {out}.1\n",
            log = d.join("wrap.log").display(),
            bin = bin(),
            out = d.join("wrapped").display()
        ),
    )
    .unwrap();
    Command::new("chmod").arg("+x").arg(&w).status().unwrap();
    let (c, v, err) = run(&d, &["bench", "--paired", "--against", slow.to_str().unwrap(), "--rounds", "2", "--min-time", "0.1", "--batches", "2", "--json", "--bench-wrapper", w.to_str().unwrap()], &[]);
    assert_eq!(c, 0, "{err}\n{}", fs::read_to_string(d.join("wrapped.1")).unwrap_or_default());
    assert!(fs::read_to_string(d.join("wrap.log")).unwrap().starts_with("--djinn-paired-job "));
    let p = &v["measurement"]["points"][0];
    assert_eq!(p["types"].as_object().map(|o| o.len()), Some(2), "{p}");
    // two types of two rounds
    assert_eq!(p["ratios"].as_array().unwrap().len(), 4);
    let ts = &v["stats"]["points"][0]["types"];
    assert_eq!(ts.as_array().unwrap().len(), 2);
    assert_eq!(ts[1]["machine_type"], "m2");
    let _ = fs::remove_dir_all(&d);
}

#[test]
fn the_paired_build_slot_sees_the_whole_crate() {
    // a build script and a file read by `include_str!` outside `src/`: the slot must hold both, as the crate does
    let d = crate_with("slotfiles", "pub fn workload(id: usize) -> usize { crate::solution::work(id); crate::GREETING.len() * id + env!(\"FROM_BUILD\").len() }\n", "", "");
    fs::create_dir_all(d.join("data")).unwrap();
    fs::write(d.join("data").join("greeting.txt"), "hello").unwrap();
    fs::write(d.join("build.rs"), "fn main() { println!(\"cargo:rustc-env=FROM_BUILD=abc\"); println!(\"cargo:rerun-if-changed=build.rs\"); }\n").unwrap();
    let lib = fs::read_to_string(d.join("src").join("lib.rs")).unwrap();
    fs::write(d.join("src").join("lib.rs"), format!("{lib}pub const GREETING: &str = include_str!(\"../data/greeting.txt\");\n")).unwrap();
    // build output and state are not copied
    fs::create_dir_all(d.join("djinn").join("proofs").join(".lake")).unwrap();
    fs::write(d.join("djinn").join("proofs").join(".lake").join("big"), "x").unwrap();
    let slow = d.join("slow");
    let args = ["bench", "--paired", "--against", slow.to_str().unwrap(), "--rounds", "1", "--min-time", "0.05", "--batches", "1", "--json"];
    let (c, v, err) = run(&d, &args, &[]);
    assert_eq!(c, 0, "{err}");
    // 5 * id + 3
    assert_eq!(v["measurement"]["points"][1]["size"], 13, "{v}");
    let slot = d.join(".djinnscratch").join("bench").join("slot").join("crate");
    assert!(slot.join("build.rs").is_file() && slot.join("data").join("greeting.txt").is_file());
    assert!(!slot.join("djinn").join("proofs").join(".lake").exists() && !slot.join(".djinnscratch").exists());
    // a changed data file reaches the slot; a removed one leaves it
    fs::write(d.join("data").join("greeting.txt"), "hello, world").unwrap();
    fs::write(d.join("data").join("extra.txt"), "x").unwrap();
    let (c, v, err) = run(&d, &args, &[]);
    assert_eq!(c, 0, "{err}");
    assert_eq!(v["measurement"]["points"][1]["size"], 27, "{v}");
    // the cached yardstick runner is rebuilt: its key covers the data file too
    assert_eq!(v["measurement"]["points"][1]["yard_size"], 27, "{v}");
    fs::remove_file(d.join("data").join("extra.txt")).unwrap();
    let (c, _, err) = run(&d, &args, &[]);
    assert_eq!(c, 0, "{err}");
    assert!(!slot.join("data").join("extra.txt").exists());
    let _ = fs::remove_dir_all(&d);
}

#[test]
fn paired_without_a_checkpoint_is_an_error_in_json() {
    let d = crate_dir("nockpt");
    let (c, v, _) = run(&d, &["bench", "--paired", "--json"], &[]);
    assert_eq!(c, 1);
    assert_eq!(v["ok"], false);
    assert!(v["error"].as_str().unwrap().contains("checkpoint"));
    let _ = fs::remove_dir_all(&d);
}

/// The solution's quality: FAST is lossier than SLOW.
const Q_FAST: &str = "pub const Q: f64 = 31.5;\n";
const Q_SLOW: &str = "pub const Q: f64 = 33.25;\n";

#[test]
fn quality_from_a_quality_fn() {
    let bench = "pub fn workload(id: usize) -> usize { crate::solution::work(id); 100 * id }\npub fn quality(id: usize) -> f64 { crate::solution::Q + id as f64 }\n";
    let d = crate_with("qfn", bench, Q_FAST, Q_SLOW);
    let (c, v, err) = run(&d, &["bench", "--json", "--min-time", "0.1", "--batches", "2"], &[]);
    assert_eq!(c, 0, "{err}");
    let m = &v["measurement"];
    assert_eq!((m["quality"]["metric"].as_str(), m["quality"]["source"].as_str()), (Some("quality"), Some("quality_fn")), "{m}");
    assert_eq!(m["points"][1]["quality"], 33.5);
    // paired: each side's own, and in the statistics
    let slow = d.join("slow");
    let (c, v, err) = run(&d, &["bench", "--paired", "--against", slow.to_str().unwrap(), "--rounds", "1", "--min-time", "0.1", "--batches", "1", "--json"], &[]);
    assert_eq!(c, 0, "{err}");
    let p = &v["measurement"]["points"][0];
    assert_eq!((p["quality"].as_f64(), p["yard_quality"].as_f64()), (Some(32.5), Some(34.25)), "{p}");
    let sp = &v["stats"]["points"][0];
    assert_eq!((sp["new_quality"].as_f64(), sp["old_quality"].as_f64()), (Some(32.5), Some(34.25)), "{sp}");
    let _ = fs::remove_dir_all(&d);
}

#[test]
fn quality_from_metric_lines() {
    // the workload prints its own `djinn-metric` lines under DJINN_BENCH_METRICS; point 2's size disagrees: dropped
    let bench = "pub fn workload(id: usize) -> usize {\n    crate::solution::work(id);\n    if std::env::var_os(\"DJINN_BENCH_METRICS\").is_some() {\n        println!(\"djinn-metric {id} psnr {:.4} size {}\", crate::solution::Q, if id == 2 { 1 } else { 100 * id });\n    }\n    100 * id\n}\n";
    let d = crate_with("qlines", bench, Q_FAST, Q_SLOW);
    let (c, v, err) = run(&d, &["bench", "--json", "--min-time", "0.1", "--batches", "2"], &[]);
    assert_eq!(c, 0, "{err}");
    let m = &v["measurement"];
    assert_eq!((m["quality"]["metric"].as_str(), m["quality"]["source"].as_str()), (Some("psnr"), Some("metric_lines")), "{m}");
    assert_eq!(m["points"][0]["quality"], 31.5);
    assert!(m["points"][1].get("quality").is_none(), "{m}");
    assert!(err.contains("quality dropped"), "{err}");
    let _ = fs::remove_dir_all(&d);
}

#[test]
fn unpinned_points_are_reported_apart() {
    let d = crate_dir("unpinned");
    let slow = d.join("slow");
    let args = ["bench", "--paired", "--against", slow.to_str().unwrap(), "--rounds", "2", "--min-time", "0.05", "--batches", "1", "--json", "--unpinned", "2", "--unpinned-rounds", "2", "--unpinned-warmup", "1"];
    let (c, v, err) = run(&d, &args, &[]);
    assert_eq!(c, 0, "{err}");
    let m = &v["measurement"];
    assert_eq!(m["unpinned"], serde_json::json!({"points": [2], "rounds": 2, "warmup": 1}));
    assert!(m["points"][0].get("unpinned").is_none());
    let u = &m["points"][1]["unpinned"]["local"];
    assert_eq!((u["yard_ns"].as_array().map(|a| a.len()), u["cand_ns"].as_array().map(|a| a.len())), (Some(2), Some(2)), "{u}");
    // the pinned rounds and statistics do not include them
    assert_eq!(m["points"][1]["ratios"].as_array().unwrap().len(), 2);
    assert_eq!(v["stats"]["points"][1]["rounds"], 2);
    // through a wrapper: the job file carries the request; `paired-job` runs it on the other side
    let w = d.join("wrap.sh");
    fs::write(&w, format!("#!/bin/sh\ncp \"$2\" {job}\nexec {bin} paired-job \"$2\"\n", job = d.join("job.json").display(), bin = bin())).unwrap();
    Command::new("chmod").arg("+x").arg(&w).status().unwrap();
    let mut a: Vec<&str> = args.to_vec();
    a.extend(["--bench-wrapper", w.to_str().unwrap()]);
    let (c, v, err) = run(&d, &a, &[]);
    assert_eq!(c, 0, "{err}");
    let job: serde_json::Value = serde_json::from_str(&fs::read_to_string(d.join("job.json")).unwrap()).unwrap();
    assert_eq!(job["unpinned"]["points"], serde_json::json!([2]));
    assert_eq!(v["measurement"]["points"][1]["unpinned"]["local"]["cand_ns"].as_array().map(|a| a.len()), Some(2));
    // unpaired: refused
    let out = Command::new(bin()).arg("djinn").args(["bench", "--unpinned", "2"]).arg("--manifest-path").arg(d.join("Cargo.toml")).output().unwrap();
    assert_eq!(out.status.code(), Some(2));
    let _ = fs::remove_dir_all(&d);
}

/// DJINN_LAYOUT_VARIANTS: each side linked under K shuffled section orders (one seed per variant, both sides), the
/// variants' rounds pooled; through a wrapper, one job per variant with DJINN_BENCH_VARIANT=i/K.
#[test]
fn layout_variants_relink_both_sides_and_pool_their_rounds() {
    let d = crate_dir("layout");
    let slow = d.join("slow");
    let args = ["bench", "--paired", "--against", slow.to_str().unwrap(), "--rounds", "3", "--min-time", "0.05", "--batches", "1", "--json"];
    let (c, v, err) = run(&d, &args, &[("DJINN_LAYOUT_VARIANTS", "3"), ("DJINN_LAYOUT_SEEDS", "11,22,33")]);
    assert_eq!(c, 0, "{err}");
    let m = &v["measurement"];
    assert_eq!(m["layout"]["variants"], 3, "{m}");
    assert_eq!(m["layout"]["seeds"], serde_json::json!([11, 22, 33]));
    assert_eq!(m["layout"]["rounds_per_variant"], 1);
    // three variants of one round each, pooled
    assert_eq!(m["points"][0]["ratios"].as_array().unwrap().len(), 3, "{m}");
    assert!(err.contains("layout randomised: 3 variant(s)"), "{err}");
    // the variants' runners: the same code under other layouts (other files), the kits beside the built runners
    let bench = d.join(".djinnscratch").join("bench");
    let h = |i: usize, side: &str| fs::read(bench.join("variants").join(i.to_string()).join(side).join("djinn-bench-runner")).unwrap();
    assert_ne!(h(0, "candidate"), h(1, "candidate"));
    assert_ne!(h(0, "yardstick"), h(2, "yardstick"));
    assert!(bench.join("candidate").join("linkkit").join("kit.json").is_file());

    // through a wrapper: three calls, each told its variant
    let w = d.join("wrap-v.sh");
    fs::write(&w, format!("#!/bin/sh\necho \"$DJINN_BENCH_VARIANT\" >> {log}\nexec {bin} paired-job \"$2\"\n", log = d.join("variants.log").display(), bin = bin())).unwrap();
    Command::new("chmod").arg("+x").arg(&w).status().unwrap();
    let mut a: Vec<&str> = args.to_vec();
    a.extend(["--bench-wrapper", w.to_str().unwrap()]);
    let (c, v, err) = run(&d, &a, &[("DJINN_LAYOUT_VARIANTS", "3")]);
    assert_eq!(c, 0, "{err}");
    let mut seen: Vec<String> = fs::read_to_string(d.join("variants.log")).unwrap().lines().map(String::from).collect();
    seen.sort();
    assert_eq!(seen, vec!["1/3", "2/3", "3/3"]);
    let seeds = v["measurement"]["layout"]["seeds"].as_array().unwrap().clone();
    assert_eq!(seeds.len(), 3);
    assert!(seeds.iter().all(|s| s.as_u64().unwrap() != 0 && s.as_u64().unwrap() != 11), "fresh random seeds: {seeds:?}");
    let _ = fs::remove_dir_all(&d);
}
