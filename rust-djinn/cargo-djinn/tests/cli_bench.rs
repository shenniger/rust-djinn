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
    let d = std::env::temp_dir().join(format!("djinn-cli-bench-{name}-{}", std::process::id()));
    let _ = fs::remove_dir_all(&d);
    fs::create_dir_all(d.join("src")).unwrap();
    fs::create_dir_all(d.join("djinn").join("solution")).unwrap();
    fs::create_dir_all(d.join("slow")).unwrap();
    fs::write(d.join("Cargo.toml"), "[package]\nname = \"benchy\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[package.metadata.djinn]\nnamespace = \"Benchy\"\nbench = \"bench::workload\"\nbench_points = [1, 2]\n\n[workspace]\n").unwrap();
    fs::write(d.join("src").join("lib.rs"), "#[path = \"../djinn/solution/mod.rs\"]\npub mod solution;\npub mod bench;\n").unwrap();
    fs::write(d.join("src").join("bench.rs"), "pub fn workload(id: usize) -> usize { crate::solution::work(id); 100 * id }\npub fn output_hash(id: usize) -> u64 { 0xabcd0000 + id as u64 }\n").unwrap();
    fs::write(d.join("djinn").join("solution").join("mod.rs"), FAST).unwrap();
    fs::write(d.join("slow").join("mod.rs"), SLOW).unwrap();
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
fn paired_without_a_checkpoint_is_an_error_in_json() {
    let d = crate_dir("nockpt");
    let (c, v, _) = run(&d, &["bench", "--paired", "--json"], &[]);
    assert_eq!(c, 1);
    assert_eq!(v["ok"], false);
    assert!(v["error"].as_str().unwrap().contains("checkpoint"));
    let _ = fs::remove_dir_all(&d);
}
