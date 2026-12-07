//! The scheduler interface from the command line: `optimize pending | accept | reject`, the refusals while a round
//! is held, `--json` and the exit statuses. None of these needs the verifier: a held round is written by hand.
//!
//! The full loop (`optimize --round --defer` with a stub agent, then `accept`) needs a crate that verifies, so it
//! runs only when `DJINN_E2E_CRATE` names a scratch copy of one (with a workload; it is modified): see
//! `round_defer_accept_reject` and docs/OPTIMIZE.md.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

fn bin() -> &'static str {
    env!("CARGO_BIN_EXE_cargo-djinn")
}

/// A minimal crate with a workload and no verified state.
fn mini(name: &str) -> PathBuf {
    let d = std::env::temp_dir().join(format!("djinn-cli-held-{name}-{}", std::process::id()));
    let _ = fs::remove_dir_all(&d);
    fs::create_dir_all(d.join("src")).unwrap();
    fs::write(d.join("Cargo.toml"), "[package]\nname = \"mini\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[package.metadata.djinn]\nnamespace = \"Mini\"\nbench = \"bench::workload\"\n\n[workspace]\n").unwrap();
    fs::write(d.join("src").join("lib.rs"), "pub mod bench { pub fn workload() {} }\n").unwrap();
    d
}

fn run(dir: &Path, args: &[&str]) -> (i32, String, String) {
    let out = Command::new(bin()).arg("djinn").args(args).arg("--manifest-path").arg(dir.join("Cargo.toml")).output().unwrap();
    (out.status.code().unwrap_or(-1), String::from_utf8_lossy(&out.stdout).into_owned(), String::from_utf8_lossy(&out.stderr).into_owned())
}

fn json(s: &str) -> serde_json::Value {
    serde_json::from_str(s).unwrap_or_else(|e| panic!("not JSON ({e}): {s}"))
}

/// A held round, as `optimize --round --defer` leaves it.
fn hold(dir: &Path, cycle: usize) -> PathBuf {
    let jail = dir.join(".djinnscratch").join("jails").join(format!("20261207-000000-opt{cycle}-custom"));
    fs::create_dir_all(jail.join("djinn").join("solution")).unwrap();
    fs::write(jail.join("djinn").join("solution").join("mod.rs"), "// candidate\n").unwrap();
    let rec = serde_json::json!({
        "cycle": cycle, "job": format!("job{cycle}"), "jail": jail, "agent": "custom", "model": null,
        "verdict": "held (advice: accepted (5.0% better))", "held": true, "held_at": 1,
        "advice": { "accept": true, "verdict": "accepted (5.0% better)", "gain": 0.05, "judge": "default", "threshold": 0.03 },
        "stats": null, "baseline": null, "candidate": null,
        "cost": { "usd": 0.5, "estimate": false, "tokens_in": 1, "tokens_out": 2, "elapsed_secs": 3 },
        "fingerprints": { "checkpoint": "0", "solution": "0", "candidate": "0", "toolchain": "0", "toolchain_parts": {} }
    });
    let p = dir.join(".djinnscratch").join("optimize");
    fs::create_dir_all(&p).unwrap();
    fs::write(p.join("pending.json"), serde_json::to_string_pretty(&rec).unwrap()).unwrap();
    let log = serde_json::json!({ "started": 1, "finished": null, "baseline_ns": 100.0, "current_ns": 100.0, "attempts": [
        { "cycle": cycle, "job": format!("job{cycle}"), "verdict": "held (advice: accepted (5.0% better))", "ns": 95.0, "summary": "", "cost_usd": 0.5, "cost_is_estimate": false, "tokens_in": 1, "tokens_out": 2, "elapsed_secs": 3 }
    ], "accepted": 0, "spent_usd": 0.5, "interrupted": false });
    fs::write(dir.join(".djinnscratch").join("optimize.json"), serde_json::to_string_pretty(&log).unwrap()).unwrap();
    jail
}

#[test]
fn nothing_held() {
    let d = mini("none");
    let (c, out, _) = run(&d, &["optimize", "pending", "--json"]);
    assert_eq!(c, 0);
    let v = json(&out);
    assert_eq!((v["schema"].as_str(), v["outcome"].as_str(), v["round"].is_null()), (Some("cargo-djinn.optimize/1"), Some("none_held"), true));
    for sub in ["accept", "reject"] {
        let (c, out, _) = run(&d, &["optimize", sub, "--json"]);
        assert_eq!(c, 15, "{sub}");
        assert_eq!(json(&out)["outcome"], "nothing_held");
    }
    let (c, out, _) = run(&d, &["status", "--json"]);
    assert_eq!(c, 0);
    let v = json(&out);
    assert!(v["pending"].is_null() && v["optimize"].is_null() && v["checkpoint"].is_null(), "{v}");
    let _ = fs::remove_dir_all(&d);
}

#[test]
fn a_held_round_refuses_what_would_move_the_checkpoint() {
    let d = mini("refuse");
    hold(&d, 4);
    // --round: refused first thing, before the verifier or the agent
    let (c, out, _) = run(&d, &["optimize", "--round", "--json", "--agent-cmd", "true"]);
    assert_eq!(c, 12, "{out}");
    let v = json(&out);
    assert_eq!(v["outcome"], "refused_pending");
    assert!(v["message"].as_str().unwrap().contains("round 4"));
    let (c, _, err) = run(&d, &["optimize", "--cycles", "3", "--agent-cmd", "true"]);
    assert_eq!(c, 12, "{err}");
    let (c, _, err) = run(&d, &["implement", "--agent-cmd", "true"]);
    assert_eq!(c, 12, "{err}");
    assert!(err.contains("optimize accept"), "{err}");
    let (c, _, _) = run(&d, &["clean"]);
    assert_eq!(c, 12);
    // reading is fine
    let (c, _, _) = run(&d, &["clean", "--list"]);
    assert_eq!(c, 0);
    let (c, out, _) = run(&d, &["optimize", "pending", "--json"]);
    assert_eq!(c, 11);
    let v = json(&out);
    assert_eq!((v["outcome"].as_str(), v["round"]["cycle"].as_u64(), v["round"]["advice"]["gain"].as_f64()), (Some("held"), Some(4), Some(0.05)));
    let (c, out, _) = run(&d, &["status", "--json"]);
    assert_eq!(c, 0);
    assert_eq!(json(&out)["pending"]["cycle"], 4);
    let _ = fs::remove_dir_all(&d);
}

#[test]
fn accept_refuses_a_stale_measurement_and_reject_discards() {
    let d = mini("stale");
    hold(&d, 2);
    // no checkpoint at all: an error, the round stays held
    let (c, out, _) = run(&d, &["optimize", "accept", "--json"]);
    assert_eq!(c, 1, "{out}");
    assert_eq!(json(&out)["outcome"], "error");
    // with a checkpoint whose fingerprints are not the record's: stale, every part named
    fs::create_dir_all(d.join(".djinnscratch").join("optimize").join("checkpoint").join("solution")).unwrap();
    let (c, out, _) = run(&d, &["optimize", "accept", "--json"]);
    assert_eq!(c, 13, "{out}");
    let v = json(&out);
    assert_eq!(v["outcome"], "refused_stale");
    let what: Vec<&str> = v["stale"].as_array().unwrap().iter().map(|s| s["what"].as_str().unwrap()).collect();
    assert_eq!(what, ["checkpoint", "solution", "candidate", "toolchain"]);
    assert!(d.join(".djinnscratch").join("optimize").join("pending.json").is_file());
    // reject: discarded, archived, the history says so
    let (c, out, _) = run(&d, &["optimize", "reject", "--json"]);
    assert_eq!(c, 0, "{out}");
    let v = json(&out);
    assert_eq!(v["outcome"], "discarded");
    assert!(v["round"]["verdict"].as_str().unwrap().starts_with("rejected (held round"));
    assert!(!d.join(".djinnscratch").join("optimize").join("pending.json").exists());
    assert!(d.join(".djinnscratch").join("optimize").join("held").join("0002-rejected.json").is_file());
    let log: serde_json::Value = json(&fs::read_to_string(d.join(".djinnscratch").join("optimize.json")).unwrap());
    assert!(log["attempts"][0]["verdict"].as_str().unwrap().starts_with("rejected (held round"));
    let (c, _, _) = run(&d, &["optimize", "pending"]);
    assert_eq!(c, 0);
    let _ = fs::remove_dir_all(&d);
}

#[test]
fn the_command_line_is_checked() {
    let d = mini("cli");
    for args in [&["optimize", "frob"][..], &["verify", "accept"], &["optimize", "--agent", "custom", "--round"], &["optimize", "--agent", "claude", "--agent-cmd", "x", "--round"], &["bench", "--round"], &["optimize", "--judge", "median", "--round"], &["optimize", "--agent-env", "not a name=1", "--round"]] {
        let (c, _, err) = run(&d, args);
        assert_eq!(c, 2, "{args:?}: {err}");
    }
    let _ = fs::remove_dir_all(&d);
}

/// The whole loop on a crate that verifies, with a stub agent that appends a comment to the solution:
/// `DJINN_E2E_CRATE=/path/to/scratch/copy cargo test -p cargo-djinn --test cli_held -- --ignored`.
/// Runs the verifier several times; never an LLM.
#[test]
#[ignore]
fn round_defer_accept_reject() {
    let Some(dir) = std::env::var_os("DJINN_E2E_CRATE").map(PathBuf::from) else {
        eprintln!("DJINN_E2E_CRATE is not set: skipped");
        return;
    };
    let scratch = std::env::temp_dir().join(format!("djinn-e2e-{}", std::process::id()));
    fs::create_dir_all(&scratch).unwrap();
    let stub = scratch.join("stub-agent.sh");
    fs::write(&stub, "#!/bin/bash\nprompt=$(cat)\nsol=$(ls -d djinn/solution djinn/verus/solution 2>/dev/null | head -1)\necho \"// stub $(date +%s%N)\" >> $sol/mod.rs\ncase \"$prompt\" in *E2E-NOTE*) touch saw-note;; esac\n[ -n \"$E2E_CRED\" ] && touch saw-cred\necho done\n").unwrap();
    let wrap = scratch.join("wrap.sh");
    fs::write(&wrap, format!("#!/bin/bash\necho x >> {}\nexec \"$@\"\n", scratch.join("wrap.log").display())).unwrap();
    for f in [&stub, &wrap] {
        Command::new("chmod").arg("+x").arg(f).status().unwrap();
    }
    let note = scratch.join("note.md");
    fs::write(&note, "E2E-NOTE\n").unwrap();
    let round = |defer: bool| {
        let mut a = vec!["optimize", "--round", "--json", "--min-time", "0.3", "--agent-cmd", stub.to_str().unwrap(), "--agent-env", "E2E_CRED=x", "--prompt-extra", note.to_str().unwrap(), "--bench-wrapper", wrap.to_str().unwrap()];
        if defer {
            a.push("--defer");
        }
        let (c, out, err) = run(&dir, &a);
        (c, if out.trim().is_empty() { panic!("no JSON: {err}") } else { json(&out) }, err)
    };
    // held, with advice, statistics and fingerprints; the crate back at the checkpoint
    let (c, v, err) = round(true);
    assert_eq!(c, 11, "{err}");
    let r = &v["round"];
    assert_eq!(v["outcome"], "held");
    assert!(r["advice"]["verdict"].is_string() && r["stats"]["lo"].is_number() && r["stats"]["points"].is_array(), "{v}");
    let fp = &r["fingerprints"];
    assert_eq!(fp["checkpoint"], fp["solution"]);
    assert_ne!(fp["checkpoint"], fp["candidate"]);
    let jail = PathBuf::from(r["jail"].as_str().unwrap());
    assert!(jail.join("saw-note").exists() && jail.join("saw-cred").exists());
    assert!(fs::read_to_string(scratch.join("wrap.log")).unwrap().lines().count() >= 2);
    // one at a time
    let (c, v, _) = round(false);
    assert_eq!((c, v["outcome"].as_str()), (12, Some("refused_pending")));
    // a tampered jail is stale
    let sol = if jail.join("djinn/verus/solution").is_dir() { jail.join("djinn/verus/solution/mod.rs") } else { jail.join("djinn/solution/mod.rs") };
    let orig = fs::read_to_string(&sol).unwrap();
    fs::write(&sol, format!("{orig}// tampered\n")).unwrap();
    let (c, out, _) = run(&dir, &["optimize", "accept", "--json"]);
    assert_eq!(c, 13);
    assert_eq!(json(&out)["stale"][0]["what"], "candidate");
    fs::write(&sol, &orig).unwrap();
    // accept lands it
    let (c, out, err) = run(&dir, &["optimize", "accept", "--json"]);
    assert_eq!(c, 0, "{err}");
    let v = json(&out);
    assert_eq!(v["outcome"], "accepted");
    assert_eq!(v["round"]["fingerprints"]["checkpoint"], v["round"]["fingerprints"]["candidate"]);
    // another held round, rejected
    let (c, _, err) = round(true);
    assert_eq!(c, 11, "{err}");
    let (c, out, _) = run(&dir, &["optimize", "reject", "--json"]);
    assert_eq!((c, json(&out)["outcome"].as_str()), (0, Some("discarded")));
    let (c, _, _) = run(&dir, &["optimize", "pending"]);
    assert_eq!(c, 0);
    let _ = fs::remove_dir_all(&scratch);
}
