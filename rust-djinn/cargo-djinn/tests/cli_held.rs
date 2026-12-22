//! The scheduler interface from the command line: `optimize pending | accept | reject`, the refusals while a round
//! is held, `--json` and the exit statuses. None of these needs the verifier: a held round is written by hand.
//!
//! The full loop (`optimize --round --defer` with a stub agent, then `accept`) needs a crate that verifies, so it
//! runs only when `DJINN_E2E_CRATE` names a scratch copy of one (with a workload; it is modified): see
//! `round_defer_accept_reject` and docs/implementation-notes/OPTIMIZE.md.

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
fn an_unreadable_record_never_wedges_the_loop() {
    let d = mini("corrupt");
    hold(&d, 6);
    let p = d.join(".djinnscratch").join("optimize").join("pending.json");
    // a record as an older cargo-djinn could leave it: NaN written as null where a number is expected
    let mut v: serde_json::Value = serde_json::from_str(&fs::read_to_string(&p).unwrap()).unwrap();
    v["stats"] = serde_json::json!({ "method": "weighted", "gain": null, "lo": null, "hi": null, "confidence": 0.95, "resamples": 1, "points": [], "classes": [{ "class": "c", "weight": 0.0, "gain": null, "lo": null, "hi": null }] });
    fs::write(&p, v.to_string()).unwrap();
    let (c, out, _) = run(&d, &["optimize", "pending", "--json"]);
    assert_eq!((c, json(&out)["outcome"].as_str()), (11, Some("held")), "null statistics read back");
    // a record that is not JSON at all: pending says how to get out, reject discards it
    fs::write(&p, "{ truncated").unwrap();
    let (c, out, _) = run(&d, &["optimize", "pending", "--json"]);
    assert_eq!(c, 1);
    assert!(json(&out)["message"].as_str().unwrap().contains("optimize reject"));
    let (c, _, _) = run(&d, &["optimize", "--round", "--agent-cmd", "true"]);
    assert_eq!(c, 12);
    let (c, out, _) = run(&d, &["optimize", "reject", "--json"]);
    assert_eq!((c, json(&out)["outcome"].as_str()), (0, Some("discarded")), "{out}");
    assert!(!p.exists());
    let archived: Vec<_> = fs::read_dir(d.join(".djinnscratch/optimize/held")).unwrap().flatten().map(|e| e.file_name().to_string_lossy().into_owned()).collect();
    assert!(archived.iter().any(|n| n.starts_with("unreadable-") && n.ends_with("-rejected.json")), "{archived:?}");
    let (c, _, _) = run(&d, &["optimize", "pending"]);
    assert_eq!(c, 0);
    let _ = fs::remove_dir_all(&d);
}

#[test]
fn the_command_line_is_checked() {
    let d = mini("cli");
    for args in [&["optimize", "frob"][..], &["verify", "accept"], &["optimize", "--agent", "custom", "--round"], &["optimize", "--agent", "claude", "--agent-cmd", "x", "--round"], &["bench", "--round"], &["optimize", "--judge", "median", "--round"], &["optimize", "--agent-env", "not a name=1", "--round"], &["optimize", "--class-slack", "-1", "--round"], &["optimize", "--class-slack", "x", "--round"], &["optimize", "--rounds", "0", "--paired", "--round"], &["bench", "--rounds", "three", "--paired"], &["bench", "--paired", "--unpinned", "1", "--unpinned-rounds", "0"], &["bench", "--paired", "--unpinned", "1", "--unpinned-warmup", "-1"], &["optimize", "--threshold", "abc", "--round"], &["optimize", "--cycles", "many"], &["bench", "--batches", "0"]] {
        let (c, _, err) = run(&d, args);
        assert_eq!(c, 2, "{args:?}: {err}");
    }
    // ignored options are said: --rounds without --paired, --weights on an unpaired bench
    let (_, _, err) = run(&d, &["bench", "--rounds", "4", "--weights", "/nonexistent", "--min-time", "0.01", "--batches", "1"]);
    assert!(err.contains("--rounds applies to paired") && err.contains("--weights applies"), "{err}");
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
    // the checkpoint cannot be written (the optimize directory read-only): accept fails, the old checkpoint and the
    // crate stand, the round stays held, and a retry lands it
    let (_, out, _) = run(&dir, &["status", "--json"]);
    let before = json(&out);
    let opt = dir.join(".djinnscratch").join("optimize");
    Command::new("chmod").arg("a-w").arg(&opt).status().unwrap();
    let (c, out, err) = run(&dir, &["optimize", "accept", "--json"]);
    Command::new("chmod").arg("u+w").arg(&opt).status().unwrap();
    assert_eq!(c, 1, "{err}");
    let v = json(&out);
    assert!(v["message"].as_str().unwrap().contains("still held"), "{v}");
    let (_, out, _) = run(&dir, &["status", "--json"]);
    let after = json(&out);
    assert_eq!((&after["checkpoint"], &after["solution"]), (&before["checkpoint"], &before["checkpoint"]), "{after}");
    assert_eq!(after["pending"]["cycle"], before["pending"]["cycle"]);
    // accept lands it
    let (c, out, err) = run(&dir, &["optimize", "accept", "--json"]);
    assert_eq!(c, 0, "{err}");
    let v = json(&out);
    assert_eq!(v["outcome"], "accepted");
    assert_eq!(v["round"]["fingerprints"]["checkpoint"], v["round"]["fingerprints"]["candidate"]);
    // another held round, rejected; the crate is the checkpoint `accept` verified, so it is not confirmed again
    let (c, _, err) = round(true);
    assert_eq!(c, 11, "{err}");
    assert!(err.contains("not verifying again"), "{err}");
    let (c, out, _) = run(&dir, &["optimize", "reject", "--json"]);
    assert_eq!((c, json(&out)["outcome"].as_str()), (0, Some("discarded")));
    let (c, _, _) = run(&dir, &["optimize", "pending"]);
    assert_eq!(c, 0);
    // Ctrl-C while the round's files are verified: interrupted (exit 14), not a rejection; no cycle counted
    let cycles = |dir: &Path| -> usize { serde_json::from_str::<serde_json::Value>(&fs::read_to_string(dir.join(".djinnscratch/optimize.json")).unwrap()).unwrap()["attempts"].as_array().unwrap().len() };
    let n0 = cycles(&dir);
    let (_, out, _) = run(&dir, &["status", "--json"]);
    let done0 = json(&out)["optimize"]["cycles_done"].as_u64();
    let sig = scratch.join("sigint-agent.sh");
    fs::write(&sig, "#!/bin/bash\ncat > /dev/null\nsol=$(ls -d djinn/solution djinn/verus/solution 2>/dev/null | head -1)\necho \"// sig $(date +%s%N)\" >> $sol/mod.rs\n(sleep 3; kill -INT $DJINN_DRIVER_PID) > /dev/null 2>&1 < /dev/null &\necho done\n").unwrap();
    Command::new("chmod").arg("+x").arg(&sig).status().unwrap();
    let (c, out, err) = run(&dir, &["optimize", "--round", "--json", "--min-time", "0.3", "--agent-cmd", sig.to_str().unwrap()]);
    assert_eq!(c, 14, "{err}");
    let v = json(&out);
    assert_eq!((v["outcome"].as_str(), v["round"]["verdict"].as_str()), (Some("interrupted"), Some("interrupted (during the verify)")), "{v}");
    assert_eq!(cycles(&dir), n0 + 1);
    let (_, out, _) = run(&dir, &["status", "--json"]);
    let st = json(&out);
    assert_eq!(st["checkpoint"], st["solution"], "back at the checkpoint");
    assert_eq!(st["optimize"]["cycles_done"].as_u64(), done0, "an interrupted round counts no cycle: {st}");
    let _ = fs::remove_dir_all(&scratch);
}

#[test]
fn nothing_to_resume() {
    let d = mini("noresume");
    let (c, out, err) = run(&d, &["optimize", "--round", "--resume", "--json", "--agent-cmd", "true"]);
    assert_eq!(c, 15, "{err}");
    assert_eq!(json(&out)["outcome"], "nothing_to_resume");
    let (c, _, _) = run(&d, &["optimize", "--round", "--prompt-template", "/nonexistent", "--agent-cmd", "true"]);
    assert_eq!(c, 1);
    let (c, _, _) = run(&d, &["bench", "--resume"]);
    assert_eq!(c, 2);
    let _ = fs::remove_dir_all(&d);
}

fn run_env(dir: &Path, args: &[&str], env: &[(&str, &str)]) -> (i32, serde_json::Value, String) {
    let out = Command::new(bin()).arg("djinn").args(args).arg("--manifest-path").arg(dir.join("Cargo.toml")).envs(env.iter().copied()).output().unwrap();
    let err = String::from_utf8_lossy(&out.stderr).into_owned();
    let v = serde_json::from_slice(&out.stdout).unwrap_or_else(|e| panic!("not JSON ({e}): {}\n{err}", String::from_utf8_lossy(&out.stdout)));
    (out.status.code().unwrap_or(-1), v, err)
}

/// The phase-2 seams on a crate that verifies (`DJINN_E2E_CRATE`, as `round_defer_accept_reject`): `--paired`, the
/// round time limit, resuming after a usage limit and after the time limit, `--prompt-template` and `--no-history`.
#[test]
#[ignore]
fn paired_time_limit_resume_template() {
    let Some(dir) = std::env::var_os("DJINN_E2E_CRATE").map(PathBuf::from) else {
        eprintln!("DJINN_E2E_CRATE is not set: skipped");
        return;
    };
    let scratch = std::env::temp_dir().join(format!("djinn-e2e2-{}", std::process::id()));
    fs::create_dir_all(&scratch).unwrap();
    let stub = scratch.join("stub-agent.sh");
    fs::write(
        &stub,
        "#!/bin/bash\nprompt=$(cat)\nprintf '%s' \"$prompt\" > seen-prompt.txt\n\
[ -n \"$DJINN_RESUME_SESSION\" ] && echo \"$DJINN_RESUME_SESSION $STUB_CRED\" > resumed.txt\n\
if [ -n \"$STUB_SLEEP\" ] && [ -z \"$DJINN_RESUME_SESSION\" ]; then echo '{\"session_id\":\"T1\"}'; sleep \"$STUB_SLEEP\"; fi\n\
if [ -n \"$STUB_LIMIT\" ] && [ -z \"$DJINN_RESUME_SESSION\" ]; then echo '{\"type\":\"result\",\"is_error\":true,\"result\":\"You have hit your limit\",\"session_id\":\"S1\"}'; exit 1; fi\n\
sol=$(ls -d djinn/solution djinn/verus/solution 2>/dev/null | head -1)\necho \"// stub $(date +%s%N)\" >> $sol/mod.rs\necho done\n",
    )
    .unwrap();
    Command::new("chmod").arg("+x").arg(&stub).status().unwrap();
    let s = stub.to_str().unwrap();
    let base = ["optimize", "--round", "--defer", "--json", "--min-time", "0.2", "--agent-cmd", s];

    // --paired: the round is measured against the checkpoint's runner
    let mut a = base.to_vec();
    a.extend(["--paired", "--rounds", "2", "--batches", "2"]);
    let (c, v, err) = run_env(&dir, &a, &[]);
    assert_eq!(c, 11, "{err}");
    let r = &v["round"];
    assert_eq!(r["candidate"]["paired"], true, "{v}");
    assert_eq!(r["stats"]["paired"], true);
    assert_eq!(r["candidate"]["points"][0]["ratios"].as_array().unwrap().len(), 2);
    assert_eq!(r["stats"]["points"][0]["rounds"], 2);
    assert!(r["baseline"]["paired"].is_null() || r["baseline"]["paired"] == false);
    let (c, _, _) = run(&dir, &["optimize", "reject"]);
    assert_eq!(c, 0);
    // the next paired round starts on the verified checkpoint: no confirming verify, and the yardstick side of the
    // last paired measurement stands in for the unpaired baseline
    let (c, _, err) = run_env(&dir, &a, &[]);
    assert_eq!(c, 11, "{err}");
    assert!(err.contains("not verifying again") && err.contains("stands in for the baseline"), "{err}");
    let (c, _, _) = run(&dir, &["optimize", "reject"]);
    assert_eq!(c, 0);

    // the round's time limit: interrupted, resumable with its session
    let mut a = base.to_vec();
    a.extend(["--max-minutes", "0.05"]);
    let (c, v, err) = run_env(&dir, &a, &[("STUB_SLEEP", "60")]);
    assert_eq!(c, 14, "{err}");
    let res = &v["round"]["resume"];
    assert_eq!((res["reason"].as_str(), res["session_id"].as_str()), (Some("time_limit"), Some("T1")), "{v}");
    let jail = PathBuf::from(res["jail"].as_str().unwrap());
    // resumed in the same jail and session, on other credentials
    let mut a = base.to_vec();
    a.extend(["--resume", "--agent-env", "STUB_CRED=second"]);
    let (c, v, err) = run_env(&dir, &a, &[]);
    assert_eq!(c, 11, "{err}");
    assert_eq!(v["round"]["jail"].as_str(), jail.to_str());
    assert_eq!(v["round"]["resumes"], 1);
    assert_eq!(fs::read_to_string(jail.join("resumed.txt")).unwrap().trim(), "T1 second");
    assert!(fs::read_to_string(jail.join("seen-prompt.txt")).unwrap().contains("resumed"));
    let (c, _, _) = run(&dir, &["optimize", "reject"]);
    assert_eq!(c, 0);

    // a usage limit: exit 5, the session in the JSON, resumed
    let (c, v, err) = run_env(&dir, &base, &[("STUB_LIMIT", "1")]);
    assert_eq!(c, 5, "{err}");
    assert_eq!(v["outcome"], "api_error");
    assert_eq!((v["round"]["resume"]["reason"].as_str(), v["round"]["resume"]["session_id"].as_str()), (Some("api_error"), Some("S1")));
    let (c, out, _) = run(&dir, &["status", "--json"]);
    assert_eq!((c, json(&out)["resumable"]["session_id"].as_str()), (0, Some("S1")));
    let mut a = base.to_vec();
    a.push("--resume");
    let (c, v, err) = run_env(&dir, &a, &[]);
    assert_eq!(c, 11, "{err}");
    assert_eq!(v["round"]["resumes"], 1);
    let (c, _, _) = run(&dir, &["optimize", "reject"]);
    assert_eq!(c, 0);
    let (c, out, _) = run(&dir, &["optimize", "--round", "--resume", "--json", "--agent-cmd", s]);
    assert_eq!((c, json(&out)["outcome"].as_str()), (15, Some("nothing_to_resume")));

    // the prompt from a template, without history
    let t = scratch.join("template.md");
    fs::write(&t, "ROUND {{cycle}} of {{crate}} on {{backend}}.\nHISTORY[{{history}}]\nNOTES[{{notes}}]\n{{timing}}\n").unwrap();
    let note = scratch.join("note.md");
    fs::write(&note, "focus here").unwrap();
    let mut a = base.to_vec();
    a.extend(["--prompt-template", t.to_str().unwrap(), "--no-history", "--prompt-extra", note.to_str().unwrap()]);
    let (c, v, err) = run_env(&dir, &a, &[]);
    assert_eq!(c, 11, "{err}");
    let jail = PathBuf::from(v["round"]["jail"].as_str().unwrap());
    let p = fs::read_to_string(jail.join("PROMPT.md")).unwrap();
    assert!(p.starts_with(&format!("ROUND {} of ", v["round"]["cycle"])), "{p}");
    assert!(p.contains("HISTORY[]") && p.contains("NOTES[focus here]") && p.contains("per iteration"), "{p}");
    assert!(!jail.join("PREVIOUS_ANALYSIS.md").exists());
    let (c, _, _) = run(&dir, &["optimize", "reject"]);
    assert_eq!(c, 0);
    let _ = fs::remove_dir_all(&scratch);
}

/// The round robustness rules on a crate that verifies (`DJINN_E2E_CRATE`, as `round_defer_accept_reject`):
/// - a round whose agent changed nothing is neither verified nor measured (`no change`, exit 10);
/// - a round cut by its time limit is judged on the jail's last verified state (held, `round.time_limit`), the agent's
///   later unverified files kept aside;
/// - a run killed in the middle of a round (here: after the agent's verify synced its files into the crate) never
///   adopts those files: the next run puts the checkpoint back.
#[test]
#[ignore]
fn no_change_time_limit_and_killed_rounds() {
    let Some(dir) = std::env::var_os("DJINN_E2E_CRATE").map(PathBuf::from) else {
        eprintln!("DJINN_E2E_CRATE is not set: skipped");
        return;
    };
    let scratch = std::env::temp_dir().join(format!("djinn-e2e3-{}", std::process::id()));
    fs::create_dir_all(&scratch).unwrap();
    let stub = |name: &str, body: &str| -> String {
        let p = scratch.join(name);
        fs::write(&p, format!("#!/bin/bash\ncat > /dev/null\nsol=$(ls -d djinn/solution djinn/verus/solution 2>/dev/null | head -1)\n{body}")).unwrap();
        Command::new("chmod").arg("+x").arg(&p).status().unwrap();
        p.to_str().unwrap().to_string()
    };
    let status = || -> serde_json::Value {
        let (_, out, _) = run(&dir, &["status", "--json"]);
        json(&out)
    };
    let base = |agent: &str| -> Vec<String> { ["optimize", "--round", "--defer", "--json", "--min-time", "0.2", "--agent-cmd", agent].iter().map(|s| s.to_string()).collect() };
    let go = |a: &[String]| {
        let a: Vec<&str> = a.iter().map(|s| s.as_str()).collect();
        run_env(&dir, &a, &[])
    };

    // (1) the agent does nothing
    let noop = stub("noop.sh", "echo done\n");
    let (c, v, err) = go(&base(&noop));
    assert_eq!(c, 10, "{err}");
    let r = &v["round"];
    assert!(r["verdict"].as_str().unwrap().starts_with("no change"), "{v}");
    assert!(r["candidate"].is_null() && r["stats"].is_null() && r["advice"].is_null(), "{v}");
    let after_agent = err.rsplit("agent exited").next().unwrap();
    assert!(!after_agent.contains("== bench:") && !after_agent.contains("== charon"), "nothing measured or verified after the agent:\n{after_agent}");
    let st = status();
    assert_eq!(st["checkpoint"], st["solution"]);
    let ck0 = st["checkpoint"].clone();

    // (2) the agent verifies a change, works on, and the time limit cuts it
    let tl = stub(
        "time-limit.sh",
        "echo \"// tl-verified $(date +%s%N)\" >> $sol/mod.rs\n./verify > verify-stub.out 2>&1 || echo VERIFY-FAILED > verify-stub.failed\n\
echo '// tl-unverified' >> $sol/mod.rs\necho '{\"session_id\":\"T9\"}'\nsleep 900\n",
    );
    let mut a = base(&tl);
    a.extend(["--max-minutes".into(), "4".into()]);
    let (c, v, err) = go(&a);
    let r = &v["round"];
    let jail = PathBuf::from(r["jail"].as_str().unwrap());
    assert!(!jail.join("verify-stub.failed").exists(), "the stub's verify failed: {}", fs::read_to_string(jail.join("verify-stub.out")).unwrap_or_default());
    assert_eq!(c, 11, "held: {err}");
    assert!(r["time_limit"].as_str().unwrap().contains("last verified state"), "{v}");
    assert!(r["verdict"].as_str().unwrap().contains("round time limit"), "{v}");
    assert!(r["resume"].is_null(), "judged, nothing to resume: {v}");
    let sol = if jail.join("djinn/verus/solution").is_dir() { jail.join("djinn/verus/solution/mod.rs") } else { jail.join("djinn/solution/mod.rs") };
    let judged = fs::read_to_string(&sol).unwrap();
    assert!(judged.contains("tl-verified") && !judged.contains("tl-unverified"), "{judged}");
    let kept = dir.join(".djinnscratch/optimize/time-limit").join(jail.file_name().unwrap());
    assert!(fs::read_to_string(kept.join("solution/mod.rs")).unwrap().contains("tl-unverified"));
    let st = status();
    assert_eq!((&st["checkpoint"], &st["solution"]), (&ck0, &ck0), "held: the crate is the checkpoint");
    let (c, _, _) = run(&dir, &["optimize", "reject"]);
    assert_eq!(c, 0);

    // (3) the run is killed after the agent's verify synced its files into the crate
    let kill = stub("kill.sh", "echo \"// killed $(date +%s%N)\" >> $sol/mod.rs\n./verify > verify-stub.out 2>&1\nkill -9 $DJINN_DRIVER_PID\nexit 0\n");
    let out = Command::new(bin()).arg("djinn").args(base(&kill)).arg("--manifest-path").arg(dir.join("Cargo.toml")).output().unwrap();
    assert_eq!(out.status.code(), None, "killed by a signal: {}", String::from_utf8_lossy(&out.stderr));
    let st = status();
    assert_eq!(st["checkpoint"], ck0);
    assert_ne!(st["solution"], ck0, "the killed round's files are in the crate");
    assert!(dir.join(".djinnscratch/optimize/round.json").exists());
    // the next run goes back to the checkpoint first (it does not adopt the crate), then runs its round
    let (c, v, err) = go(&base(&noop));
    assert_eq!(c, 10, "{err}");
    assert!(err.contains("did not finish") && !err.contains("continuing from the crate as it is"), "{err}");
    assert!(v["round"]["verdict"].as_str().unwrap().starts_with("no change"), "{v}");
    let st = status();
    assert_eq!((&st["checkpoint"], &st["solution"]), (&ck0, &ck0));
    assert!(!dir.join(".djinnscratch/optimize/round.json").exists());
    let log: serde_json::Value = serde_json::from_str(&fs::read_to_string(dir.join(".djinnscratch/optimize.json")).unwrap()).unwrap();
    assert!(log["attempts"].as_array().unwrap().iter().any(|a| a["verdict"].as_str().unwrap().starts_with("interrupted (during the round")), "{log}");
    assert!(fs::read_dir(dir.join(".djinnscratch/optimize/unjudged")).unwrap().count() >= 1);
    let _ = fs::remove_dir_all(&scratch);
}
