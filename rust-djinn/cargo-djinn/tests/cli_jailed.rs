//! `bench --heldout` (and `--bench`) refuse in a jail, decided by where the command runs, not only
//! by the manifest it names.

use std::fs;
use std::process::Command;

fn crate_dir(name: &str) -> std::path::PathBuf {
    let d = std::env::temp_dir().join(format!("djinn-cli-jailed-{name}-{}", std::process::id()));
    let _ = fs::remove_dir_all(&d);
    fs::create_dir_all(d.join("src")).unwrap();
    fs::write(d.join("Cargo.toml"), "[package]\nname = \"mini\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[package.metadata.djinn]\nnamespace = \"Mini\"\nbench = \"bench::workload\"\nbench_heldout = \"bench::workload_heldout\"\n\n[workspace]\n").unwrap();
    fs::write(d.join("src/lib.rs"), "pub mod bench { pub fn workload() {} pub fn workload_heldout() {} }\n").unwrap();
    d
}

fn run(args: &[&str], cwd: &std::path::Path, env: &[(&str, &str)]) -> (i32, String) {
    let mut c = Command::new(env!("CARGO_BIN_EXE_cargo-djinn"));
    c.args(args).current_dir(cwd).env_remove("DJINN_JAIL");
    for (k, v) in env {
        c.env(k, v);
    }
    let o = c.output().unwrap();
    (o.status.code().unwrap_or(-1), String::from_utf8_lossy(&o.stderr).into_owned())
}

#[test]
fn heldout_and_bench_refuse_in_a_jail() {
    let d = crate_dir("real");
    let m = d.join("Cargo.toml");
    let m = m.to_str().unwrap();
    // an agent's environment names the jail: the real crate's manifest does not make it the real crate
    for extra in [&["--heldout"][..], &["--bench", "bench::workload_heldout"][..]] {
        let mut a = vec!["djinn", "bench", "--manifest-path", m];
        a.extend_from_slice(extra);
        let (code, err) = run(&a, &d, &[("DJINN_JAIL", "/somewhere/.djinnscratch/jails/j1")]);
        assert_eq!(code, 2, "{err}");
        assert!(err.contains("from a jail"), "{err}");
    }
    // run from inside a jail's directory, without the variable
    let j = d.join(".djinnscratch").join("jails").join("j2");
    fs::create_dir_all(&j).unwrap();
    let (code, err) = run(&["djinn", "bench", "--manifest-path", m, "--heldout"], &j, &[]);
    assert_eq!(code, 2, "{err}");
    assert!(err.contains("from a jail"), "{err}");
    let _ = fs::remove_dir_all(&d);
}
