//! The Lean sandbox (`cargo_djinn::sandbox`), through the built binary as its reaper: writes only
//! where allowed, and nothing left running once the command ends.

#[cfg(target_os = "linux")]
#[test]
fn the_sandbox_confines_writes_and_reaps() {
    use std::fs;
    use std::path::Path;
    let d = std::env::temp_dir().join(format!("djinn-cli-sandbox-{}", std::process::id()));
    let _ = fs::remove_dir_all(&d);
    fs::create_dir_all(&d).unwrap();
    let marker = d.join("w").join("daemon.pid");
    let mut sh = match cargo_djinn::sandbox::sandboxed(Path::new(env!("CARGO_BIN_EXE_cargo-djinn")), "sh", &d, &[d.join("w")], &d) {
        Ok(c) => c,
        // no Landlock on this kernel: nothing to test
        Err(e) if e.contains("Landlock is not available") => return,
        Err(e) => panic!("{e}"),
    };
    // a daemon (detached, own session) the command leaves behind, recording its pid
    sh.arg("-c").arg(format!(
        "echo a > w/ok; echo b > outside; echo c > \"$TMPDIR/t\"; echo d > /dev/null; setsid sh -c 'echo $$ > {}; exec sleep 60' & sleep 1; true",
        marker.display()
    ));
    let st = sh.status().unwrap();
    assert!(st.success(), "{st:?}");
    assert!(d.join("w/ok").exists());
    assert!(!d.join("outside").exists(), "a write outside the writable directories went through");
    assert!(d.join("sandbox-tmp/t").exists());
    let pid = fs::read_to_string(&marker).unwrap().trim().to_string();
    assert!(!Path::new(&format!("/proc/{pid}")).exists(), "the daemon {pid} outlived the sandboxed command");
    let _ = fs::remove_dir_all(&d);
}
