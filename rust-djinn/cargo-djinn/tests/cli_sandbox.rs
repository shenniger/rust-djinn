//! The Lean sandbox (`cargo_djinn::sandbox`), through the built binary as its reaper: reads and
//! writes only where allowed, no network sockets but Unix-domain ones, and nothing left running
//! once the command ends.

#[cfg(target_os = "linux")]
#[test]
fn the_sandbox_confines_files_sockets_and_processes() {
    use std::fs;
    use std::path::Path;
    let base = std::env::temp_dir().join(format!("djinn-cli-sandbox-{}", std::process::id()));
    let _ = fs::remove_dir_all(&base);
    let d = base.join("work");
    let secret = base.join("secret");
    fs::create_dir_all(&d).unwrap();
    fs::create_dir_all(&secret).unwrap();
    fs::write(secret.join("token"), "s3cret").unwrap();
    let marker = d.join("w").join("daemon.pid");
    let mut sh = match cargo_djinn::sandbox::sandboxed(Path::new(env!("CARGO_BIN_EXE_cargo-djinn")), "sh", &d, &[d.clone()], &[d.join("w")], &d) {
        Ok(c) => c,
        // no Landlock on this kernel: nothing to test
        Err(e) if e.contains("Landlock is not available") => return,
        Err(e) => panic!("{e}"),
    };
    let python = Path::new("/usr/bin/python3").exists();
    let net = if python {
        "python3 -I -c 'import socket\nfor f, t in ((socket.AF_INET, socket.SOCK_DGRAM), (socket.AF_INET6, socket.SOCK_DGRAM), (socket.AF_INET, socket.SOCK_RAW), (socket.AF_NETLINK, socket.SOCK_RAW)):\n    try:\n        socket.socket(f, t); print(\"OPENED\", f, t)\n    except OSError as e: print(\"refused\", f, t, e.errno)\nsocket.socket(socket.AF_UNIX, socket.SOCK_STREAM); socket.socketpair(); print(\"unix ok\")' > w/net.txt 2>&1"
    } else {
        "true"
    };
    // a daemon (detached, own session) the command leaves behind, recording its pid
    sh.arg("-c").arg(format!(
        "echo a > w/ok; echo b > outside; echo c > \"$TMPDIR/t\"; echo d > /dev/null; cat {} > w/stolen 2>/dev/null; {net}; setsid sh -c 'echo $$ > {}; exec sleep 60' & sleep 1; true",
        secret.join("token").display(),
        marker.display()
    ));
    let st = sh.status().unwrap();
    assert!(st.success(), "{st:?}");
    assert!(d.join("w/ok").exists());
    assert!(!d.join("outside").exists(), "a write outside the writable directories went through");
    assert!(d.join("sandbox-tmp/t").exists());
    assert_eq!(fs::read_to_string(d.join("w/stolen")).unwrap_or_default(), "", "a file outside the readable directories was read");
    if python {
        let net = fs::read_to_string(d.join("w/net.txt")).unwrap();
        println!("{net}");
        assert!(!net.contains("OPENED") && net.matches("refused").count() == 4 && net.contains("unix ok"), "{net}");
    }
    let pid = fs::read_to_string(&marker).unwrap().trim().to_string();
    assert!(!Path::new(&format!("/proc/{pid}")).exists(), "the daemon {pid} outlived the sandboxed command");
    let _ = fs::remove_dir_all(&base);
}
