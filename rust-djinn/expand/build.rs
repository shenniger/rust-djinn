//! Writes `djinn-expand.toolchain` next to the binary: the channel of
//! `rust-toolchain.toml`. The driver links librustc_driver dynamically, so it
//! cannot even start outside the toolchain's environment and cannot be asked;
//! `cargo djinn` reads the sidecar and runs cargo under `rustup run <channel>`.
use std::path::PathBuf;
use std::{env, fs};

fn main() {
    println!("cargo:rerun-if-changed=rust-toolchain.toml");
    let pinned = fs::read_to_string("rust-toolchain.toml").unwrap_or_default();
    let channel = pinned.lines().find_map(|l| l.trim().strip_prefix("channel")).and_then(|r| r.split('"').nth(1)).unwrap_or("nightly").to_string();
    // OUT_DIR is target/<profile>/build/<pkg>[-<hash>|/<hash>]/out: the
    // binary's directory is the parent of that `build`
    let out = PathBuf::from(env::var("OUT_DIR").unwrap());
    if let Some(bin_dir) = out.ancestors().find(|a| a.file_name().is_some_and(|n| n == "build")).and_then(|b| b.parent()) {
        let _ = fs::write(bin_dir.join("djinn-expand.toolchain"), format!("{channel}\n"));
    }
}
