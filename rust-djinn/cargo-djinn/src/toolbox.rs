//! The persistent toolbox of `optimize`: scripts in `<state_dir>/tools/`,
//! copied into every jail as `tools/` and grown from the scripts agents leave
//! in `newtools/`.

use crate::config::Config;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

pub fn tools_dir(cfg: &Config) -> PathBuf {
    cfg.state_dir().join("tools")
}

/// Create the persistent directory.
pub fn ensure(cfg: &Config) -> Result<PathBuf, String> {
    let d = tools_dir(cfg);
    fs::create_dir_all(&d).map_err(|e| format!("{}: {e}", d.display()))?;
    Ok(d)
}

/// The first line of a script's docstring (python: the module docstring;
/// shell and others: the first comment line after the shebang).
pub fn describe_script(path: &Path) -> String {
    let Ok(text) = fs::read_to_string(path) else { return String::new() };
    let is_py = path.extension().map(|e| e == "py").unwrap_or(false);
    if is_py {
        let mut rest = text.as_str();
        // skip the shebang, comments, blank lines and `from __future__` lines
        loop {
            let t = rest.trim_start();
            if t.starts_with('#') || t.starts_with("from __future__") {
                rest = match t.find('\n') {
                    Some(i) => &t[i + 1..],
                    None => "",
                };
            } else {
                rest = t;
                break;
            }
        }
        for q in ["\"\"\"", "'''"] {
            if let Some(r) = rest.strip_prefix(q) {
                let end = r.find(q).unwrap_or(r.len());
                let doc = r[..end].trim();
                return doc.lines().next().unwrap_or("").trim().to_string();
            }
        }
        return String::new();
    }
    for line in text.lines() {
        let t = line.trim();
        if t.starts_with("#!") || t.is_empty() {
            continue;
        }
        if let Some(c) = t.strip_prefix('#') {
            return c.trim().to_string();
        }
        break;
    }
    String::new()
}

/// Scripts of a tools directory, sorted: (name, description).
pub fn list(dir: &Path) -> Vec<(String, String)> {
    let mut v: Vec<(String, String)> = fs::read_dir(dir)
        .into_iter()
        .flatten()
        .flatten()
        .map(|e| e.path())
        .filter(|p| p.is_file() && (p.extension().map(|e| e == "py" || e == "sh").unwrap_or(false) || (p.extension().is_none() && is_executable(p))))
        .map(|p| {
            let name = p.file_name().unwrap().to_string_lossy().into_owned();
            (name, describe_script(&p))
        })
        .collect();
    v.sort();
    v
}

fn is_executable(p: &Path) -> bool {
    use std::os::unix::fs::PermissionsExt;
    fs::metadata(p).map(|m| m.permissions().mode() & 0o111 != 0).unwrap_or(false)
}

/// The markdown table of a tools directory for the prompt.
pub fn table(dir: &Path) -> String {
    let items = list(dir);
    if items.is_empty() {
        return "(no tools yet)\n".into();
    }
    let mut s = String::from("| tool | what it does |\n|---|---|\n");
    for (name, desc) in items {
        s.push_str(&format!("| `tools/{name}` | {} |\n", if desc.is_empty() { "(no docstring)".to_string() } else { desc.replace('|', "\\|") }));
    }
    s
}

/// Copy the persistent tools into a jail's `tools/` (`fs::copy` keeps the modes).
pub fn copy_into(src: &Path, jail: &Path) -> Result<(), String> {
    let dst = jail.join("tools");
    fs::create_dir_all(&dst).map_err(|e| format!("{}: {e}", dst.display()))?;
    for e in fs::read_dir(src).map_err(|e| format!("{}: {e}", src.display()))?.flatten() {
        let p = e.path();
        if p.is_file() {
            fs::copy(&p, dst.join(e.file_name())).map_err(|e| format!("{}: {e}", p.display()))?;
        }
    }
    fs::create_dir_all(jail.join("newtools")).map_err(|e| e.to_string())?;
    Ok(())
}

fn short_hash(text: &str) -> String {
    let mut h: u64 = 0xcbf29ce484222325;
    for b in text.bytes() {
        h ^= b as u64;
        h = h.wrapping_mul(0x100000001b3);
    }
    format!("{:08x}", (h & 0xffff_ffff) as u32)
}

/// Adopt the agent's `newtools/*.py|*.sh` into the persistent toolbox: a
/// script with a docstring whose `--help` exits 0 within 20 s. Returns the
/// adopted names.
pub fn adopt_newtools(jail: &Path, tools: &Path) -> Vec<String> {
    let mut adopted = Vec::new();
    // under DJINN_NO_LOCAL_RUNS the agent may not run its scripts here, and neither does the harness
    // (adopting runs `--help`): a missing tool is asked for with `./tools/request-tool`
    if crate::agent::no_local_runs() {
        return adopted;
    }
    let src = jail.join("newtools");
    let Ok(rd) = fs::read_dir(&src) else { return adopted };
    for e in rd.flatten() {
        let p = e.path();
        let ext = p.extension().map(|e| e.to_string_lossy().into_owned()).unwrap_or_default();
        if !p.is_file() || (ext != "py" && ext != "sh") {
            continue;
        }
        if describe_script(&p).is_empty() {
            continue;
        }
        let ok = if ext == "py" {
            Command::new("timeout").args(["20", "python3"]).arg(&p).arg("--help").stdout(std::process::Stdio::null()).stderr(std::process::Stdio::null()).status().map(|s| s.success()).unwrap_or(false)
        } else {
            Command::new("timeout").args(["20", "bash"]).arg(&p).arg("--help").stdout(std::process::Stdio::null()).stderr(std::process::Stdio::null()).status().map(|s| s.success()).unwrap_or(false)
        };
        if !ok {
            continue;
        }
        let name = p.file_name().unwrap().to_string_lossy().into_owned();
        let Ok(text) = fs::read_to_string(&p) else { continue };
        let target = tools.join(&name);
        let target = if target.exists() {
            if fs::read_to_string(&target).map(|t| t == text).unwrap_or(false) {
                continue; // the same script again
            }
            let stem = name.rsplit_once('.').map(|(s, _)| s.to_string()).unwrap_or(name.clone());
            tools.join(format!("{stem}_{}.{ext}", short_hash(&text)))
        } else {
            target
        };
        if fs::write(&target, &text).is_ok() {
            adopted.push(target.file_name().unwrap().to_string_lossy().into_owned());
        }
    }
    adopted
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn docstrings_and_table() {
        let d = std::env::temp_dir().join(format!("djinn-tools-{}", std::process::id()));
        fs::create_dir_all(&d).unwrap();
        fs::write(d.join("a.py"), "#!/usr/bin/env python3\n\"\"\"Counts things.\n\nLonger text.\"\"\"\nimport sys\n").unwrap();
        fs::write(d.join("b.sh"), "#!/bin/sh\n# Lists files.\nls\n").unwrap();
        assert_eq!(describe_script(&d.join("a.py")), "Counts things.");
        assert_eq!(describe_script(&d.join("b.sh")), "Lists files.");
        fs::write(d.join("profile"), "#!/bin/sh\n# Profiles the workload.\n").unwrap();
        fs::write(d.join("notes"), "# not a tool\n").unwrap();
        {
            use std::os::unix::fs::PermissionsExt;
            fs::set_permissions(d.join("profile"), fs::Permissions::from_mode(0o755)).unwrap();
        }
        let t = table(&d);
        assert!(t.contains("| `tools/a.py` | Counts things. |"));
        assert!(t.contains("| `tools/profile` | Profiles the workload. |"), "{t}");
        assert!(!t.contains("notes"));
        let _ = fs::remove_dir_all(&d);
    }

    #[test]
    fn adoption_needs_docstring_and_help() {
        let d = std::env::temp_dir().join(format!("djinn-adopt-{}", std::process::id()));
        let jail = d.join("jail");
        let tools = d.join("tools");
        fs::create_dir_all(jail.join("newtools")).unwrap();
        fs::create_dir_all(&tools).unwrap();
        fs::write(jail.join("newtools/good.py"), "\"\"\"A good tool.\"\"\"\nimport sys\nif '--help' in sys.argv:\n    print('usage'); sys.exit(0)\n").unwrap();
        fs::write(jail.join("newtools/nodoc.py"), "import sys\nsys.exit(0)\n").unwrap();
        fs::write(jail.join("newtools/bad.py"), "\"\"\"Breaks.\"\"\"\nimport sys\nsys.exit(3)\n").unwrap();
        let a = adopt_newtools(&jail, &tools);
        assert_eq!(a, vec!["good.py".to_string()]);
        // the same script again is not duplicated; a changed one gets a suffix
        assert!(adopt_newtools(&jail, &tools).is_empty());
        fs::write(jail.join("newtools/good.py"), "\"\"\"A good tool, v2.\"\"\"\nimport sys\nif '--help' in sys.argv:\n    print('usage'); sys.exit(0)\n").unwrap();
        let b = adopt_newtools(&jail, &tools);
        assert_eq!(b.len(), 1);
        assert!(b[0].starts_with("good_") && b[0].ends_with(".py"));
        let _ = fs::remove_dir_all(&d);
    }
}
