//! `cargo djinn implement`: set up a jail and run Claude Code or Codex in it,
//! in the foreground or in the background.

use crate::config::*;
use crate::status::{self, Job};
use crate::verify::{self, Log};
use std::fs;
use std::path::Path;
use std::process::{Command, Stdio};

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Agent {
    Claude,
    Codex,
    /// Oh My Pi (`omp`, github.com/can1357/oh-my-pi): any provider its models file configures
    Omp,
    /// `--agent-cmd "CMD ARGS"`: any command, run in the jail with the prompt on stdin; its output is the
    /// transcript (agent.log). No MCP server is configured for it and it gets no one-shot calls (post-mortem,
    /// ideator). A scheduler's own agent wrapper, or a deterministic stub in tests.
    Custom,
}

impl Agent {
    pub fn name(self) -> &'static str {
        match self {
            Agent::Claude => "claude",
            Agent::Codex => "codex",
            Agent::Omp => "omp",
            Agent::Custom => "custom",
        }
    }
}

pub struct Opts {
    pub agent: Agent,
    pub model: Option<String>,
    /// Bypass the agent's permission system (headless-cli's default). Off by
    /// default: the jail restricts the tools instead.
    pub yolo: bool,
    pub background: bool,
    pub extra_prompt: Option<String>,
    pub max_budget_usd: Option<String>,
    pub effort: Option<String>,
    /// Extra arguments passed verbatim to the agent CLI.
    pub extra_args: Vec<String>,
    /// Harness-enforced spending limit in USD (estimated from tokens).
    pub limit_usd: Option<f64>,
    /// `-B`: discard the existing solution and proofs and start over.
    pub from_scratch: bool,
    /// `--agent-cmd`: the command line of `Agent::Custom`
    pub agent_cmd: Vec<String>,
    /// `--agent-env KEY=VALUE` / `--agent-env-file FILE`: set in the agent's environment (credentials: an API
    /// key, a token, a config directory). Never written to run.sh, the job record or any log.
    pub agent_env: Vec<(String, String)>,
    /// `--max-minutes`: stop the agent after this long (an optimize round's time limit; fractions allowed)
    pub max_minutes: Option<f64>,
}

impl Opts {
    /// The defaults: Codex, nothing extra.
    pub fn new(agent: Agent) -> Opts {
        Opts { agent, model: None, yolo: false, background: false, extra_prompt: None, max_budget_usd: None, effort: None, extra_args: Vec::new(), limit_usd: None, from_scratch: false, agent_cmd: Vec::new(), agent_env: Vec::new(), max_minutes: None }
    }
}

/// `--agent-env-file`: `KEY=VALUE` lines (`#` comments, blank lines and a leading `export ` allowed; the value may
/// be quoted). The values are not echoed in errors.
pub fn parse_env_file(text: &str) -> Result<Vec<(String, String)>, String> {
    let mut out = Vec::new();
    for (n, line) in text.lines().enumerate() {
        let l = line.trim();
        if l.is_empty() || l.starts_with('#') {
            continue;
        }
        let l = l.strip_prefix("export ").unwrap_or(l);
        let (k, v) = parse_env_pair(l).map_err(|e| format!("line {}: {e}", n + 1))?;
        out.push((k, v));
    }
    Ok(out)
}

/// `KEY=VALUE`, the key a shell identifier; surrounding quotes on the value are dropped.
pub fn parse_env_pair(s: &str) -> Result<(String, String), String> {
    let (k, v) = s.split_once('=').ok_or("expected KEY=VALUE")?;
    let k = k.trim();
    if k.is_empty() || !k.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') || k.chars().next().is_some_and(|c| c.is_ascii_digit()) {
        return Err(format!("`{k}` is not a variable name"));
    }
    let v = v.trim();
    let v = if v.len() >= 2 && ((v.starts_with('"') && v.ends_with('"')) || (v.starts_with('\'') && v.ends_with('\''))) { &v[1..v.len() - 1] } else { v };
    Ok((k.to_string(), v.to_string()))
}

/// Split a `--args` string like a shell would (quotes and backslashes).
pub fn shell_words(s: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut cur = String::new();
    let mut quote: Option<char> = None;
    let mut has = false;
    let mut chars = s.chars().peekable();
    while let Some(c) = chars.next() {
        match quote {
            Some(q) if c == q => quote = None,
            Some('"') if c == '\\' => {
                if let Some(n) = chars.next() {
                    cur.push(n);
                }
            }
            Some(_) => cur.push(c),
            None if c == '\'' || c == '"' => {
                quote = Some(c);
                has = true;
            }
            None if c == '\\' => {
                if let Some(n) = chars.next() {
                    cur.push(n);
                    has = true;
                }
            }
            None if c.is_whitespace() => {
                if has || !cur.is_empty() {
                    out.push(std::mem::take(&mut cur));
                    has = false;
                }
            }
            None => {
                cur.push(c);
                has = true;
            }
        }
    }
    if has || !cur.is_empty() {
        out.push(cur);
    }
    out
}

/// Claude Code tools the jail allows (without `--yolo`). Shell commands are
/// prefix patterns; anything else is denied without a prompt. The guide
/// prints this list so the agent does not discover it by trial.
pub const ALLOWED_TOOLS: &[&str] = &[
    "Read", "Edit", "MultiEdit", "Write", "Glob", "Grep", "LS",
    "mcp__djinn__verify", "mcp__djinn__status",
    "Bash(./verify*)", "Bash(./status*)", "Bash(./bench*)", "Bash(./verus-check*)", "Bash(./rocq-check*)", "Bash(./tools/*)", "Bash(tools/*)", "Bash(./newtools/*)", "Bash(newtools/*)",
    "Bash(lake *)", "Bash(lake)", "Bash(cd *)", "Bash(timeout *)",
    "Bash(cargo build*)", "Bash(cargo check*)", "Bash(cargo test*)", "Bash(cargo clippy*)", "Bash(cargo run*)", "Bash(cargo bench*)",
    "Bash(cat *)", "Bash(ls*)", "Bash(grep *)", "Bash(rg *)", "Bash(head *)", "Bash(tail *)", "Bash(wc *)", "Bash(find *)",
    "Bash(sed *)", "Bash(awk *)", "Bash(diff *)", "Bash(sort *)", "Bash(uniq *)", "Bash(echo *)", "Bash(python3 *)", "Bash(cp *)", "Bash(mv *)", "Bash(mkdir *)",
];

/// `DJINN_NO_LOCAL_RUNS=1` (set by the fleet's optimize lanes): the agent runs nothing of its own
/// on this machine. It edits, compiles (`cargo build`/`check`), verifies and measures through the
/// fleet (`./bench`, `./tools/profile`); running the crate's code or any program it writes (the
/// runner, examples, tests, `python3`, `timeout`, `perf`, its `newtools/`) is denied, and a tool it
/// lacks is asked for with `./tools/request-tool`. Implement runs (Codex) are unaffected.
pub fn no_local_runs() -> bool {
    std::env::var("DJINN_NO_LOCAL_RUNS").is_ok_and(|v| !v.trim().is_empty() && v.trim() != "0")
}

/// The Claude Code tools under `DJINN_NO_LOCAL_RUNS`.
pub const NO_LOCAL_RUNS_TOOLS: &[&str] = &[
    "Read", "Edit", "MultiEdit", "Write", "Glob", "Grep", "LS",
    "mcp__djinn__verify", "mcp__djinn__status",
    "Bash(./verify*)", "Bash(./status*)", "Bash(./bench*)", "Bash(./verus-check*)", "Bash(./rocq-check*)",
    "Bash(./tools/profile*)", "Bash(tools/profile*)", "Bash(./tools/request-tool*)", "Bash(tools/request-tool*)",
    // exact: the toolbox's waiter, not any other name that starts with these letters
    "Bash(./tools/wait)", "Bash(./tools/wait *)", "Bash(tools/wait)", "Bash(tools/wait *)",
    "Bash(lake build*)", "Bash(lake env lean *)", "Bash(cd *)",
    "Bash(cargo build*)", "Bash(cargo check*)", "Bash(cargo clippy*)", "Bash(cargo rustc*)",
    "Bash(objdump *)", "Bash(nm *)",
    "Bash(cat *)", "Bash(ls*)", "Bash(grep *)", "Bash(head *)", "Bash(tail *)", "Bash(wc *)", "Bash(find *)",
    "Bash(awk *)", "Bash(diff *)", "Bash(sort *)", "Bash(uniq *)", "Bash(echo *)", "Bash(cp *)", "Bash(mv *)", "Bash(mkdir *)",
];

/// Denied outright under `DJINN_NO_LOCAL_RUNS` (deny rules win over every allow, Claude Code's
/// built-in ones included): the ways to run code here.
pub const NO_LOCAL_RUNS_DENIED: &[&str] = &[
    "Bash(cargo run*)", "Bash(cargo test*)", "Bash(cargo bench*)", "Bash(cargo nextest*)", "Bash(cargo miri*)",
    "Bash(python*)", "Bash(pypy*)", "Bash(perl *)", "Bash(ruby *)", "Bash(node *)",
    "Bash(timeout *)", "Bash(taskset *)", "Bash(nice *)", "Bash(time *)", "Bash(env *)", "Bash(xargs *)",
    // not a way to run code, but Claude Code lets it through unasked: waiting is `./tools/wait`'s
    "Bash(sleep)", "Bash(sleep *)",
    "Bash(perf *)", "Bash(valgrind *)", "Bash(gdb *)", "Bash(strace *)", "Bash(ltrace *)", "Bash(hyperfine *)",
    "Bash(bash *)", "Bash(sh *)", "Bash(zsh *)", "Bash(exec *)", "Bash(source *)",
    "Bash(./target/*)", "Bash(target/*)", "Bash(./newtools/*)", "Bash(newtools/*)",
    "Bash(lake exe*)", "Bash(lake env ./*)", "Bash(lake env /*)",
    // run programs through options: `sed 'e CMD'`, `rg --pre CMD`, `sort --compress-program=CMD`
    // (the Read, Grep and Edit tools do what they are for here)
    "Bash(sed *)", "Bash(rg *)", "Bash(sort *--compress-program*)",
];

/// The allowed tools of this run, and the denied ones (empty unless `DJINN_NO_LOCAL_RUNS`).
pub fn allowed_tools() -> (Vec<&'static str>, Vec<&'static str>) {
    allowed_tools_for(no_local_runs())
}

pub fn allowed_tools_for(no_runs: bool) -> (Vec<&'static str>, Vec<&'static str>) {
    if no_runs {
        (NO_LOCAL_RUNS_TOOLS.to_vec(), NO_LOCAL_RUNS_DENIED.to_vec())
    } else {
        (ALLOWED_TOOLS.to_vec(), Vec::new())
    }
}

/// `--permission-prompts none` (Claude Code 2.1.259 and later): a call that
/// would prompt is denied at once rather than waited on — even with a
/// permission host passed through `--args` — and the agent is told not to
/// retry it. Older versions reject the flag as an unknown option, so it is
/// passed only when the installed `claude` takes it (checked once, with a
/// warning when it does not).
fn claude_permission_prompts_args() -> Vec<String> {
    static SUPPORTED: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    let ok = *SUPPORTED.get_or_init(|| {
        let out = |arg: &str| Command::new("claude").arg(arg).stdin(Stdio::null()).output().ok().filter(|o| o.status.success()).map(|o| String::from_utf8_lossy(&o.stdout).into_owned()).unwrap_or_default();
        let version = out("--version");
        let parsed = version.split(|c: char| !c.is_ascii_digit() && c != '.').find_map(|w| {
            let mut it = w.split('.').map(|n| n.parse::<u64>().ok());
            Some((it.next()??, it.next()??, it.next()??))
        });
        let ok = match parsed {
            Some(v) => v >= (2, 1, 259),
            None => out("--help").contains("--permission-prompts"),
        };
        if !ok {
            eprintln!("warning: Claude Code {} does not take `--permission-prompts none` (2.1.259 or later does): a denied tool call may be retried, and a permission host given through --args would be waited on; consider updating", version.trim());
        }
        ok
    });
    if ok {
        vec!["--permission-prompts".to_string(), "none".to_string()]
    } else {
        Vec::new()
    }
}

/// Claude Code's permission arguments for a jail.
fn claude_permission_args(jail: &Path, yolo: bool, no_runs: bool) -> Vec<String> {
    let s = |x: &str| x.to_string();
    let mut a = Vec::new();
    if yolo && no_runs {
        eprintln!("DJINN_NO_LOCAL_RUNS: --yolo ignored (the permission list is the ban)");
    }
    if yolo && !no_runs {
        a.push(s("--dangerously-skip-permissions"));
        return a;
    }
    let (allowed, denied) = allowed_tools_for(no_runs);
    a.extend([s("--permission-mode"), s("acceptEdits"), s("--allowedTools")]);
    a.extend(allowed.iter().map(|t| s(t)));
    // the jail scripts, when the agent spells them with an absolute path
    let scripts: &[&str] = if no_runs { &["verify", "status", "bench", "verus-check", "tools/profile", "tools/request-tool"] } else { &["verify", "status", "bench", "rocq-check"] };
    for sc in scripts {
        a.push(format!("Bash({}/{sc}*)", jail.display()));
    }
    if no_runs {
        a.push(format!("Bash({}/tools/wait)", jail.display()));
        a.push(format!("Bash({}/tools/wait *)", jail.display()));
    }
    if !denied.is_empty() {
        a.push(s("--disallowedTools"));
        a.extend(denied.iter().map(|t| s(t)));
    }
    a
}
fn sh_quote(s: &str) -> String {
    format!("'{}'", s.replace('\'', "'\\''"))
}

fn task_prompt(cfg: &Config, extra: Option<&str>, existing: Option<&str>) -> String {
    if cfg.is_verus() {
        return task_prompt_verus(cfg, extra, existing);
    }
    if cfg.is_rocq() {
        return task_prompt_rocq(cfg, extra, existing);
    }
    let mut p = format!(
        "You are the implementer in a Djinn-on-Aeneas project. The human has written a specification \
(`{spec}`, read-only); your job is to implement every `func` in Rust under `{sol}/` and to \
prove every obligation in `{proofs}/{ns}/Proofs.lean`, until the verifier prints PASS.\n\n\
Start by reading `GUIDE.md` (in this directory) completely: it lists the obligations, the files you may edit, \
and the Aeneas proof patterns that work.\n\n\
Rules:\n\
- Edit only `{sol}/` and `{proofs}/{ns}/Proofs.lean` (helper files may go under `{proofs}/{ns}/Proofs/`). \
Every other file is regenerated by the verifier; edits to them are discarded, and the specification \
cannot be changed.\n\
- No `unsafe`, no `sorry`, no `axiom`, no `native_decide`, no `partial`, no `implemented_by`/`extern`: the \
axiom audit rejects them.\n\
- Judge your work only with the `verify` tool (MCP server `djinn`; `./verify` from this directory does \
the same). It syncs your files into the real crate, runs the whole gate and refreshes `{proofs}/{ns}/Code/` \
with the Aeneas model of your Rust. Use `lake build` / `lake env lean {proofs}/{ns}/Proofs.lean` from \
`{proofs}/` for fast iteration between verifies.\n\
- Follow the guide's order of work: the specification-level obligations first (an ambiguous or \
contradictory specification must be reported, not implemented), then the Rust, then `verify` to obtain \
the Aeneas model, then `impl_correct`. Loop until `verify` prints PASS.\n\
- When it passes, stop and summarize what you did. If you are stuck after serious effort, stop and \
explain precisely which obligation blocks you and why.\n",
        spec = cfg.specs_display(),
        ns = cfg.ns,
        sol = cfg.sol_rel(),
        proofs = cfg.proofs_rel()
    );
    if let Some(st) = existing {
        p.push_str(&format!(
            "\nThere is existing work from earlier runs in `{}/` and `{}/` — reuse it. Keep \
everything that already passes; complete or repair only what the status below shows as missing, drafted \
or broken. If the specification changed since that work was written, some obligations may have new \
statements and new stubs were appended to `Proofs.lean` (theorems and implementations of declarations \
that no longer exist have already been archived away). Current status:\n\n",
            cfg.sol_rel(),
            cfg.proofs_rel()
        ));
        p.push_str(st);
        p.push('\n');
    }
    if let Some(e) = extra {
        p.push_str("\nAdditional instructions from the human:\n");
        p.push_str(e);
        p.push('\n');
    }
    p
}

fn task_prompt_rocq(cfg: &Config, extra: Option<&str>, existing: Option<&str>) -> String {
    let mut p = format!(
        "You are the implementer in a Djinn-on-Aeneas project with the Rocq backend. The human has written a \
specification (`{spec}`, read-only, with the Rocq definitions it names under `{project}/Defs/`); your job is to \
implement every `fn` in safe Rust under `{sol}/` and to prove every obligation in `{proofs}`, until the verifier \
prints PASS.\n\n\
Start by reading `GUIDE.md` (in this directory) completely: it lists the obligations, the files you may edit, \
the libraries your proofs may use and the proof patterns that work.\n\n\
Rules:\n\
- Edit only `{sol}/` and `{proofs}` (helper files may go under `{helpers}/`; experiments in \
`{project}/Scratch*.v`). Every other file is regenerated by the verifier; edits to them are discarded, and the \
specification cannot be changed.\n\
- No `unsafe`, no `Axiom`/`Parameter`, no `Admitted` in the end, no checker flags: the axiom audit and \
`rocqchk` reject them.\n\
- Judge your work only with the `verify` tool (MCP server `djinn`; `./verify` from this directory does the \
same). It syncs your files into the real crate, runs the whole gate and refreshes the trusted files in the jail, \
`Code_Funs.v` (the Aeneas model of your Rust) included. Use `./rocq-check` for fast iteration between verifies.\n\
- Follow the guide's order of work: the specification-level obligations first (an ambiguous or contradictory \
specification must be reported, not implemented), then the Rust, then `verify` to obtain the Aeneas model, then \
`impl_correct`. Loop until `verify` prints PASS.\n\
- When it passes, stop and summarize what you did. If you are stuck after serious effort, stop and explain \
precisely which obligation blocks you and why.\n",
        spec = cfg.specs_display(),
        project = cfg.proof_root_rel(),
        sol = cfg.sol_rel(),
        proofs = cfg.proof_main_rel(),
        helpers = cfg.proof_helpers_rel(),
    );
    if let Some(st) = existing {
        p.push_str(&format!(
            "\nThere is existing work from earlier runs in `{}/` and `{}` — reuse it. Keep everything that already \
passes; complete or repair only what the status below shows as missing, drafted or broken. Current status:\n\n",
            cfg.sol_rel(),
            cfg.proof_main_rel()
        ));
        p.push_str(st);
        p.push('\n');
    }
    if let Some(e) = extra {
        p.push_str("\nAdditional instructions from the human:\n");
        p.push_str(e);
        p.push('\n');
    }
    p
}

fn task_prompt_verus(cfg: &Config, extra: Option<&str>, existing: Option<&str>) -> String {
    let mut p = format!(
        "You are the implementer in a Djinn-on-Verus project. The human has written a specification \
(`{spec}`, read-only); your job is to implement every `fn` in Rust (with Verus annotations, inside \
`verus! {{ … }}`) under `{sol}/` and to prove every obligation in `{proofs}`, until the verifier prints PASS.\n\n\
Start by reading `GUIDE.md` (in this directory) completely: it lists the obligations, the files you may edit, \
how the specification reads in Verus, and the Verus you will need.\n\n\
Rules:\n\
- Edit only `{sol}/` and `{proofs}` (helper modules may go under `{helpers}/`). Every other file is \
regenerated by the verifier; edits to them are discarded, and the specification cannot be changed.\n\
- No `unsafe`, no `assume`/`admit`/`axiom`, no `#[verifier::external*]`, no `assume_specification`, no \
`exec_allows_no_decreases_clause`, no `#[cfg]`/`include!`/`env!`: the verifier's audit and Verus's \
`--no-cheating` reject them.\n\
- Judge your work only with the `verify` tool (MCP server `djinn`; `./verify` from this directory does \
the same). It syncs your files into the real crate, builds it, audits your files, regenerates the trusted \
files and runs Verus on the whole project. Use `./verus-check` for fast iteration between verifies.\n\
- Follow the guide's order of work: the specification-level obligations first (an ambiguous or \
contradictory specification must be reported, not implemented), then the Rust with its contracts, loop \
invariants and `decreases` clauses. Loop until `verify` prints PASS.\n\
- When it passes, stop and summarize what you did. If you are stuck after serious effort, stop and \
explain precisely which obligation blocks you and why.\n",
        spec = cfg.specs_display(),
        sol = cfg.sol_rel(),
        proofs = cfg.proof_main_rel(),
        helpers = cfg.proof_helpers_rel(),
    );
    if let Some(st) = existing {
        p.push_str(&format!(
            "\nThere is existing work from earlier runs in `{}/` and `{}` — reuse it. Keep \
everything that already passes; complete or repair only what the status below shows as missing, drafted \
or broken. If the specification changed since that work was written, some obligations may have new \
statements and new stubs were appended to `{}` (proof functions and implementations of declarations \
that no longer exist have already been archived away). Current status:\n\n",
            cfg.sol_rel(),
            cfg.proof_main_rel(),
            cfg.proof_main_rel()
        ));
        p.push_str(st);
        p.push('\n');
    }
    if let Some(e) = extra {
        p.push_str("\nAdditional instructions from the human:\n");
        p.push_str(e);
        p.push('\n');
    }
    p
}

/// Move the existing solution and proofs out of the way (`-B`).
/// Move the LLM's work (solution, Proofs.lean, helper proofs) into
/// `.djinnscratch/backup/<time>/`, leave an empty solution, and drop the
/// derived files (Aeneas model, name table, report). Used by `-B` and `clean`.
pub fn reset_work(cfg: &Config) -> Result<std::path::PathBuf, String> {
    ensure_no_running_job(cfg)?;
    let backup = cfg.state_dir().join("backup").join(id_time(now()));
    fs::create_dir_all(&backup).map_err(|e| e.to_string())?;
    let sol = cfg.solution_dir();
    if sol.exists() {
        let _ = fs::rename(&sol, backup.join("solution"));
    }
    fs::create_dir_all(&sol).map_err(|e| e.to_string())?;
    fs::write(sol.join("mod.rs"), if cfg.is_verus() { "//! LLM-owned.\nuse vstd::prelude::*;\n\nverus! {\n\n} // verus!\n" } else { "//! LLM-owned.\n" }).map_err(|e| e.to_string())?;
    let proofs = cfg.proof_main();
    if proofs.exists() {
        let _ = fs::rename(&proofs, backup.join(proof_main_name(cfg)));
    }
    let helpers = cfg.proof_helpers();
    if helpers.exists() {
        let _ = fs::rename(&helpers, backup.join(proof_helpers_name(cfg)));
    }
    // the optimize history (and its checkpoint) belongs to the old implementation
    let opt_log = crate::optimize::OptimizeLog::path(cfg);
    if opt_log.exists() {
        let _ = fs::rename(&opt_log, backup.join("optimize.json"));
    }
    let _ = fs::remove_dir_all(cfg.state_dir().join("optimize"));
    // the Aeneas model of the old implementation must not leak into the new run
    if cfg.is_rocq() {
        for e in fs::read_dir(cfg.rocq_proofs()).into_iter().flatten().flatten() {
            if e.file_name().to_string_lossy().starts_with("Code_") {
                let _ = fs::remove_file(e.path());
            }
        }
    } else {
        let _ = fs::remove_dir_all(cfg.lean_dir().join("Code"));
    }
    let _ = fs::remove_file(cfg.translation_path());
    let _ = fs::remove_dir_all(cfg.verus_dir.join("target"));
    let _ = fs::remove_file(verify::Report::path(cfg));
    Ok(backup)
}

/// The names the backups use for the proof file and the helper directory:
/// `Proofs.lean` / `Proofs`, or `proofs.rs` / `proofs`.
fn proof_main_name(cfg: &Config) -> String {
    cfg.proof_main().file_name().map(|n| n.to_string_lossy().into_owned()).unwrap_or_else(|| "Proofs.lean".into())
}

fn proof_helpers_name(cfg: &Config) -> String {
    cfg.proof_helpers().file_name().map(|n| n.to_string_lossy().into_owned()).unwrap_or_else(|| "Proofs".into())
}

/// A backup directory's contents in one line.
fn describe_backup(dir: &Path) -> String {
    let fns = verify::solution_fns_in(&dir.join("solution")).len();
    let (proofs, what) = match fs::read_to_string(dir.join("Proofs.lean")) {
        Ok(t) => (t.matches("theorem ").count(), "theorem(s)"),
        Err(_) => (fs::read_to_string(dir.join("proofs.rs")).map(|t| t.matches("proof fn ").count()).unwrap_or(0), "proof fn(s)"),
    };
    let helpers = fs::read_dir(dir.join("Proofs")).or_else(|_| fs::read_dir(dir.join("proofs"))).map(|r| r.count()).unwrap_or(0);
    format!("{fns} implemented function(s), {proofs} {what}{}", if helpers > 0 { format!(", {helpers} helper file(s)") } else { String::new() })
}

pub fn backups(cfg: &Config) -> Vec<std::path::PathBuf> {
    let mut v: Vec<std::path::PathBuf> = fs::read_dir(cfg.state_dir().join("backup")).into_iter().flatten().flatten().map(|e| e.path()).filter(|p| p.is_dir()).collect();
    v.sort();
    v
}

/// `cargo djinn clean --list`.
pub fn list_backups(cfg: &Config) -> Result<(), String> {
    let b = backups(cfg);
    if b.is_empty() {
        eprintln!("no backups in {}", cfg.rel(&cfg.state_dir().join("backup")));
        return Ok(());
    }
    for d in &b {
        eprintln!("  {}  {}", d.file_name().unwrap().to_string_lossy(), describe_backup(d));
    }
    eprintln!("restore one with `cargo djinn clean --restore <ID>` (the latest without an ID)");
    Ok(())
}

/// `cargo djinn clean --restore [ID]`: bring a backup (written by `clean` or
/// by `-B`) back as the crate's solution and proofs, then verify. Work present
/// in the crate is archived first, so nothing is lost by restoring.
pub fn restore(cfg: &Config, id: Option<&str>) -> Result<bool, String> {
    ensure_no_running_job(cfg)?;
    let all = backups(cfg);
    let src = match id {
        Some(id) => all.iter().find(|p| p.file_name().map(|n| n == id).unwrap_or(false)).cloned().ok_or_else(|| format!("no backup `{id}`; `cargo djinn clean --list` shows them"))?,
        None => all.last().cloned().ok_or("no backups to restore")?,
    };
    let name = src.file_name().unwrap().to_string_lossy().into_owned();
    // current work, if any, goes to a backup of its own (reset_work also drops the derived files)
    let has_work = !verify::solution_fns(cfg).is_empty() || verify::proofs_started(cfg);
    if has_work {
        let b = reset_work(cfg)?;
        eprintln!("current solution and proofs archived to {}", b.display());
    } else {
        let _ = fs::remove_dir_all(cfg.lean_dir().join("Code"));
        let _ = fs::remove_file(cfg.translation_path());
    }
    // the backup's files, into place
    if src.join("solution").is_dir() {
        let _ = fs::remove_dir_all(cfg.solution_dir());
        copy_tree(&src.join("solution"), &cfg.solution_dir())?;
    }
    verify::translate(cfg, &mut Log::new(false))?; // the trusted files (and the project scaffolding), if missing
    let (main, helpers) = (proof_main_name(cfg), proof_helpers_name(cfg));
    if src.join(&main).exists() {
        fs::copy(src.join(&main), cfg.proof_main()).map_err(|e| e.to_string())?;
    }
    if src.join(&helpers).is_dir() {
        let _ = fs::remove_dir_all(cfg.proof_helpers());
        copy_tree(&src.join(&helpers), &cfg.proof_helpers())?;
    }
    // its optimize history, which a later `optimize` resumes
    if src.join("optimize.json").exists() {
        let _ = fs::copy(src.join("optimize.json"), crate::optimize::OptimizeLog::path(cfg));
    }
    eprintln!("restored backup {name} ({}); verifying", describe_backup(&src));
    let r = verify::verify(cfg, None, &mut Log::new(true));
    eprintln!("{}", r.summary());
    Ok(r.pass)
}

fn copy_tree(src: &Path, dst: &Path) -> Result<(), String> {
    fs::create_dir_all(dst).map_err(|e| format!("{}: {e}", dst.display()))?;
    for e in fs::read_dir(src).map_err(|e| format!("{}: {e}", src.display()))?.flatten() {
        let p = e.path();
        let d = dst.join(e.file_name());
        if p.is_dir() {
            copy_tree(&p, &d)?;
        } else {
            fs::copy(&p, &d).map_err(|e| format!("{}: {e}", p.display()))?;
        }
    }
    Ok(())
}

/// `cargo djinn clean`: archive the implementation and proofs in the backup
/// directory and remove everything derived from them, so the crate is back to
/// "never attempted" (the next `cargo build` says so; `implement` starts over).
/// Jobs, jails and earlier backups are kept.
pub fn clean(cfg: &Config) -> Result<(), String> {
    let had_solution = verify::solution_fns(cfg).len();
    let had_proofs = cfg.proof_main().exists();
    let backup = reset_work(cfg)?;
    // the regenerated files (Lean: Spec, Obligations, Audit, Code; Verus: the
    // verification crate) and the build cache of this project
    if cfg.is_verus() {
        let _ = fs::remove_dir_all(cfg.verus_dir.join("src"));
        let _ = fs::remove_dir_all(cfg.verus_dir.join("target"));
    } else if cfg.is_rocq() {
        // the generated files and the build output; `Defs/` is the specification's
        let dir = cfg.rocq_proofs();
        for e in fs::read_dir(&dir).into_iter().flatten().flatten() {
            let p = e.path();
            if p.is_file() {
                let _ = fs::remove_file(&p);
            }
        }
        crate::verify_rocq::clean_build(&dir);
    } else {
        let _ = fs::remove_dir_all(cfg.lean_dir());
        let _ = fs::remove_dir_all(cfg.proofs.join(".lake").join("build"));
    }
    let _ = fs::remove_file(cfg.state_dir().join(format!("{}.llbc", cfg.crate_name)));
    let _ = fs::remove_file(verify::Report::log_path(cfg));
    let _ = fs::remove_dir_all(cfg.state_dir().join("bench"));
    eprintln!(
        "archived {} implemented function(s) and {} to {}",
        had_solution,
        if had_proofs { "the proofs" } else { "no proofs" },
        backup.display()
    );
    if cfg.is_rocq() {
        eprintln!("removed the generated Rocq files and the Aeneas model ({}), the report and the build output", cfg.rel(&cfg.rocq_proofs()));
    } else if cfg.is_verus() {
        eprintln!("removed the generated verification crate ({}), the report and the build cache", cfg.rel(&cfg.verus_dir.join("src")));
    } else {
        eprintln!("removed the generated Lean ({}), the Aeneas model, the report and the build cache", cfg.rel(&cfg.lean_dir()));
    }
    eprintln!("restore: `cargo djinn clean --restore`, or copy `solution/` and `{}` back from the backup and run `cargo djinn verify`", proof_main_name(cfg));
    Ok(())
}

/// The wrapper script of a run: records start/end and the agent's exit code.
/// With `DJINN_DRIVER_PID` set in the environment (foreground runs), a
/// watchdog kills the whole process group as soon as the driver is gone, so
/// an agent never outlives a driver that died by SIGKILL, SIGHUP or a crash;
/// background runs and manual `bash run.sh` re-runs have no driver to watch.
fn run_script(jail: &Path, argv: &[String], log: &Path) -> String {
    run_script_with(jail, argv, log, "PROMPT.md")
}

/// `run_script` with the prompt read from `prompt` (a file in the jail).
fn run_script_with(jail: &Path, argv: &[String], log: &Path, prompt: &str) -> String {
    format!(
        "#!/bin/bash\n# how the agent was invoked; re-run with `bash run.sh`\ncd {jail}\n\
if [ -n \"$DJINN_DRIVER_PID\" ]; then\n\
  ( while kill -0 \"$DJINN_DRIVER_PID\" 2>/dev/null; do sleep 2; done; echo driver-died > exit-code; date +%s > ended; kill -TERM -$$ 2>/dev/null; sleep 2; kill -KILL -$$ 2>/dev/null ) &\n\
  WATCHDOG=$!\n\
fi\n\
date +%s > started\n{cmd} < {prompt} 2>&1 | tee -a {log}\necho \"${{PIPESTATUS[0]}}\" > exit-code\ndate +%s > ended\n\
[ -n \"$WATCHDOG\" ] && kill \"$WATCHDOG\" 2>/dev/null\nexit 0\n",
        jail = sh_quote(&jail.to_string_lossy()),
        cmd = argv.iter().map(|a| sh_quote(a)).collect::<Vec<_>>().join(" "),
        log = sh_quote(&log.to_string_lossy()),
        prompt = sh_quote(prompt)
    )
}

/// Stop a run's process group: TERM, a grace period, KILL; record the outcome.
fn kill_run(pid: u32, jail: &Path, why: &str) {
    let _ = Command::new("kill").args(["-TERM", &format!("-{pid}")]).output();
    std::thread::sleep(std::time::Duration::from_secs(2));
    let _ = Command::new("kill").args(["-KILL", &format!("-{pid}")]).output();
    let _ = fs::write(jail.join("exit-code"), format!("{why}\n"));
    let _ = fs::write(jail.join("ended"), format!("{}\n", now()));
}

fn agent_argv(cfg: &Config, opts: &Opts, jail: &Path, bin: &Path, manifest: &Path) -> Vec<String> {
    agent_argv_resume(cfg, opts, jail, bin, manifest, None)
}

/// `agent_argv`, continuing the session `resume` (Claude Code: `--resume`; a custom agent gets it in its environment,
/// `DJINN_RESUME_SESSION`).
fn agent_argv_resume(cfg: &Config, opts: &Opts, jail: &Path, bin: &Path, manifest: &Path, resume: Option<&str>) -> Vec<String> {
    let s = |x: &str| x.to_string();
    match opts.agent {
        Agent::Custom => {
            let mut a = opts.agent_cmd.clone();
            a.extend(opts.extra_args.iter().cloned());
            a
        }
        Agent::Claude => {
            let mut a = vec![
                s("claude"),
                s("-p"),
                s("--verbose"),
                s("--output-format"),
                s("stream-json"),
                s("--mcp-config"),
                s(".mcp.json"),
                s("--strict-mcp-config"),
            ];
            if let Some(sid) = resume {
                a.extend([s("--resume"), s(sid)]);
            }
            a.extend(claude_permission_prompts_args());
            a.extend(claude_permission_args(jail, opts.yolo, no_local_runs()));
            if let Some(m) = &opts.model {
                a.extend([s("--model"), m.clone()]);
            }
            if let Some(b) = &opts.max_budget_usd {
                a.extend([s("--max-budget-usd"), b.clone()]);
            }
            if let Some(e) = &opts.effort {
                a.extend([s("--effort"), e.clone()]);
            }
            if opts.max_budget_usd.is_none() {
                if let Some(l) = opts.limit_usd {
                    a.extend([s("--max-budget-usd"), format!("{l}")]);
                }
            }
            a.extend(opts.extra_args.iter().cloned());
            a
        }
        Agent::Codex => {
            let mut a = vec![
                s("codex"),
                s("exec"),
                s("-C"),
                jail.to_string_lossy().into_owned(),
                s("--skip-git-repo-check"),
                s("--json"),
                s("-o"),
                jail.join("last-message.txt").to_string_lossy().into_owned(),
                s("-c"),
                format!("mcp_servers.djinn.command={}", toml_str(&bin.to_string_lossy())),
                s("-c"),
                format!(
                    "mcp_servers.djinn.args=[{}]",
                    {
                        let mut margs = vec![
                            toml_str("mcp"),
                            toml_str("--backend"),
                            toml_str(&std::env::var("DJINN_BACKEND").unwrap_or_else(|_| "lean".into())),
                        ];
                        for fa in cfg.cargo_feature_args() {
                            margs.push(toml_str(&fa));
                        }
                        margs.extend([
                            toml_str("--jail"),
                            toml_str(&jail.to_string_lossy()),
                            toml_str("--manifest-path"),
                            toml_str(&manifest.to_string_lossy()),
                        ]);
                        margs.join(",")
                    }
                ),
                s("-c"),
                s("approval_policy=\"never\""),
                s("-c"),
                s("mcp_servers.djinn.default_tools_approval_mode=\"auto\""),
                // a verify runs Charon, Aeneas and lake: well over Codex's default tool timeout; a full
                // gate of the big drop-ins (WebP) takes ~40 min, so 1800 s cut it off (2026-11-07): 2 h
                s("-c"),
                s("mcp_servers.djinn.tool_timeout_sec=7200"),
            ];
            // Codex starts the server without this environment: the Lean parallelism knobs
            let knobs = crate::verify::lake_knobs();
            if !knobs.is_empty() {
                let t: Vec<String> = knobs.iter().map(|(k, v)| format!("{k}={}", toml_str(v))).collect();
                a.extend([s("-c"), format!("mcp_servers.djinn.env={{{}}}", t.join(","))]);
            }
            if opts.yolo {
                a.push(s("--dangerously-bypass-approvals-and-sandbox"));
            } else {
                a.extend([s("--sandbox"), s("workspace-write")]);
            }
            if let Some(m) = &opts.model {
                a.extend([s("-m"), m.clone()]);
            }
            if let Some(e) = &opts.effort {
                a.extend([s("-c"), format!("model_reasoning_effort={}", toml_str(e))]);
            }
            a.extend(opts.extra_args.iter().cloned());
            a.push(s("-"));
            a
        }
        Agent::Omp => {
            // Oh My Pi in print mode with its JSON event stream; the prompt arrives on stdin
            // (run.sh feeds PROMPT.md), the djinn MCP server comes from the jail's `.mcp.json`,
            // which omp reads as project MCP config. omp has no sandbox and no per-command
            // allowlist: tool calls are auto-approved (`--approval-mode yolo`), so the jail's
            // protection is the sync-back rule (only the solution and proofs are taken back),
            // not a restricted shell. A verify runs Charon, Aeneas and lake: MCP calls may take
            // 30 minutes. The provider, key and profile are omp's own configuration: pass
            // `--args "--profile NAME"` to use an isolated profile.
            let mut a = vec![
                s("env"),
                s("OMP_MCP_TIMEOUT_MS=1800000"),
                s("omp"),
                s("-p"),
                s("--mode"),
                s("json"),
                s("--cwd"),
                jail.to_string_lossy().into_owned(),
                s("--approval-mode"),
                s("yolo"),
                s("--session-dir"),
                jail.join("omp-sessions").to_string_lossy().into_owned(),
                s("--no-title"),
            ];
            if let Some(m) = &opts.model {
                a.extend([s("--model"), m.clone()]);
            }
            // omp's thinking levels: off, minimal, low, medium, high, xhigh, max, auto
            a.extend([s("--thinking"), opts.effort.clone().unwrap_or_else(|| s("high"))]);
            a.extend(opts.extra_args.iter().cloned());
            a
        }
    }
}

fn toml_str(s: &str) -> String {
    format!("\"{}\"", s.replace('\\', "\\\\").replace('"', "\\\""))
}

/// Refuse to start a second agent on the same crate: every `verify` from a
/// jail syncs that jail's files into the real crate, so two agents would
/// overwrite each other's work (and `-B` would move a running agent's
/// results away).
pub fn ensure_no_running_job(cfg: &Config) -> Result<(), String> {
    for j in status::load_jobs(cfg) {
        if matches!(status::job_state(&j), status::JobState::Running) {
            return Err(format!(
                "job {} ({}) is still running on this crate (pid {}); wait for it, or stop it with `kill -TERM -{}`",
                j.id, j.agent, j.pid, j.pid
            ));
        }
    }
    Ok(())
}

pub fn implement(cfg: &Config, opts: Opts, bin: &Path) -> Result<bool, String> {
    ensure_no_running_job(cfg)?;
    if opts.from_scratch {
        let backup = reset_work(cfg)?;
        eprintln!("-B: previous solution and proofs moved to {}", backup.display());
    }
    // make sure the trusted side is current (merging stubs for new
    // obligations into an existing Proofs.lean), and try to populate Code/
    let mut log = Log::new(true);
    // a solution the translation rejects (Rust Aeneas cannot model, left by an earlier run) is the agent's to fix, not a reason
    // to stop before it starts (2026-11-11: the WebP decoder's run could never resume): say so and hand the failure on
    let translate_failure = match verify::translate(cfg, &mut log) {
        Ok(_) => None,
        Err(e) => {
            eprintln!("== the translation failed; the agent starts from that failure:\n{e}");
            Some(e)
        }
    };
    // existing work: an implemented function, or a proof that is more than the
    // skeleton's `sorry` (the skeleton itself always exists after `translate`)
    let proofs_started = verify::proofs_started(cfg);
    let had_work = !opts.from_scratch && (verify::solution_fns(cfg).len() > 0 || proofs_started);
    let mut existing_status = None;
    if cfg.solution_dir().exists() {
        eprintln!("== initial verify ({})", if cfg.is_verus() { "the stubs of the implemented functions, if the solution builds" } else { "to populate the Aeneas model, if the solution builds" });
        let r = verify::verify(cfg, None, &mut Log::new(true));
        // a PASS of the specification alone is no reason to stop: `fn`s without
        // an implementation have no `impl_correct` obligation yet
        let missing = r.unimplemented();
        eprintln!(
            "initial state: {}",
            match (r.pass, missing.is_empty()) {
                (true, true) => "PASS already".to_string(),
                (true, false) => format!("specification verified; not implemented yet: {}", missing.join(", ")),
                _ => format!("FAIL at {}", r.stage),
            }
        );
        if r.pass && missing.is_empty() {
            eprintln!("nothing to do: every function is implemented and every obligation verified (use -B to reimplement from scratch)");
            return Ok(true);
        }
    }
    if had_work {
        // (the Verus backend is not run here: the initial verify above has just
        // judged the files, and Verus on a large crate takes minutes)
        let local = (cfg.solution_dir(), cfg.proof_root());
        let v = status::views(cfg, verify::Report::load(cfg).as_ref(), if cfg.is_verus() { None } else { Some((&local.0, &local.1)) });
        existing_status = Some(status::render(&v));
        eprintln!("existing work found; the agent is asked to reuse it:\n{}", existing_status.as_ref().unwrap());
    }
    for j in status::load_jobs(cfg) {
        if matches!(status::job_state(&j), status::JobState::Running) {
            eprintln!("warning: job {} ({}) is still running; two agents would race on the solution directory and {}", j.id, j.agent, proof_main_name(cfg));
        }
    }
    let started = now();
    let id = format!("{}-{}", id_time(started), opts.agent.name());
    let jail = crate::jail::create(cfg, &id, bin)?;
    let extra = match (&translate_failure, opts.extra_prompt.as_deref()) {
        (Some(e), x) => Some(format!("{}FIRST: the translation of the current solution fails, so nothing can be verified until it passes. \
Rewrite the offending Rust into what Aeneas models (for example: no `?` operator, no trait-dispatched operators it lacks; plain `match`/`if let` on \
Option instead), then continue. The failure:\n{e}", x.map(|x| format!("{x}\n\n")).unwrap_or_default())),
        (None, x) => x.map(str::to_string),
    };
    let prompt = task_prompt(cfg, extra.as_deref(), existing_status.as_deref());
    fs::write(jail.join("PROMPT.md"), &prompt).map_err(|e| e.to_string())?;
    // a verify killed mid-run (Ctrl-C, the watchdog) leaves its stage behind;
    // the monitor must not report it as still running
    let _ = fs::remove_file(cfg.state_dir().join("verify-stage"));
    let argv = agent_argv(cfg, &opts, &jail, bin, &cfg.crate_dir.join("Cargo.toml"));
    let log_path = jail.join("agent.log");
    let script = run_script(&jail, &argv, &log_path);
    fs::write(jail.join("run.sh"), &script).map_err(|e| e.to_string())?;
    eprintln!("jail: {}", jail.display());
    eprintln!("agent: {}", argv.join(" "));

    let mut cmd = Command::new("bash");
    cmd.arg(jail.join("run.sh")).current_dir(&jail);
    // the agent's own `lake build` / `lake env lean` calls (verify::lean_threads)
    if let Some((n, _)) = crate::verify::lean_threads(true) {
        cmd.env("LEAN_NUM_THREADS", n.to_string());
    }
    cmd.envs(opts.agent_env.iter().map(|(k, v)| (k, v)));
    if opts.background {
        use std::os::unix::process::CommandExt;
        cmd.stdin(Stdio::null()).stdout(Stdio::null()).stderr(Stdio::null());
        cmd.process_group(0);
        let child = cmd.spawn().map_err(|e| format!("cannot start {}: {e}", opts.agent.name()))?;
        let job = Job { id: id.clone(), agent: opts.agent.name().into(), pid: child.id(), started, jail: jail.clone(), log: log_path, background: true, model: opts.model.clone(), limit_usd: opts.limit_usd };
        status::save_job(cfg, &job)?;
        if opts.limit_usd.is_some() {
            // a detached supervisor enforces the limit
            let mut sup = Command::new(bin);
            sup.args(["supervise", "--job", &id, "--manifest-path"]).arg(cfg.crate_dir.join("Cargo.toml")).args(cfg.cargo_feature_args());
            sup.stdin(Stdio::null()).stdout(Stdio::null()).stderr(Stdio::null());
            sup.process_group(0);
            sup.spawn().map_err(|e| format!("cannot start the supervisor: {e}"))?;
        }
        eprintln!("started background job {id} (pid {}). Follow with `cargo djinn status`; log: {}", child.id(), job.log.display());
        Ok(true)
    } else {
        use std::os::unix::process::CommandExt;
        cmd.process_group(0);
        cmd.env("DJINN_DRIVER_PID", std::process::id().to_string());
        // the raw agent stream goes to agent.log only; we print progress reports
        cmd.stdin(Stdio::null()).stdout(Stdio::null()).stderr(Stdio::null());
        let child = cmd.spawn().map_err(|e| format!("cannot start {}: {e}", opts.agent.name()))?;
        let job = Job { id: id.clone(), agent: opts.agent.name().into(), pid: child.id(), started, jail: jail.clone(), log: log_path.clone(), background: false, model: opts.model.clone(), limit_usd: opts.limit_usd };
        status::save_job(cfg, &job)?;
        let done = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
        let sup = {
            let job = job.clone();
            let done = done.clone();
            std::thread::spawn(move || supervise(&job, Some(done)))
        };
        let mon = {
            let cfg = cfg.clone();
            let job = job.clone();
            let done = done.clone();
            std::thread::spawn(move || monitor(&cfg, &job, done))
        };
        eprintln!("agent running; progress reports follow (raw stream in {})", log_path.display());
        // Ctrl-C: the agent is in its own process group (so the terminal's
        // SIGINT does not reach it); stop it ourselves, then leave
        let stop = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
        {
            let stop = stop.clone();
            let _ = ctrlc::set_handler(move || stop.store(true, std::sync::atomic::Ordering::SeqCst));
        }
        let mut child = child;
        let st = loop {
            if stop.load(std::sync::atomic::Ordering::SeqCst) {
                eprintln!("\ninterrupted: stopping the agent (pid {})", child.id());
                kill_run(child.id(), &jail, "interrupted");
                let _ = child.wait();
                done.store(true, std::sync::atomic::Ordering::SeqCst);
                let _ = sup.join();
                let _ = mon.join();
                let u = status::summarize_log(&log_path, job.model.as_deref());
                eprintln!("agent stopped; {}", u.line());
                eprintln!("its last synced work (if any) is in the crate; `cargo djinn status` shows it, `cargo djinn verify` judges it");
                return Err("interrupted".into());
            }
            match child.try_wait() {
                Ok(Some(st)) => break st,
                Ok(None) => std::thread::sleep(std::time::Duration::from_millis(300)),
                Err(e) => return Err(e.to_string()),
            }
        };
        done.store(true, std::sync::atomic::Ordering::SeqCst);
        let _ = sup.join();
        let _ = mon.join();
        // the agent's last verify already synced its files and wrote the report;
        // if that was a PASS after the job started, do not spend another run
        let fresh_pass = verify::Report::load(cfg).map(|r| r.pass && r.unimplemented().is_empty() && r.time >= started).unwrap_or(false);
        let r = if fresh_pass {
            eprintln!("\n== agent exited ({st}); its last verify already PASSED");
            verify::Report::load(cfg).unwrap()
        } else {
            eprintln!("\n== agent exited ({st}); final verify");
            verify::verify(cfg, Some(&jail), &mut Log::new(true))
        };
        let u = status::summarize_log(&log_path, job.model.as_deref());
        let el = status::job_elapsed(&job);
        eprintln!("\n{}", r.summary());
        eprintln!("agent time {}m{:02}s; {}", el / 60, el % 60, u.line());
        if fs::read_to_string(jail.join("exit-code")).map(|t| t.trim() == "limit").unwrap_or(false) {
            eprintln!("the agent was stopped by the spending limit");
        }
        if let Some(e) = &u.api_error {
            eprintln!("the agent stopped on an API error: {e}");
        }
        if !u.last_message.is_empty() {
            eprintln!("agent's last message:\n{}", u.last_message);
        }
        Ok(r.pass && r.unimplemented().is_empty())
    }
}

/// Poll the agent's log and stop its process group when the estimated spend
/// reaches the limit. Returns when the agent has exited.
pub fn supervise(job: &Job, done: Option<std::sync::Arc<std::sync::atomic::AtomicBool>>) {
    let Some(limit) = job.limit_usd else { return };
    loop {
        for _ in 0..5 {
            if done.as_ref().map(|d| d.load(std::sync::atomic::Ordering::SeqCst)).unwrap_or(false) {
                return;
            }
            std::thread::sleep(std::time::Duration::from_secs(1));
        }
        if job.jail.join("exit-code").exists() {
            return;
        }
        let alive = Command::new("kill").args(["-0", &job.pid.to_string()]).output().map(|o| o.status.success()).unwrap_or(false);
        if !alive {
            return;
        }
        let u = status::summarize_log(&job.log, job.model.as_deref());
        let cost = u.cost_usd.or(u.est_cost_usd).unwrap_or(0.0);
        if cost >= limit {
            let _ = Command::new("kill").args(["-TERM", &format!("-{}", job.pid)]).output();
            std::thread::sleep(std::time::Duration::from_secs(3));
            let _ = Command::new("kill").args(["-KILL", &format!("-{}", job.pid)]).output();
            let _ = fs::write(job.jail.join("exit-code"), "limit\n");
            let _ = fs::write(job.jail.join("ended"), format!("{}\n", now()));
            return;
        }
    }
}

/// Foreground progress reports: every `period` seconds, snapshot the jail
/// (solution functions + a type-check of Proofs.lean), diff against the
/// previous snapshot, and print what changed; also report verifier runs and
/// the agent's messages.
fn monitor(cfg: &Config, job: &Job, done: std::sync::Arc<std::sync::atomic::AtomicBool>) {
    use std::io::Write;
    use std::sync::atomic::Ordering;
    let poll_secs = 5u64;
    let t0 = std::time::Instant::now();
    let stamp = || {
        let e = t0.elapsed().as_secs();
        format!("[{:02}:{:02}]", e / 60, e % 60)
    };
    let mut prev: Vec<status::DeclView> = Vec::new();
    let mut last_report_time = verify::Report::load(cfg).map(|r| r.time).unwrap_or(0);
    let mut verifies = 0usize;
    let mut last_msg = String::new();
    let mut last_stage = String::new();
    let mut last_output = std::time::Instant::now();
    let mut ticks = 0u64;
    let mut first = true;
    let stage_file = cfg.state_dir().join("verify-stage");
    loop {
        // sleep in small steps so we notice completion quickly
        for _ in 0..poll_secs {
            if done.load(Ordering::SeqCst) {
                break;
            }
            std::thread::sleep(std::time::Duration::from_secs(1));
        }
        ticks += 1;
        let finished = done.load(Ordering::SeqCst);
        let mut printed = false;
        // active verify stage (written by verify::run, including MCP-triggered verifies)
        if let Ok(sf) = fs::read_to_string(&stage_file) {
            let mut lines = sf.lines();
            let stage = lines.next().unwrap_or("").trim().to_string();
            let started_at: u64 = lines.next().and_then(|s| s.trim().parse().ok()).unwrap_or(0);
            let dur = now().saturating_sub(started_at);
            if !stage.is_empty() && (stage != last_stage || last_output.elapsed().as_secs() >= 15) {
                eprintln!("{} verify running: {stage} ({dur}s)", stamp());
                last_stage = stage;
                printed = true;
            }
        } else {
            last_stage.clear();
        }
        // the agent's messages
        let u = status::summarize_log(&job.log, job.model.as_deref());
        if !u.last_message.is_empty() && u.last_message != last_msg {
            let one: String = u.last_message.lines().collect::<Vec<_>>().join(" ");
            let short: String = one.chars().take(300).collect();
            eprintln!("{} agent: {short}{}", stamp(), if one.chars().count() > 300 { "…" } else { "" });
            last_msg = u.last_message.clone();
            printed = true;
        }
        // verifier runs
        if let Some(r) = verify::Report::load(cfg) {
            if r.time > last_report_time {
                last_report_time = r.time;
                verifies += 1;
                let proved = r.obligations.values().filter(|v| v.as_str() == "proved").count();
                eprintln!(
                    "{} verify #{verifies}: {} ({} s) — {proved}/{} obligations proved",
                    stamp(),
                    if r.pass { "PASS".to_string() } else { format!("FAIL at {}", r.stage) },
                    r.duration_secs,
                    r.obligations.len()
                );
                for e in r.errors.iter().take(3) {
                    eprintln!("{}   {e}", stamp());
                }
                printed = true;
            }
        }
        if finished {
            let _ = std::io::stderr().flush();
            break;
        }
        // heavier jail snapshot every 4 ticks (20s)
        if ticks.is_multiple_of(4) {
            let report = verify::Report::load(cfg);
            let cur = if cfg.is_verus() { status::views(cfg, report.as_ref(), None) } else { status::views(cfg, report.as_ref(), Some((&crate::jail::sol_in(cfg, &job.jail), &crate::jail::proofs_in(cfg, &job.jail)))) };
            if first {
                first = false;
                if cfg.is_verus() {
                    eprintln!("{} (proof states are not assessed between verifies with the Verus backend; each verify is reported)", stamp());
                    printed = true;
                }
            } else {
                for line in status::diff_views(&prev, &cur) {
                    eprintln!("{} {line}", stamp());
                    printed = true;
                }
            }
            prev = cur;
            if !printed && last_output.elapsed().as_secs() >= 15 {
                eprintln!("{} agent working… ({})", stamp(), u.line());
                printed = true;
            }
        }
        if printed {
            last_output = std::time::Instant::now();
            let _ = std::io::stderr().flush();
        }
    }
    let u = status::summarize_log(&job.log, job.model.as_deref());
    // a custom agent's output is not a known event stream: there is no turn to finish
    let unfinished = !u.ended_turn && job.agent != Agent::Custom.name();
    eprintln!("{} agent exited{}; {}", stamp(), if unfinished { " WITHOUT finishing its turn (signal, crash or CLI error)" } else { "" }, u.line());
    let _ = std::io::stderr().flush();
}

/// Outcome of one foreground agent run.
pub struct AgentRun {
    pub job: Job,
    pub exit_ok: bool,
    pub interrupted: bool,
    /// stopped by `Opts::max_minutes` (then `interrupted` too)
    pub timed_out: bool,
    pub usage: status::Usage,
}

/// Continue an agent's work in its jail (`run_foreground_with`): after a usage limit, say.
#[derive(Clone, Debug)]
pub struct ResumeFrom {
    pub jail: std::path::PathBuf,
    /// the agent's session to continue (`Usage::session_id`); `None`: a fresh session on the jail as it is
    pub session: Option<String>,
    /// the how-many-th continuation of this jail (names its prompt, script and log)
    pub n: u32,
}

/// The prompt of a resumed session.
pub const RESUME_PROMPT: &str = "Your session was interrupted (a usage limit of the account, or the harness) and has been resumed, possibly on \
other credentials. Continue the task where you left off; your files in this directory are as you left them.";

/// Agents whose sessions `run_foreground_with` can resume.
pub fn can_resume_session(a: Agent) -> bool {
    matches!(a, Agent::Claude | Agent::Custom)
}

/// Run an agent in a fresh jail with `prompt`, in the foreground, printing
/// progress reports. `stop` is polled; when it is set (Ctrl-C), the agent's
/// process group is killed and `interrupted` is reported. Unlike
/// `implement`, nothing is verified or synced afterwards: the caller decides.
/// `extras`: what an optimize round's jail gets beyond the crate (the toolbox, the previous
/// round's hand-over).
pub fn run_foreground(cfg: &Config, opts: &Opts, prompt: &str, bin: &Path, stop: &std::sync::atomic::AtomicBool, label: &str, extras: &crate::jail::JailExtras) -> Result<AgentRun, String> {
    run_foreground_with(cfg, opts, prompt, bin, stop, label, extras, None)
}

/// `run_foreground`; with `resume`, in that jail (not a new one), continuing its session when there is one
/// (`prompt` is then what the resumed agent is told), its prompt, script and log `PROMPT-resume-N.md`,
/// `run-resume-N.sh`, `agent-resume-N.log`.
#[allow(clippy::too_many_arguments)]
pub fn run_foreground_with(cfg: &Config, opts: &Opts, prompt: &str, bin: &Path, stop: &std::sync::atomic::AtomicBool, label: &str, extras: &crate::jail::JailExtras, resume: Option<&ResumeFrom>) -> Result<AgentRun, String> {
    use std::os::unix::process::CommandExt;
    use std::sync::atomic::Ordering;
    let started = now();
    let id = format!("{}-{}-{}", id_time(started), label, opts.agent.name());
    let (jail, prompt_file, log_name, script_name) = match resume {
        None => (crate::jail::create_with(cfg, &id, bin, extras)?, "PROMPT.md".to_string(), "agent.log".to_string(), "run.sh".to_string()),
        Some(r) => {
            if !r.jail.is_dir() {
                return Err(format!("the jail to resume, {}, is gone", r.jail.display()));
            }
            if r.session.is_some() && !can_resume_session(opts.agent) {
                return Err(format!("resuming a session is supported for claude and custom agents, not {}", opts.agent.name()));
            }
            (r.jail.clone(), format!("PROMPT-resume-{}.md", r.n), format!("agent-resume-{}.log", r.n), format!("run-resume-{}.sh", r.n))
        }
    };
    fs::write(jail.join(&prompt_file), prompt).map_err(|e| e.to_string())?;
    let session = resume.and_then(|r| r.session.clone());
    let argv = agent_argv_resume(cfg, opts, &jail, bin, &cfg.crate_dir.join("Cargo.toml"), session.as_deref());
    let log_path = jail.join(&log_name);
    let script = run_script_with(&jail, &argv, &log_path, &prompt_file);
    fs::write(jail.join(&script_name), &script).map_err(|e| e.to_string())?;
    eprintln!("jail: {}{}", jail.display(), match (resume, &session) {
        (Some(_), Some(s)) => format!(" (resuming session {s})"),
        (Some(_), None) => " (continuing in the same jail, a fresh session)".to_string(),
        _ => String::new(),
    });
    let _ = fs::remove_file(jail.join("exit-code"));
    let mut cmd = Command::new("bash");
    cmd.arg(jail.join(&script_name)).current_dir(&jail);
    if let Some(s) = &session {
        cmd.env("DJINN_RESUME_SESSION", s);
    }
    // the agent's own `lake build` / `lake env lean` calls (verify::lean_threads)
    if let Some((n, _)) = crate::verify::lean_threads(true) {
        cmd.env("LEAN_NUM_THREADS", n.to_string());
    }
    cmd.envs(opts.agent_env.iter().map(|(k, v)| (k, v)));
    cmd.process_group(0);
    cmd.env("DJINN_DRIVER_PID", std::process::id().to_string());
    cmd.stdin(Stdio::null()).stdout(Stdio::null()).stderr(Stdio::null());
    let mut child = cmd.spawn().map_err(|e| format!("cannot start {}: {e}", opts.agent.name()))?;
    let job = Job { id: id.clone(), agent: opts.agent.name().into(), pid: child.id(), started, jail: jail.clone(), log: log_path.clone(), background: false, model: opts.model.clone(), limit_usd: opts.limit_usd };
    status::save_job(cfg, &job)?;
    let done = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
    let sup = {
        let job = job.clone();
        let done = done.clone();
        std::thread::spawn(move || supervise(&job, Some(done)))
    };
    let mon = {
        let cfg = cfg.clone();
        let job = job.clone();
        let done = done.clone();
        std::thread::spawn(move || monitor(&cfg, &job, done))
    };
    let mut interrupted = false;
    let mut timed_out = false;
    let t0 = std::time::Instant::now();
    let exit_ok = loop {
        if stop.load(Ordering::SeqCst) {
            eprintln!("\ninterrupted: stopping the agent (pid {})", child.id());
            kill_run(child.id(), &jail, "interrupted");
            let _ = child.wait();
            interrupted = true;
            break false;
        }
        if opts.max_minutes.is_some_and(|m| t0.elapsed().as_secs_f64() >= m * 60.0) {
            eprintln!("\nthe round's time limit ({} min) is up: stopping the agent (pid {})", opts.max_minutes.unwrap(), child.id());
            kill_run(child.id(), &jail, "timeout");
            let _ = child.wait();
            interrupted = true;
            timed_out = true;
            break false;
        }
        match child.try_wait() {
            // run.sh always exits 0: the agent's own status is in `exit-code`
            Ok(Some(_)) => break fs::read_to_string(jail.join("exit-code")).map(|t| t.trim() == "0").unwrap_or(false),
            Ok(None) => std::thread::sleep(std::time::Duration::from_millis(300)),
            Err(e) => return Err(e.to_string()),
        }
    };
    done.store(true, Ordering::SeqCst);
    let _ = sup.join();
    let _ = mon.join();
    let usage = status::summarize_log(&log_path, job.model.as_deref());
    Ok(AgentRun { job, exit_ok, interrupted, timed_out, usage })
}

/// What one invocation of the agent answered.
struct Answer {
    text: String,
    session_id: Option<String>,
    is_error: bool,
    /// Claude Code's `error_max_turns`
    max_turns_hit: bool,
    cost_usd: f64,
}

/// One question to a model, answered as text, with what it cost: the
/// post-mortem writer and the ideator. Claude Code reads files in `workdir`
/// (Read/Grep/Glob only); Codex runs read-only. `timeout_s` bounds the call.
/// `max_turns` bounds the agent's tool turns; when the turns run out, the
/// answer is an error, or holds no JSON object or array, a Claude session is
/// resumed ONCE with two more turns and told to answer at once.
pub fn one_shot(agent: Agent, model: Option<&str>, effort: Option<&str>, prompt: &str, workdir: &Path, timeout_s: u64, log: Option<&Path>, max_turns: usize) -> Result<(String, f64), String> {
    let first = one_shot_run(agent, model, effort, prompt, workdir, timeout_s, log, max_turns, None)?;
    let has_json = |t: &str| crate::postmortem::extract_json(t).is_some() || crate::postmortem::extract_json_array(t).is_some();
    let unusable = first.max_turns_hit || first.is_error || first.text.trim().is_empty() || !has_json(&first.text);
    if unusable && agent == Agent::Claude {
        if let Some(sid) = first.session_id.clone() {
            let why = if first.max_turns_hit { "ran out of turns" } else if first.is_error { "answered with an error" } else { "gave no usable answer" };
            eprintln!("== one-shot {why}; resuming session {sid} for the answer");
            let log2 = log.map(|l| l.with_extension("resume.log"));
            let again = one_shot_run(agent, model, effort, "Answer now with the JSON requested, nothing else; do not read more files.", workdir, timeout_s, log2.as_deref(), 2, Some(&sid))?;
            if !again.is_error && !again.text.trim().is_empty() && has_json(&again.text) {
                return Ok((again.text, first.cost_usd + again.cost_usd));
            }
            return Err(format!("claude {why} and the resumed answer was unusable: {}", again.text.chars().take(300).collect::<String>()));
        }
    }
    if first.is_error || first.text.trim().is_empty() {
        return Err(format!("{} answered with an error: {}", agent.name(), first.text.chars().take(300).collect::<String>()));
    }
    Ok((first.text, first.cost_usd))
}

fn one_shot_run(agent: Agent, model: Option<&str>, effort: Option<&str>, prompt: &str, workdir: &Path, timeout_s: u64, log: Option<&Path>, max_turns: usize, resume: Option<&str>) -> Result<Answer, String> {
    use std::io::Write;
    let s = |x: &str| x.to_string();
    let out_file = workdir.join(".one-shot-out.txt");
    let _ = fs::remove_file(&out_file);
    let argv: Vec<String> = match agent {
        Agent::Claude => {
            let mut a = vec![s("claude"), s("-p")];
            if let Some(sid) = resume {
                a.extend([s("--resume"), s(sid)]);
            }
            a.extend([s("--output-format"), s("json"), s("--strict-mcp-config"), s("--permission-mode"), s("acceptEdits")]);
            a.extend(claude_permission_prompts_args());
            a.extend([s("--max-turns"), max_turns.max(1).to_string(), s("--allowedTools"), s("Read"), s("Grep"), s("Glob")]);
            if let Some(m) = model {
                a.extend([s("--model"), s(m)]);
            }
            if let Some(e) = effort {
                a.extend([s("--effort"), s(e)]);
            }
            a
        }
        Agent::Codex => {
            let mut a = vec![s("codex"), s("exec"), s("-C"), workdir.to_string_lossy().into_owned(), s("--skip-git-repo-check"), s("--json"), s("-o"), out_file.to_string_lossy().into_owned(), s("--sandbox"), s("read-only"), s("-c"), s("approval_policy=\"never\"")];
            if let Some(m) = model {
                a.extend([s("-m"), s(m)]);
            }
            if let Some(e) = effort {
                a.extend([s("-c"), format!("model_reasoning_effort={}", toml_str(e))]);
            }
            a.push(s("-"));
            a
        }
        Agent::Omp => return Err("one-shot calls are not supported with omp".into()),
        Agent::Custom => return Err("one-shot calls are not supported with a custom agent command".into()),
    };
    let mut cmd = Command::new("timeout");
    cmd.arg(format!("{timeout_s}")).args(&argv).current_dir(workdir);
    cmd.stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped());
    let mut child = cmd.spawn().map_err(|e| format!("cannot start {}: {e}", agent.name()))?;
    // the prompt goes in from its own thread: a child that writes before it has read all of its
    // stdin (a startup line on stderr) would otherwise fill its pipe while this side blocks on
    // the write, and nothing would move until `timeout`; `wait_with_output` drains both pipes
    let mut stdin = child.stdin.take().ok_or("no stdin")?;
    let text = prompt.to_string();
    let writer = std::thread::spawn(move || stdin.write_all(text.as_bytes()));
    let out = child.wait_with_output().map_err(|e| e.to_string())?;
    // a child that exited without reading it all (a broken pipe) says so in its status and output
    let _ = writer.join();
    let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
    let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
    if let Some(l) = log {
        let _ = fs::write(l, format!("{}\n--- stderr ---\n{}", stdout, stderr));
    }
    match agent {
        Agent::Claude => {
            // `--output-format json`: one object with `result`
            let parsed = serde_json::from_str::<serde_json::Value>(stdout.trim()).ok().or_else(|| {
                // or a stream: the last line with a result
                stdout.lines().rev().find_map(|l| serde_json::from_str::<serde_json::Value>(l).ok().filter(|v| v["type"] == "result"))
            });
            let Some(v) = parsed else {
                return Err(format!("claude exited with {}: {}", out.status, stderr.chars().chain(stdout.chars()).take(400).collect::<String>()));
            };
            let text = v["result"].as_str().unwrap_or("").to_string();
            let max_turns_hit = v["subtype"] == "error_max_turns" || v["errors"].as_array().map(|a| a.iter().any(|e| e.as_str().map(|t| t.contains("maximum number of turns")).unwrap_or(false))).unwrap_or(false);
            Ok(Answer { session_id: v["session_id"].as_str().map(|x| x.to_string()), is_error: v["is_error"] == true, max_turns_hit, cost_usd: v["total_cost_usd"].as_f64().unwrap_or(0.0), text: if text.is_empty() && v["is_error"] == true { stdout.chars().take(300).collect() } else { text } })
        }
        _ => {
            if !out.status.success() {
                return Err(format!("{} exited with {}: {}", agent.name(), out.status, stderr.chars().take(400).collect::<String>()));
            }
            let t = fs::read_to_string(&out_file).map_err(|e| format!("codex wrote no answer: {e}"))?;
            Ok(Answer { text: t, session_id: None, is_error: false, max_turns_hit: false, cost_usd: 0.0 })
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn agent_env_files_parse() {
        let kv = parse_env_file("# a comment\n\nexport API_KEY=\"abc def\"\nCONFIG_DIR='/x/y'\nPLAIN=1=2\n").unwrap();
        assert_eq!(kv, vec![("API_KEY".into(), "abc def".into()), ("CONFIG_DIR".into(), "/x/y".into()), ("PLAIN".into(), "1=2".into())]);
        assert!(parse_env_pair("NOEQUALS").is_err());
        assert!(parse_env_pair("1BAD=x").is_err());
        assert!(parse_env_pair("BAD-NAME=x").is_err());
        // the value never appears in the error
        let e = parse_env_file("ok=1\nbad name=secret-value\n").unwrap_err();
        assert!(e.contains("line 2") && !e.contains("secret-value"), "{e}");
    }

    #[test]
    fn a_custom_agent_has_a_name_and_no_one_shot_calls() {
        assert_eq!(Agent::Custom.name(), "custom");
        let d = std::env::temp_dir();
        assert!(one_shot(Agent::Custom, None, None, "x", &d, 5, None, 1).unwrap_err().contains("custom agent"));
    }

    #[test]
    fn no_local_runs_removes_every_way_to_run_code() {
        let (allowed, denied) = allowed_tools_for(true);
        for banned in ["Bash(cargo run*)", "Bash(cargo test*)", "Bash(cargo bench*)", "Bash(python3 *)", "Bash(timeout *)", "Bash(./newtools/*)", "Bash(newtools/*)", "Bash(./tools/*)", "Bash(tools/*)", "Bash(lake *)"] {
            assert!(!allowed.contains(&banned), "{banned} is still allowed");
        }
        for d in ["Bash(cargo run*)", "Bash(cargo test*)", "Bash(cargo bench*)", "Bash(python*)", "Bash(timeout *)", "Bash(perf *)", "Bash(./target/*)", "Bash(./newtools/*)"] {
            assert!(denied.contains(&d), "{d} is not denied");
        }
        for ok in ["Bash(./verify*)", "Bash(./status*)", "Bash(./bench*)", "Bash(./tools/profile*)", "Bash(./tools/request-tool*)", "Bash(cargo build*)", "Bash(cargo check*)", "Bash(lake build*)", "mcp__djinn__verify", "Read", "Edit"] {
            assert!(allowed.contains(&ok), "{ok} is not allowed");
        }
        // nothing is both allowed and denied
        assert!(allowed.iter().all(|a| !denied.contains(a)));
    }

    #[test]
    fn the_waiter_is_allowed_by_exact_name_and_sleeping_is_not() {
        let (allowed, denied) = allowed_tools_for(true);
        for ok in ["Bash(./tools/wait)", "Bash(./tools/wait *)", "Bash(tools/wait)", "Bash(tools/wait *)"] {
            assert!(allowed.contains(&ok), "{ok} is not allowed");
            assert!(!denied.contains(&ok), "{ok} is denied");
        }
        // no prefix that would also run `./tools/wait-something` written by the agent
        assert!(!allowed.iter().any(|t| t.starts_with("Bash(./tools/wait*") || t.starts_with("Bash(tools/wait*")));
        assert!(!allowed.iter().any(|t| t.starts_with("Bash(sleep")));
        assert!(denied.contains(&"Bash(sleep *)") && denied.contains(&"Bash(sleep)"));
        assert!(denied.contains(&"Bash(timeout *)"));
    }

    #[test]
    fn without_the_ban_the_list_is_unchanged() {
        let (allowed, denied) = allowed_tools_for(false);
        assert_eq!(allowed, ALLOWED_TOOLS.to_vec());
        assert!(denied.is_empty());
        let a = claude_permission_args(Path::new("/j"), false, false);
        assert!(!a.contains(&"--disallowedTools".to_string()));
        assert!(a.contains(&"Bash(/j/bench*)".to_string()));
        assert_eq!(claude_permission_args(Path::new("/j"), true, false), vec!["--dangerously-skip-permissions".to_string()]);
    }

    #[test]
    fn the_ban_holds_against_yolo_and_lists_the_fleet_tools() {
        let a = claude_permission_args(Path::new("/j"), true, true);
        assert!(!a.contains(&"--dangerously-skip-permissions".to_string()));
        let i = a.iter().position(|x| x == "--permission-mode").unwrap();
        assert_eq!(a[i + 1], "acceptEdits");
        assert!(a.contains(&"Bash(/j/tools/profile*)".to_string()));
        assert!(a.contains(&"Bash(/j/tools/request-tool*)".to_string()));
        assert!(a.contains(&"Bash(/j/tools/wait *)".to_string()));
        assert!(!a.iter().any(|x| x.starts_with("Bash(/j/tools/wait*")));
        let d = a.iter().position(|x| x == "--disallowedTools").unwrap();
        assert!(a[d + 1..].contains(&"Bash(cargo run*)".to_string()));
        assert!(!a[..d].contains(&"Bash(cargo run*)".to_string()));
    }
}
