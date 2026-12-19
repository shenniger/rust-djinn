//! What the implementer's Lean files may not say (a check before `lake build`), and the shape
//! the proof project's `lakefile.lean` must have.
//!
//! The proofs run code while they elaborate (tactics, elaborators, macros), and that stays allowed:
//! shipped proofs define their own tactics. What is refused is code that reaches past elaboration:
//! the commands that evaluate compiled code or run at import (`#eval`, `run_cmd`, `run_elab`,
//! `run_meta`, `initialize` beyond registering a trace class or making an `IO.Ref`, simprocs,
//! `#exit`), the attributes that bind or replace compiled code or run it at import (`init`,
//! `implemented_by`, `extern`, `export`, `builtin_*`, ...), Lean's own `builtin_*` keywords and
//! attribute names (an identifier that merely starts with `builtin_` is fine), `unsafe` in any form (the option
//! `allowUnsafeReducibility` aside: it runs nothing), evaluating terms or constants
//! (`evalExpr`, `evalConst`, ...), writing modules, and the `IO` library beyond printing, timing and
//! references (`IO.println`, `IO.monoMsNow`, `IO.mkRef`, ...): no file system, no processes, and
//! no `open`, `export` or `namespace` of `IO` or `System` (which would let `FS.writeFile` name it).
//! `native_decide` is left to the axiom audit, which rejects it: what it runs is the proofs' own
//! code, which these rules already confine.
//!
//! This is a defence in depth, not the boundary: Lean can always reach a library function by a
//! name this scan does not foresee. The boundary is the sandbox the build runs in
//! (`crate::sandbox`: writes only to the build output, the generated modules' outputs
//! fingerprinted) and the axiom audit's kernel replay.

use std::path::{Path, PathBuf};

/// Commands (the first word of a command) that evaluate code or end the file early.
const BANNED_COMMANDS: &[&str] = &[
    "#eval", "#eval!", "#exit", "#test", "#sample", "#find", "run_cmd", "run_elab", "run_meta", "simproc", "dsimproc",
    "simproc_decl", "dsimproc_decl", "simproc_pattern%",
];

/// Lean's `builtin_*` keywords (commands, and attributes spelled as keywords): the union of the
/// `"builtin_…"` tokens of Lean v4.31, v4.35 and v4.36 (`src/lean`, Lake included). Refused
/// wherever Lean would lex them as the keyword (`keyword_at`), not where they are only the start
/// of a longer identifier (`builtin_initialize_x`, a specification's `builtin_name_*`).
const BUILTIN_KEYWORDS: &[&str] = &[
    "builtin_initialize", "builtin_simproc", "builtin_simproc_decl", "builtin_simproc_pattern%", "builtin_dsimproc",
    "builtin_dsimproc_decl", "builtin_sevalproc", "builtin_cbv_simproc", "builtin_cbv_simproc_decl",
    "builtin_cbv_simproc_pattern%", "builtin_grind_propagator", "builtin_command_code_action", "builtin_env_linter",
    "builtin_facet", "builtin_nolint", "builtin_bv_normalize_proc",
];

/// The names of Lean's builtin attributes (and kin) besides the keywords: every `` `builtin_… ``
/// name literal of Lean v4.31, v4.35 and v4.36 (`registerBuiltinAttribute`, the builtin parser,
/// elaborator, delaborator and doc attributes). As an attribute any `builtin_*` name is refused; as
/// a word anywhere (a name literal handed to `mkIdent`, a string) these exact names are.
const BUILTIN_NAMES: &[&str] = &[
    "builtin_attr_parser", "builtin_category_parenthesizer", "builtin_code_action_provider", "builtin_command_elab",
    "builtin_command_parser", "builtin_deferred_doc_check", "builtin_delab", "builtin_doElem_control_info",
    "builtin_doElem_elab", "builtin_doElem_parser", "builtin_doc", "builtin_doc_block_md", "builtin_doc_code_block",
    "builtin_doc_code_block_suggestions", "builtin_doc_code_suggestions", "builtin_doc_command", "builtin_doc_directive",
    "builtin_doc_inline_md", "builtin_doc_role", "builtin_formatter", "builtin_grind_tactic", "builtin_incremental",
    "builtin_inductive_elab", "builtin_init", "builtin_level_parser", "builtin_macro", "builtin_missing_docs_handler",
    "builtin_parenthesizer", "builtin_prec_parser", "builtin_prio_parser", "builtin_quot_precheck",
    "builtin_simproc_pattern", "builtin_structInstFieldDecl_parser", "builtin_sym_discharger", "builtin_sym_dsimproc",
    "builtin_sym_simproc", "builtin_syntax_parser", "builtin_tactic", "builtin_tactic_parser", "builtin_term_elab",
    "builtin_term_parser", "builtin_try_tactic", "builtin_unused_variables_ignore_fn", "builtin_widget_module",
];

/// Lean's `isLetterLike`, `isSubScriptAlnum`, `isIdFirst` and `isIdRest` (`Init/Meta/Defs.lean`,
/// the same in v4.31, v4.35 and v4.36).
fn lean_letter_like(c: char) -> bool {
    let v = c as u32;
    (0x3b1..=0x3c9).contains(&v) && v != 0x3bb
        || (0x391..=0x3a9).contains(&v) && v != 0x3a0 && v != 0x3a3
        || (0x3ca..=0x3fb).contains(&v)
        || (0x1f00..=0x1ffe).contains(&v)
        || (0x2100..=0x214f).contains(&v)
        || (0x1d49c..=0x1d59f).contains(&v)
        || (0xc0..=0xff).contains(&v) && v != 0xd7 && v != 0xf7
        || (0x100..=0x17f).contains(&v)
}
fn lean_id_first(c: char) -> bool {
    c.is_ascii_alphabetic() || c == '_' || lean_letter_like(c)
}
fn lean_id_rest(c: char) -> bool {
    let v = c as u32;
    let sub = (0x2080..=0x2089).contains(&v) || (0x2090..=0x209c).contains(&v) || (0x1d62..=0x1d6a).contains(&v) || v == 0x2c7c;
    c.is_ascii_alphanumeric() || matches!(c, '_' | '\'' | '!' | '?') || lean_letter_like(c) || sub
}

/// The keywords of `kws` that the comment-free text holds where Lean could lex them as the
/// keyword, each with its line. Lean's lexer reads the longest identifier and takes the keyword
/// instead when the identifier is no longer (`isToken`): so an occurrence is no keyword only when
/// an identifier character (`isIdRest`), or a `.` with an identifier after it, follows it, or it
/// continues an identifier begun before it. Doubtful places count as keywords (a `.` or a digit
/// before it, a string around it).
fn keyword_at(text: &str, kws: &[&str]) -> Vec<(String, usize)> {
    let b: Vec<char> = text.chars().collect();
    let kws: Vec<(&str, Vec<char>)> = kws.iter().map(|k| (*k, k.chars().collect())).collect();
    let mut out = Vec::new();
    let mut line = 1;
    for i in 0..b.len() {
        if b[i] == '\n' {
            line += 1;
            continue;
        }
        for (k, kc) in &kws {
            if b[i] != kc[0] || b.len() - i < kc.len() || b[i..i + kc.len()] != kc[..] {
                continue;
            }
            // continues an identifier that starts before it (a run of `isIdRest` begun by an `isIdFirst`)
            let mut q = i;
            while q > 0 && lean_id_rest(b[q - 1]) {
                q -= 1;
            }
            if q < i && lean_id_first(b[q]) {
                continue;
            }
            let j = i + kc.len();
            let longer = !k.ends_with('%')
                && b.get(j).is_some_and(|&c| lean_id_rest(c) || (c == '.' && b.get(j + 1).is_some_and(|&d| lean_id_first(d) || d == '«')));
            if !longer {
                out.push((k.to_string(), line));
            }
        }
    }
    out
}

/// Attributes that bind compiled code, replace it, or run it at import or outside elaboration.
const BANNED_ATTRIBUTES: &[&str] = &[
    "init", "implemented_by", "extern", "export", "env_linter", "delab", "code_action_provider", "command_code_action",
    "hole_code_action", "widget_module", "server_rpc_method", "cpass", "simproc", "sevalprocs", "simprocs",
];

/// Names (a whole word, or its last component) that evaluate terms or compiled code, write
/// modules, or switch the kernel off.
const BANNED_NAMES: &[&str] = &[
    "ofReduceBool", "ofReduceNat", "evalExpr", "evalExpr'", "evalConst", "evalConstCheck", "evalTerm",
    "evalDecl", "unsafeEvalTerm", "saveModuleData", "writeModule", "runFrontend", "skipKernelTC", "implemented_by", "extern",
];

/// What the `IO` namespace may be used for: printing, timing, references.
const IO_ALLOWED: &[&str] = &["println", "eprintln", "print", "eprint", "monoMsNow", "monoNanosNow", "mkRef", "Ref", "getNumHeartbeats"];

/// The text without comments, string literals kept (an interpolated string `s!"{…}"` holds code);
/// each kept byte at its place (comments become spaces), so line numbers stay.
fn strip_comments(text: &str) -> String {
    let b: Vec<char> = text.chars().collect();
    let n = b.len();
    let mut out = String::with_capacity(text.len());
    let mut i = 0;
    let ident = |c: char| c.is_alphanumeric() || c == '_' || c == '\'' || c == '!' || c == '?';
    while i < n {
        let c = b[i];
        if c == '-' && b.get(i + 1) == Some(&'-') {
            while i < n && b[i] != '\n' {
                i += 1;
            }
        } else if c == '/' && b.get(i + 1) == Some(&'-') {
            let mut depth = 1;
            i += 2;
            while i < n && depth > 0 {
                if b[i] == '/' && b.get(i + 1) == Some(&'-') {
                    depth += 1;
                    i += 2;
                } else if b[i] == '-' && b.get(i + 1) == Some(&'/') {
                    depth -= 1;
                    i += 2;
                } else {
                    if b[i] == '\n' {
                        out.push('\n');
                    }
                    i += 1;
                }
            }
            out.push(' ');
        } else if c == '"' {
            out.push(c);
            i += 1;
            while i < n && b[i] != '"' {
                if b[i] == '\\' && i + 1 < n {
                    out.push(b[i]);
                    i += 1;
                }
                out.push(b[i]);
                i += 1;
            }
            if i < n {
                out.push('"');
                i += 1;
            }
        } else if c == '\'' && (i == 0 || !ident(b[i - 1])) && (b.get(i + 2) == Some(&'\'') || (b.get(i + 1) == Some(&'\\') && b.get(i + 3) == Some(&'\''))) {
            // a char literal such as '"' or '\'': not the start of a string
            let len = if b.get(i + 1) == Some(&'\\') { 4 } else { 3 };
            out.push_str("' '");
            i += len;
        } else {
            out.push(c);
            i += 1;
        }
    }
    out
}

/// The words of a comment-free text: maximal runs of identifier characters, dots, `«…»`, a
/// leading `#` (commands) and a trailing `%`; each with its line.
fn words(text: &str) -> Vec<(String, usize)> {
    let mut out = Vec::new();
    let mut cur = String::new();
    let mut line = 1;
    let mut in_guillemets = false;
    let flush = |cur: &mut String, out: &mut Vec<(String, usize)>, line: usize| {
        if !cur.is_empty() {
            out.push((std::mem::take(cur), line));
        }
    };
    for c in text.chars() {
        if in_guillemets {
            if c == '»' {
                in_guillemets = false;
            } else {
                cur.push(c);
            }
            continue;
        }
        let part = c.is_alphanumeric() || matches!(c, '_' | '\'' | '!' | '?' | '.') || ('\u{2080}'..='\u{209C}').contains(&c);
        if c == '«' {
            in_guillemets = true;
        } else if part || (c == '#' && cur.is_empty()) || (c == '%' && !cur.is_empty()) {
            cur.push(c);
        } else {
            flush(&mut cur, &mut out, line);
            if c == '#' {
                cur.push(c);
            }
        }
        if c == '\n' {
            line += 1;
        }
    }
    flush(&mut cur, &mut out, line);
    out
}

/// The problems of one implementer Lean file (empty: none).
pub fn problems(text: &str) -> Vec<String> {
    let clean = strip_comments(text);
    let ws = words(&clean);
    let mut bad = Vec::new();
    let mut say = |line: usize, what: String| {
        if bad.len() < 20 {
            bad.push(format!("line {line}: {what}"));
        }
    };
    for (k, (w, line)) in ws.iter().enumerate() {
        let w = w.trim_end_matches('.');
        let comps: Vec<&str> = w.split('.').filter(|c| !c.is_empty()).collect();
        let last = comps.last().copied().unwrap_or("");
        if BANNED_COMMANDS.contains(&w) {
            say(*line, format!("`{w}` runs code outside elaboration (or ends the file early)"));
        } else if w == "initialize" {
            // `initialize registerTraceClass `x` and `initialize r : IO.Ref T ← IO.mkRef v` only
            let rest: Vec<&str> = ws[k + 1..].iter().take_while(|(_, l)| *l <= line + 1).map(|(x, _)| x.as_str()).collect();
            let cmd = clean.lines().skip(line - 1).take(2).collect::<Vec<_>>().join(" ");
            let trace = matches!(rest.first(), Some(&"Lean.registerTraceClass" | &"registerTraceClass"));
            let ref_ = rest.get(1) == Some(&"IO.Ref") && cmd.matches('←').count() == 1 && cmd.contains("← IO.mkRef") && !cmd.contains(" do");
            if !(trace || ref_) {
                say(*line, "`initialize` runs code when the module is imported (only `initialize registerTraceClass …` and `initialize r : IO.Ref … ← IO.mkRef …` are allowed)".into());
            }
        } else if BUILTIN_NAMES.contains(&w) || BUILTIN_NAMES.contains(&last) {
            say(*line, format!("`{w}` names a builtin attribute (which binds or runs compiled code)"));
        } else if w.to_ascii_lowercase().contains("unsafe") && w != "allowUnsafeReducibility" {
            say(*line, format!("`{w}`: nothing unsafe"));
        } else if BANNED_NAMES.contains(&w) || BANNED_NAMES.contains(&last) {
            say(*line, format!("`{w}` evaluates compiled code, writes modules or skips the kernel"));
        } else if let Some(i) = comps.iter().position(|c| *c == "IO") {
            if let Some(next) = comps.get(i + 1) {
                if !IO_ALLOWED.contains(next) {
                    say(*line, format!("`{w}`: of `IO`, only {} may be used", IO_ALLOWED.iter().map(|x| format!("`IO.{x}`")).collect::<Vec<_>>().join(", ")));
                }
            }
        } else if comps.contains(&"Command") && last == "eval" {
            say(*line, format!("`{w}`: no evaluation"));
        }
        if w == "open" || w == "export" || w == "namespace" {
            // the names opened on the same line, up to `in`
            for (o, l) in ws[k + 1..].iter().take_while(|(_, l)| l == line) {
                if o == "in" {
                    break;
                }
                let first = o.split('.').next().unwrap_or("");
                if matches!(first, "IO" | "System") {
                    say(*l, format!("`{w} {o}`: opening `IO` or `System` (or entering their namespace) is not allowed (name `IO.println` and kin in full)"));
                }
            }
        }
    }
    for (k, line) in keyword_at(&clean, BUILTIN_KEYWORDS) {
        say(line, format!("`{k}` runs code outside elaboration"));
    }
    // attributes: `@[a, b c, local d]` and `attribute [a] x`
    let chars: Vec<char> = clean.chars().collect();
    let mut line = 1;
    let mut i = 0;
    // the last word before each position (for `attribute [`)
    let mut last_word = String::new();
    let mut word = String::new();
    while i < chars.len() {
        if chars[i] == '\n' {
            line += 1;
        }
        let at_attr = chars[i] == '@' && chars.get(i + 1) == Some(&'[');
        let kw_attr = chars[i] == '[' && ((last_word == "attribute" && word.is_empty()) || word == "attribute");
        if chars[i].is_alphanumeric() || chars[i] == '_' {
            word.push(chars[i]);
        } else if !word.is_empty() {
            last_word = std::mem::take(&mut word);
        } else if !chars[i].is_whitespace() {
            last_word.clear();
        }
        if at_attr || kw_attr {
            let start = if at_attr { i + 2 } else { i + 1 };
            let mut depth = 1;
            let mut j = start;
            while j < chars.len() && depth > 0 {
                match chars[j] {
                    '[' => depth += 1,
                    ']' => depth -= 1,
                    _ => {}
                }
                j += 1;
            }
            let body: String = chars[start..j.saturating_sub(1)].iter().collect();
            for entry in body.split(',') {
                let names: Vec<String> = entry.split_whitespace().map(|x| x.trim_start_matches('-').replace(['«', '»'], "")).filter(|x| !matches!(x.as_str(), "local" | "scoped" | "")).collect();
                if let Some(a) = names.first() {
                    let last = a.rsplit('.').next().unwrap_or("");
                    if BANNED_ATTRIBUTES.contains(&a.as_str()) || BANNED_ATTRIBUTES.contains(&last) || a.starts_with("builtin_") || last.starts_with("builtin_") {
                        say(line, format!("attribute `{a}` binds, replaces or runs compiled code"));
                    }
                }
            }
            for c in &chars[i..j] {
                if *c == '\n' {
                    line += 1;
                }
            }
            i = j;
            word.clear();
            last_word.clear();
            continue;
        }
        i += 1;
    }
    bad
}

/// Every implementer Lean file of the proof project (the fingerprinted `.lean` files except the
/// lakefile): what `problems` finds in them, as one failure.
pub fn check_files(files: &[PathBuf], shown: &dyn Fn(&Path) -> String) -> Result<(), String> {
    let mut out = Vec::new();
    for f in files.iter().filter(|f| f.extension().is_some_and(|x| x == "lean") && f.file_name().is_some_and(|n| n != "lakefile.lean")) {
        let text = std::fs::read_to_string(f).map_err(|e| format!("{}: {e}", f.display()))?;
        for p in problems(&text) {
            out.push(format!("{}:{p}", shown(f)));
        }
    }
    if out.is_empty() {
        return Ok(());
    }
    Err(format!(
        "FAIL: the proofs use Lean that runs code beyond elaboration (or that this check cannot see through); tactics and elaborators of your own are fine, but not these:\n  {}",
        out.into_iter().take(40).collect::<Vec<_>>().join("\n  ")
    ))
}

/// The lakefile `cargo djinn translate` writes, and nothing else: `require aeneas from "<path>"`
/// (the path must resolve to `aeneas` when one is configured), `package «<name>» {}` and
/// `@[default_target] lean_lib «<ns>» {}`. A lakefile is a Lean program Lake runs, so a
/// different one is refused rather than run.
pub fn check_lakefile(proofs: &Path, ns: &str, aeneas: Option<&Path>) -> Result<(), String> {
    let path = proofs.join("lakefile.lean");
    let text = std::fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
    let lines: Vec<&str> = text.lines().map(|l| l.trim_end()).filter(|l| !l.is_empty()).collect();
    let bad = |why: &str| Err(format!("FAIL: lakefile.lean: {why}; it must be exactly what `cargo djinn translate` writes (import Lake / open Lake DSL / require aeneas from \"…\" / package «…» {{}} / @[default_target] lean_lib «{ns}» {{}})"));
    if lines.len() != 5 || lines[0] != "import Lake" || lines[1] != "open Lake DSL" {
        return bad("unexpected content");
    }
    let Some(req) = lines[2].strip_prefix("require aeneas from \"").and_then(|r| r.strip_suffix('"')) else { return bad("no `require aeneas from \"…\"` line") };
    if req.contains('"') || req.contains('\\') {
        return bad("the Aeneas path holds a quote or backslash");
    }
    let name_ok = |s: &str| s.chars().all(|c| c.is_alphanumeric() || matches!(c, '_' | '-' | '.'));
    let pkg = lines[3].strip_prefix("package «").and_then(|r| r.strip_suffix("» {}"));
    if !pkg.is_some_and(|p| !p.is_empty() && name_ok(p)) {
        return bad("unexpected `package` line");
    }
    let lib = lines[4].strip_prefix("@[default_target] lean_lib «").and_then(|r| r.strip_suffix("» {}"));
    if lib != Some(ns) {
        return bad("unexpected `lean_lib` line");
    }
    if let Some(want) = aeneas {
        let got = proofs.join(req).canonicalize().map_err(|e| format!("FAIL: lakefile.lean: the Aeneas backend \"{req}\": {e}"))?;
        let want = proofs.join(want).canonicalize().map_err(|e| format!("FAIL: the configured Aeneas backend {}: {e}", want.display()))?;
        if got != want {
            return Err(format!("FAIL: lakefile.lean requires the Aeneas backend at {}, not the configured one ({})", got.display(), want.display()));
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn refused() {
        for src in [
            "#eval IO.println \"x\"",
            "run_cmd do pure ()",
            "#exit",
            "builtin_initialize foo",
            "initialize do IO.FS.writeFile \"a\" \"b\"",
            "initialize foo : IO.Ref Nat ← do pure (← IO.mkRef 0)",
            "namespace IO\ndef x := FS.writeFile",
            "unsafe def f : Nat := 0",
            "def g := unsafeBaseIO (pure 0)",
            "@[implemented_by f] def h : Nat := 0",
            "@[extern \"system\"] opaque sys : Nat",
            "@[init foo] def x : IO Unit := pure ()",
            "attribute [init foo] bar",
            "elab \"t\" : tactic => do IO.FS.writeFile \"/x\" \"y\"",
            "elab \"t\" : tactic => do let _ ← IO.Process.output {cmd := \"sh\"}",
            "open IO.FS in\nelab \"t\" : tactic => writeFile \"a\" \"b\"",
            "open IO in elab \"t\" : tactic => FS.writeFile \"a\" \"b\"",
            "elab \"t\" : tactic => do let _ ← Lean.Meta.evalExpr Nat (mkConst ``Nat) e",
            "elab \"t\" : tactic => do let s := s!\"{IO.FS.readFile \"/etc/passwd\"}\"",
            "set_option debug.skipKernelTC true",
            "simproc foo (x) := fun _ => pure .continue",
        ] {
            assert!(!problems(src).is_empty(), "not refused: {src}");
        }
    }

    #[test]
    fn builtin_refused() {
        // Lean's builtin keywords wherever Lean lexes them as such, builtin attributes in every
        // attribute position, builtin attribute names as words
        for src in [
            "builtin_initialize foo : IO.Ref Nat ← IO.mkRef 0",
            "theorem t : True := trivial builtin_initialize do pure ()",
            "theorem t : True := trivial\nbuiltin_initialize«x» : Nat ← pure 0",
            "builtin_initialize\u{208a} do pure ()",
            "builtin_initialize\u{434} do pure ()",
            "example : Nat := 0builtin_initialize do pure ()",
            "def s := \"builtin_initialize\"",
            "builtin_initialize.(x)",
            "builtin_simproc [simp] foo (x) := fun _ => pure .continue",
            "builtin_dsimproc_decl foo (x) := fun _ => pure .continue",
            "builtin_simproc_pattern% f _ => foo",
            "builtin_cbv_simproc_pattern%f _ => foo",
            "builtin_grind_propagator foo ↓ Bar := fun _ => pure ()",
            "@[builtin_init foo] def x : IO Unit := pure ()",
            "@[simp, builtin_command_elab foo] def x : Nat := 0",
            "@[«builtin_init» foo] def x : IO Unit := pure ()",
            "@[local builtin_tactic foo] def x : Nat := 0",
            "@[Lean.builtin_init foo] def x : IO Unit := pure ()",
            "attribute [builtin_command_parser] bar",
            "attribute[builtin_init foo] bar",
            "attribute[init foo] bar",
            "@[builtin_name_foo] def x := 0",
            "@[builtin_sevalproc] def x := 0",
            "def a := Lean.mkIdent `builtin_init",
            "def a := Lean.Name.mkSimple \"builtin_term_elab\"",
        ] {
            let p = problems(src);
            assert!(p.iter().any(|x| x.contains("builtin_") || x.contains("`init`")), "not refused as builtin: {src}: {p:?}");
        }
    }

    #[test]
    fn allowed() {
        for src in [
            "-- #eval in a comment\n/- run_cmd /- nested -/ initialize -/\ntheorem t : True := trivial",
            "theorem native_decide.wf : True := trivial\ntheorem native.wf : True := trivial",
            "initialize Lean.registerTraceClass `uniq_auto\ninitialize ensRef : IO.Ref (Std.HashMap Name (Array Name)) ← IO.mkRef {}",
            "set_option allowUnsafeReducibility true in\nattribute [reducible] foo\ntheorem x : True := by run_tac pure ()\nstructure FS where\ntheorem y : Webp.FS.cf_step = 1 := rfl",
            "elab \"sweep\" : tactic => do\n  let t ← IO.monoMsNow\n  if dbg then IO.println s!\"x {t}\"\n  let r ← IO.mkRef 0\n  pure ()",
            "@[simp, step, local irreducible] theorem a : True := trivial\nattribute [-simp] foo\n@[tactic foo] def evalFoo : Lean.Elab.Tactic.Tactic := fun _ => pure ()",
            "register_option sweep.debug : Bool := { defValue := false }",
            "def s := \"-- not a comment\" ++ \"plain\".length.repr\ntheorem fs_ok : st.fs.val = 1 := rfl",
            "open Lean Elab Tactic Meta in\nmacro \"go\" : tactic => `(tactic| simp)",
            "example : 'a' = 'a' := rfl\nexample : '\"' = '\"' := rfl\ndef q := \"x\"",
            "theorem builtin_name_sel.wf : True := trivial\ntheorem builtin_s (h : P) : Q := builtin_ok h",
            "def builtin_initialize_x := 1\ndef builtin_initialize' := 2\ndef builtin_initialize! := 3\ndef builtin_initialize\u{2081} := 4",
            "def builtin_initialize\u{e9} := 1\ndef xbuiltin_initialize := 2\ndef builtin_initialize.foo := 3\ndef builtin_initialize.«x» := 4",
            "def builtin_simproc_patterns := 1\ndef builtin_init_ok := 2\ndef builtin_arg := builtin_args\ndef builtin_tactics := 3",
            "@[simp] theorem builtin_name_sel.wf' : builtin_name_sel 0 = 0 := rfl\nattribute [simp] builtin_name_sel",
        ] {
            assert_eq!(problems(src), Vec::<String>::new(), "refused: {src}");
        }
    }

    #[test]
    fn lakefile_shape() {
        let d = std::env::temp_dir().join(format!("djinn-lakefile-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(d.join("a")).unwrap();
        let w = |t: &str| std::fs::write(d.join("lakefile.lean"), t).unwrap();
        w("import Lake\nopen Lake DSL\n\nrequire aeneas from \"a\"\n\npackage «x-y» {}\n\n@[default_target] lean_lib «NS» {}\n");
        assert!(check_lakefile(&d, "NS", Some(Path::new("a"))).is_ok());
        assert!(check_lakefile(&d, "Other", None).is_err());
        assert!(check_lakefile(&d, "NS", Some(Path::new("."))).is_err());
        w("import Lake\nopen Lake DSL\n\nrequire aeneas from \"a\"\n\npackage «x» {}\n\n@[default_target] lean_lib «NS» {}\n#eval 1\n");
        assert!(check_lakefile(&d, "NS", None).is_err());
        w("import Lake\nopen Lake DSL\nrequire aeneas from \"a\"\npackage «x» { moreLeanArgs := #[\"-Dx\"] }\n@[default_target] lean_lib «NS» {}\n");
        assert!(check_lakefile(&d, "NS", None).is_err());
        let _ = std::fs::remove_dir_all(&d);
    }
}
