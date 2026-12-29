//! What the implementer's Lean files may not say (a check before `lake build`), and the shape
//! the proof project's `lakefile.lean` must have.
//!
//! The proofs run code while they elaborate (tactics, elaborators, macros), and that stays allowed:
//! shipped proofs define their own tactics. What is refused is code that reaches past elaboration:
//! the commands that evaluate compiled code or run at import (`#eval`, `#guard`, `#widget`,
//! `#postprocess_traces`, `register_error_explanation`, `idbg`, `run_cmd`, `run_elab`,
//! `run_meta`, `initialize` beyond registering a trace class or making an `IO.Ref`, the commands
//! of Lean, Aesop and Aeneas known to expand to `initialize` except `register_simp_attr`,
//! `register_label_attr` and `register_option`, simprocs, `#exit`), the attributes that bind or
//! replace compiled code or run it at import (`init`, `implemented_by`, `extern`, `export`,
//! `builtin_*`, ...), Lean's own `builtin_*` keywords and attribute names (an identifier that
//! merely starts with `builtin_` is fine), `unsafe` in any form (the option
//! `allowUnsafeReducibility` aside: it runs nothing), evaluating terms or constants
//! (`evalExpr`, `evalConst`, ...), writing modules, and the `IO` library beyond printing, timing and
//! references (`IO.println`, `IO.monoMsNow`, `IO.mkRef`, ...): no file system, no processes, and
//! no `open`, `export` or `namespace` of `IO` or `System` (which would let `FS.writeFile` name it).
//! `native_decide` is left to the axiom audit, which rejects it: what it runs is the proofs' own
//! code, which these rules already confine.
//!
//! The check reads the text as Lean's lexer does: comments and strings end where Lean ends them
//! (raw strings, `«…»` identifiers, nested comments; a file whose strings end differently when read
//! as interpolated strings is refused), a keyword counts wherever Lean would read it as one (glued
//! to a number or a symbol before it, `«x»` or a non-identifier character after it, in a string or
//! a name literal), attributes are read in every place one can be given (`@[…]`, `attribute […]`
//! with or without a space, `` `(attr| …) `` quotations; `local`, `scoped`, `«…»`, qualified
//! names), and the refused commands, kinds and attributes are refused as name literals
//! (`` mkIdent `init ``) and as whole strings (`Name.mkSimple "init"`).
//!
//! This is a defence in depth, not the boundary: Lean can always reach a library function by a
//! name this scan does not foresee, and a text scan cannot see what a macro expands to (a command
//! of a library, or one the proofs define, may expand to `initialize`; a name or keyword can be
//! assembled from pieces). The boundary is the sandbox the build runs in (`crate::sandbox`:
//! Landlock on Linux, writes only to the build output, the generated modules' outputs
//! fingerprinted) and the axiom audit's kernel replay.

use std::path::{Path, PathBuf};

/// Commands that evaluate code or end the file early: refused wherever Lean would lex them as the
/// keyword (`keyword_at`). Besides the evaluation commands: `#widget` (evaluates its widget
/// instance), `#postprocess_traces` and `postprocess_traces` (evaluate their trace
/// postprocessor), `register_error_explanation` (evaluates its metadata) and the term and `do`
/// element `idbg` (Lean v4.36: evaluates and connects to a debug server).
const BANNED_COMMANDS: &[&str] = &[
    "#eval", "#eval!", "#guard", "#widget", "#postprocess_traces", "postprocess_traces", "register_error_explanation", "idbg", "#exit", "#test", "#sample", "#find", "run_cmd", "run_elab", "run_meta", "simproc", "dsimproc",
    "simproc_decl", "dsimproc_decl", "simproc_pattern%",
];

/// Commands known to expand to `initialize` (code run when the module is imported): of Lean
/// v4.31, v4.35 and v4.36 (`register_builtin_option`, `register_grind_attr`,
/// `register_sym_simp_attr`, `register_linter_set`), Aeneas (`register_simp_attr'`,
/// `register_grind_attr'`, `declare_option_config_elab`) and Aesop. Refused like
/// `BANNED_COMMANDS`; `INIT_MACROS_ALLOWED` are not.
const INIT_MACROS: &[&str] = &[
    "register_builtin_option", "register_grind_attr", "register_sym_simp_attr", "register_linter_set",
    "register_simp_attr'", "register_grind_attr'", "declare_option_config_elab", "declare_aesop_rule_sets",
    "declare_aesop_exception", "register_aesop_check_option",
];

/// The commands that expand to `initialize` and are allowed: Lean's `register_simp_attr` and
/// `register_label_attr` (each takes one identifier and registers a simp set or a label
/// attribute of that name, running nothing of the proofs' own), and `register_option` (an option
/// for the proofs' tactics). Any other command that expands to `initialize` is refused when it is
/// in `INIT_MACROS`, and cannot be seen by this scan when it is not (the sandbox is the boundary).
pub const INIT_MACROS_ALLOWED: &[&str] = &["register_simp_attr", "register_label_attr", "register_option"];

/// The kinds of the refused commands' syntax (`Lean.Parser.Command.eval`, `Lean.runCmd`, ...):
/// refused as the last component of a name literal (a `Syntax.node` built by hand) and as strings.
const COMMAND_KINDS: &[&str] = &[
    "runCmd", "runElab", "runMeta", "eval", "evalBang", "guardCmd", "widgetCmd", "postprocessStoredTracesCmd", "postprocessTracesCmd",
    "registerErrorExplanationStx", "idbg", "doIdbg", "exit", "initialize", "initializeKeyword",
];

/// Lean's tokens that begin with a refused symbol-led command and are other commands: Lean's
/// lexer takes the longest token, so there the refused one is not read. `#guard_expr` compares
/// terms by unification, `#guard_msgs` and `#guard_panic` run the command they wrap (which this
/// check reads like any other) and compare its messages: none evaluates compiled code, unlike
/// `#guard`, which evaluates its `Bool` with `evalExpr`.
const LONGER_TOKENS: &[&str] = &["#guard_expr", "#guard_msgs", "#guard_panic"];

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

/// Where the `«` at `i` is closed (the index of its `»`), if it is.
fn guillemet_end(b: &[char], i: usize) -> Option<usize> {
    b[i + 1..].iter().position(|&c| c == '»').map(|p| i + 1 + p)
}

/// The end (exclusive) of the identifier part starting at `i` (Lean's `identFn`: a run of
/// `isIdRest` begun by an `isIdFirst`, or a closed `«…»`), if one starts there.
fn id_part_end(b: &[char], i: usize) -> Option<usize> {
    match b.get(i) {
        Some('«') => guillemet_end(b, i).map(|e| e + 1),
        Some(&c) if lean_id_first(c) => Some(i + 1 + b[i + 1..].iter().take_while(|&&c| lean_id_rest(c)).count()),
        _ => None,
    }
}

/// The identifier starting at `i` (parts joined by `.`, as `identFn` reads it): its end and
/// its components (`«»` removed), if one starts there.
fn ident_at(b: &[char], i: usize) -> Option<(usize, Vec<String>)> {
    let mut comps = Vec::new();
    let mut j = i;
    loop {
        let e = id_part_end(b, j)?;
        let part: String = if b[j] == '«' { b[j + 1..e - 1].iter().collect() } else { b[j..e].iter().collect() };
        comps.push(part);
        j = e;
        if b.get(j) == Some(&'.') && id_part_end(b, j + 1).is_some() {
            j += 1;
        } else {
            return Some((j, comps));
        }
    }
}

/// Whether the identifier text that ends just before `i` is part of an identifier (so that what
/// starts at `i` continues it, as `identFn` reads it): a run of `isIdRest` begun by an
/// `isIdFirst` right before `i`, or a `.` after such a run.
fn continues_ident(b: &[char], i: usize) -> bool {
    let ends_ident = |e: usize| {
        let mut q = e;
        while q > 0 && lean_id_rest(b[q - 1]) {
            q -= 1;
        }
        q < e && lean_id_first(b[q])
    };
    ends_ident(i) || (i > 0 && b[i - 1] == '.' && ends_ident(i - 1))
}

/// The keywords of `kws` that the comment-free text holds where Lean could lex them as the
/// keyword: each with its line, start and end. Lean's lexer reads the longest identifier and
/// takes the keyword instead when the identifier is no longer (`isToken`): so an occurrence of a
/// keyword that starts like an identifier is no keyword only when an identifier character
/// (`isIdRest`), or a `.` with an identifier after it, follows it, or it continues an identifier
/// begun before it (directly, or after a `.`). A keyword that starts with a symbol (`#eval`) is
/// one wherever it occurs, except as the start of a longer Lean token (`LONGER_TOKENS`). Doubtful places count as keywords (a digit before it, a string or a
/// name literal around it). At each place the longest keyword counts.
fn keyword_at(b: &[char], kws: &[&str]) -> Vec<(String, usize, usize, usize)> {
    let mut kws: Vec<(&str, Vec<char>)> = kws.iter().map(|k| (*k, k.chars().collect())).collect();
    kws.sort_by_key(|(_, kc)| std::cmp::Reverse(kc.len()));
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
            let j = i + kc.len();
            if !lean_id_first(kc[0]) && LONGER_TOKENS.iter().any(|t| t.len() > k.len() && b[i..].iter().take(t.chars().count()).copied().eq(t.chars())) {
                continue;
            }
            if lean_id_first(kc[0]) {
                if continues_ident(b, i) {
                    continue;
                }
                let longer = !k.ends_with('%') && b.get(j).is_some_and(|&c| lean_id_rest(c) || (c == '.' && id_part_end(b, j + 1).is_some()));
                if longer {
                    continue;
                }
            }
            out.push((k.to_string(), line, i, j));
            break;
        }
    }
    out
}

/// The text without comments, string literals kept (an interpolated string `s!"{…}"` holds code);
/// each kept character at its place (comments become spaces), so line numbers stay. Read as
/// Lean's lexer reads it: nested block comments, `«…»` identifiers (which may hold `--`, `/-` or
/// `"`), raw strings `r"…"`, `r#"…"#`, character literals. With `interp`, every string is read as
/// an interpolated string (`{…}` holds code, which may hold strings and comments), as `s!`,
/// `m!`, `throwError` and any syntax using `interpolatedStr` read it; without, as a plain string.
fn strip_comments_as(text: &str, interp: bool) -> String {
    let b: Vec<char> = text.chars().collect();
    let n = b.len();
    let mut out = String::with_capacity(text.len());
    let mut i = 0;
    // in a string (else in code); the brace depth of each interpolation `{…}` we are in
    let mut in_str = false;
    let mut interps: Vec<usize> = Vec::new();
    while i < n {
        let c = b[i];
        if in_str {
            if c == '\\' && i + 1 < n {
                out.push(c);
                out.push(b[i + 1]);
                i += 2;
                continue;
            }
            out.push(c);
            i += 1;
            if c == '"' {
                in_str = false;
            } else if c == '{' && interp {
                in_str = false;
                interps.push(0);
            }
            continue;
        }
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
        } else if let Some(e) = (c == '«').then(|| guillemet_end(&b, i)).flatten() {
            out.extend(&b[i..=e]);
            i = e + 1;
        } else if c == 'r' && !continues_ident(&b, i) && {
            let h = b[i + 1..].iter().take_while(|&&c| c == '#').count();
            b.get(i + 1 + h) == Some(&'"')
        } {
            // a raw string: no escapes, it ends at `"` and as many `#` as it began with
            let h = b[i + 1..].iter().take_while(|&&c| c == '#').count();
            let body = i + 2 + h;
            let mut j = body;
            while j < n && !(b[j] == '"' && b.len() - (j + 1) >= h && b[j + 1..j + 1 + h].iter().all(|&c| c == '#')) {
                j += 1;
            }
            let end = (j + 1 + h).min(n);
            out.extend(&b[i..end]);
            i = end;
        } else if c == '"' {
            out.push(c);
            in_str = true;
            i += 1;
        } else if c == '\'' && !continues_ident(&b, i) && (b.get(i + 2) == Some(&'\'') || (b.get(i + 1) == Some(&'\\') && b.get(i + 3) == Some(&'\''))) {
            // a char literal such as '"' or '\'': not the start of a string
            let len = if b.get(i + 1) == Some(&'\\') { 4 } else { 3 };
            out.push_str("' '");
            i += len;
        } else {
            if let Some(d) = interps.last_mut() {
                if c == '{' {
                    *d += 1;
                } else if c == '}' && *d == 0 {
                    interps.pop();
                    in_str = true;
                } else if c == '}' {
                    *d -= 1;
                }
            }
            out.push(c);
            i += 1;
        }
    }
    out
}

/// The comment-free text (`strip_comments_as`, plain strings), or the line from which it would
/// differ if the strings were read as interpolated strings: there the check could not tell
/// where a string ends, and so what is a comment.
fn strip_comments(text: &str) -> Result<String, usize> {
    let plain = strip_comments_as(text, false);
    let interp = strip_comments_as(text, true);
    if plain == interp {
        return Ok(plain);
    }
    let line = plain.lines().zip(interp.lines()).take_while(|(a, b)| a == b).count() + 1;
    Err(line)
}

/// The string literals of a comment-free text (plain and raw; char literals are blanked by
/// `strip_comments_as`): each content with its line.
fn strings(b: &[char]) -> Vec<(String, usize)> {
    let mut out = Vec::new();
    let mut line = 1;
    let mut i = 0;
    while i < b.len() {
        let c = b[i];
        if let Some(e) = (c == '«').then(|| guillemet_end(b, i)).flatten() {
            line += b[i..e].iter().filter(|&&c| c == '\n').count();
            i = e + 1;
        } else if c == 'r' && !continues_ident(b, i) && b.get(i + 1 + b[i + 1..].iter().take_while(|&&c| c == '#').count()) == Some(&'"') {
            let h = b[i + 1..].iter().take_while(|&&c| c == '#').count();
            let mut j = i + 2 + h;
            while j < b.len() && !(b[j] == '"' && b.len() - (j + 1) >= h && b[j + 1..j + 1 + h].iter().all(|&c| c == '#')) {
                j += 1;
            }
            out.push((b[i + 2 + h..j.min(b.len())].iter().collect(), line));
            line += b[i..j.min(b.len())].iter().filter(|&&c| c == '\n').count();
            i = j + 1 + h;
        } else if c == '"' {
            let mut s = String::new();
            let start = line;
            let mut j = i + 1;
            while j < b.len() && b[j] != '"' {
                if b[j] == '\\' && j + 1 < b.len() {
                    s.push(b[j]);
                    j += 1;
                }
                if b[j] == '\n' {
                    line += 1;
                }
                s.push(b[j]);
                j += 1;
            }
            out.push((s, start));
            i = j + 1;
        } else {
            if c == '\n' {
                line += 1;
            }
            i += 1;
        }
    }
    out
}

/// One identifier of a comment-free text, as Lean's lexer reads it.
struct Ident {
    /// its components, `«»` removed
    comps: Vec<String>,
    line: usize,
    /// a name literal: `` `x `` or ``` ``x ```
    name_lit: bool,
}

/// The identifiers of a comment-free text (strings included: an interpolated string holds code,
/// and a string can be parsed as Lean): Lean's `identFn` from each place where one
/// starts (an identifier after digits, `0IO.FS`, counts: doubtful places count).
fn idents(b: &[char]) -> Vec<Ident> {
    let mut out = Vec::new();
    let mut line = 1;
    let mut i = 0;
    while i < b.len() {
        if let Some((e, comps)) = ident_at(b, i) {
            let name_lit = i > 0 && b[i - 1] == '`';
            line += b[i..e].iter().filter(|&&c| c == '\n').count();
            out.push(Ident { comps, line, name_lit });
            i = e;
            continue;
        }
        if b[i] == '\n' {
            line += 1;
        }
        i += 1;
    }
    out
}

/// The end of a bracketed attribute list (`@[…]`, `attribute […]`) or quotation that starts at
/// `start` (just after its opening bracket), and where its top-level entries start: brackets of
/// any kind nest, strings and `«…»` are skipped (a `]` or `,` in them ends nothing).
fn attr_entries(b: &[char], start: usize, close: char) -> (usize, Vec<usize>) {
    let mut depth = 0usize;
    let mut entries = vec![start];
    let mut j = start;
    while j < b.len() {
        match b[j] {
            '"' => {
                j += 1;
                while j < b.len() && b[j] != '"' {
                    j += if b[j] == '\\' { 2 } else { 1 };
                }
            }
            '«' => {
                if let Some(e) = guillemet_end(b, j) {
                    j = e;
                }
            }
            '(' | '[' | '{' => depth += 1,
            c @ (')' | ']' | '}') => {
                if depth == 0 && c == close {
                    return (j, entries);
                }
                depth = depth.saturating_sub(1);
            }
            ',' if depth == 0 => entries.push(j + 1),
            _ => {}
        }
        j += 1;
    }
    (j, entries)
}

/// The attribute an attribute entry starting at `i` names: after blanks, an erasing `-` and the
/// kinds `local` and `scoped`, the identifier Lean reads (`«init»`, `Lean.init`, `init«x»` are
/// `init`). `None` when no identifier follows (an antiquotation `$a`).
fn attr_name(b: &[char], mut i: usize) -> Option<Vec<String>> {
    let skip = |b: &[char], mut i: usize| {
        while i < b.len() && (b[i].is_whitespace() || b[i] == '-') {
            i += 1;
        }
        i
    };
    loop {
        i = skip(b, i);
        let (e, comps) = ident_at(b, i)?;
        if comps.len() == 1 && matches!(comps[0].as_str(), "local" | "scoped") && b[i] != '«' {
            i = e;
            continue;
        }
        return Some(comps);
    }
}

/// Whether an attribute named `comps` binds, replaces or runs compiled code.
fn banned_attr(comps: &[String]) -> bool {
    let full = comps.join(".");
    let last = comps.last().map(String::as_str).unwrap_or("");
    BANNED_ATTRIBUTES.contains(&full.as_str()) || BANNED_ATTRIBUTES.contains(&last) || comps.iter().any(|c| c.starts_with("builtin_"))
}

/// Whether `initialize` (ending at `end`) is one of the two allowed forms, alone on its line
/// and with nothing on the following lines belonging to it (the next line that is not blank
/// starts a command, at column 0): `initialize registerTraceClass `x` (or
/// `Lean.registerTraceClass`), or `initialize r : IO.Ref T ← IO.mkRef v` with one `←`, no `<-`,
/// `;` or `do`.
fn allowed_initialize(b: &[char], end: usize) -> bool {
    let eol = b[end..].iter().position(|&c| c == '\n').map_or(b.len(), |p| end + p);
    let rest: String = b[end..eol].iter().collect();
    let next_starts_command = b[eol..].split(|&c| c == '\n').skip(1).find(|l| l.iter().any(|c| !c.is_whitespace())).is_none_or(|l| !l[0].is_whitespace());
    if !next_starts_command || !rest.starts_with(char::is_whitespace) {
        return false;
    }
    let r = rest.trim();
    let ident = |s: &str| {
        let c: Vec<char> = s.chars().collect();
        !c.is_empty() && lean_id_first(c[0]) && c.iter().all(|&x| lean_id_rest(x) || x == '.') && !s.ends_with('.') && !s.contains("..")
    };
    let trace = r.strip_prefix("Lean.registerTraceClass").or_else(|| r.strip_prefix("registerTraceClass")).is_some_and(|t| t.starts_with(char::is_whitespace) && t.trim().strip_prefix('`').is_some_and(ident));
    let ref_ = (|| {
        let (lhs, rhs) = r.split_once('←')?;
        let (name, ty) = lhs.split_once(':')?;
        let v = rhs.trim().strip_prefix("IO.mkRef")?;
        let words_ok = !v.split(|c: char| !lean_id_rest(c)).any(|w| w == "do");
        Some(ident(name.trim()) && ty.trim().strip_prefix("IO.Ref").is_some_and(|t| t.starts_with(char::is_whitespace)) && v.starts_with(char::is_whitespace) && !r.contains("<-") && !rhs.contains('←') && !r.contains(';') && words_ok)
    })()
    .unwrap_or(false);
    trace || ref_
}

/// The problems of one implementer Lean file (empty: none).
pub fn problems(text: &str) -> Vec<String> {
    let mut bad = Vec::new();
    let mut say = |line: usize, what: String| {
        if bad.len() < 20 && !bad.contains(&format!("line {line}: {what}")) {
            bad.push(format!("line {line}: {what}"));
        }
    };
    let clean = match strip_comments(text) {
        Ok(c) => c,
        Err(line) => {
            say(line, "a string here ends elsewhere when read as an interpolated string (a string or comment inside `{…}` of a string): this check cannot tell what is code; bind the inner string with `let` first".into());
            return bad;
        }
    };
    let b: Vec<char> = clean.chars().collect();
    // commands, wherever Lean would read them as one
    let mut kws: Vec<&str> = BANNED_COMMANDS.iter().chain(BUILTIN_KEYWORDS).chain(INIT_MACROS).copied().collect();
    kws.extend(["initialize", "open", "export", "namespace", "attribute"]);
    let mut attr_lists: Vec<(usize, usize, char)> = Vec::new();
    for (k, line, _, end) in keyword_at(&b, &kws) {
        match k.as_str() {
            "initialize" => {
                if !allowed_initialize(&b, end) {
                    say(line, "`initialize` runs code when the module is imported (only `initialize registerTraceClass …` and `initialize r : IO.Ref … ← IO.mkRef …`, each alone on its line, and the commands `register_simp_attr`, `register_label_attr` and `register_option` are allowed)".into());
                }
            }
            "open" | "export" | "namespace" => {
                // the names it opens: identifiers and parenthesised lists, also on the following
                // lines while they are indented, up to `in` or anything else
                let mut j = end;
                loop {
                    while j < b.len() && b[j].is_whitespace() {
                        if b[j] == '\n' && b.get(j + 1).is_some_and(|c| !c.is_whitespace()) {
                            j = b.len();
                            break;
                        }
                        j += 1;
                    }
                    if j >= b.len() {
                        break;
                    }
                    if matches!(b[j], '(' | ')' | '→' | ',') {
                        j += 1;
                        continue;
                    }
                    let Some((e, comps)) = ident_at(&b, j) else { break };
                    if comps.len() == 1 && comps[0] == "in" {
                        break;
                    }
                    let first = comps.iter().find(|c| *c != "_root_").map(String::as_str).unwrap_or("");
                    if matches!(first, "IO" | "System") {
                        say(line, format!("`{k} {}`: opening `IO` or `System` (or entering their namespace) is not allowed (name `IO.println` and kin in full)", comps.join(".")));
                    }
                    j = e;
                }
            }
            "attribute" => {
                let j = end + b[end..].iter().take_while(|c| c.is_whitespace()).count();
                if b.get(j) == Some(&'[') {
                    attr_lists.push((j + 1, line, ']'));
                }
            }
            _ if k.starts_with("builtin_") => say(line, format!("`{k}` runs code outside elaboration")),
            _ if INIT_MACROS.contains(&k.as_str()) => say(line, format!("`{k}` expands to `initialize`, which runs code when the module is imported (of such commands only {} are allowed)", INIT_MACROS_ALLOWED.iter().map(|x| format!("`{x}`")).collect::<Vec<_>>().join(", "))),
            _ => say(line, format!("`{k}` runs code outside elaboration (or ends the file early)")),
        }
    }
    // attributes: `@[a, b c, local d]`, `attribute [a] x` (above) and `` `(attr| a) ``
    let mut line = 1;
    for i in 0..b.len() {
        if b[i] == '\n' {
            line += 1;
        } else if b[i] == '@' && b.get(i + 1) == Some(&'[') {
            attr_lists.push((i + 2, line, ']'));
        } else if b[i] == '`' && b.get(i + 1) == Some(&'(') {
            let j = i + 2 + b[i + 2..].iter().take_while(|c| c.is_whitespace()).count();
            if let Some((e, comps)) = ident_at(&b, j) {
                let e = e + b[e..].iter().take_while(|c| c.is_whitespace()).count();
                if b.get(e) == Some(&'|') && comps.last().is_some_and(|c| c.starts_with("attr")) {
                    attr_lists.push((e + 1, line, ')'));
                }
            }
        }
    }
    for (start, line, close) in attr_lists {
        let (_, entries) = attr_entries(&b, start, close);
        for e in entries {
            if let Some(comps) = attr_name(&b, e) {
                if banned_attr(&comps) {
                    say(line + b[start..e].iter().filter(|&&c| c == '\n').count(), format!("attribute `{}` binds, replaces or runs compiled code", comps.join(".")));
                }
            }
        }
    }
    // names
    for id in idents(&b) {
        let w = id.comps.join(".");
        let last = id.comps.last().map(String::as_str).unwrap_or("");
        let line = id.line;
        if BUILTIN_NAMES.contains(&w.as_str()) || BUILTIN_NAMES.contains(&last) {
            say(line, format!("`{w}` names a builtin attribute (which binds or runs compiled code)"));
        } else if id.name_lit && (BANNED_ATTRIBUTES.contains(&last) || COMMAND_KINDS.contains(&last)) {
            say(line, format!("the name literal `` `{w} `` names an attribute or command that binds or runs compiled code"));
        } else if w.to_ascii_lowercase().contains("unsafe") && w != "allowUnsafeReducibility" {
            say(line, format!("`{w}`: nothing unsafe"));
        } else if BANNED_NAMES.contains(&w.as_str()) || BANNED_NAMES.contains(&last) {
            say(line, format!("`{w}` evaluates compiled code, writes modules or skips the kernel"));
        } else if let Some(i) = id.comps.iter().position(|c| c == "IO") {
            if let Some(next) = id.comps.get(i + 1) {
                if !IO_ALLOWED.contains(&next.as_str()) {
                    say(line, format!("`{w}`: of `IO`, only {} may be used", IO_ALLOWED.iter().map(|x| format!("`IO.{x}`")).collect::<Vec<_>>().join(", ")));
                }
            }
        } else if id.comps.iter().any(|c| c == "Command") && last == "eval" {
            say(line, format!("`{w}`: no evaluation"));
        }
    }
    // a refused command, attribute or kind spelled out as a whole string (`Name.mkSimple "init"`)
    for (s, line) in strings(&b) {
        let s = s.as_str();
        if BANNED_COMMANDS.contains(&s) || INIT_MACROS.contains(&s) || BANNED_ATTRIBUTES.contains(&s) || COMMAND_KINDS.contains(&s) || BUILTIN_KEYWORDS.contains(&s) {
            say(line, format!("the string \"{s}\" names a command or attribute that runs or binds compiled code"));
        }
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
/// `@[default_target] lean_lib «<ns>» {}`. With `anneal`, the Anneal backend's, which also
/// requires the link `crate::anneal::LINK`: that link must lead to `anneal`. A lakefile is a Lean program Lake runs, so a
/// different one is refused rather than run.
pub fn check_lakefile(proofs: &Path, ns: &str, aeneas: Option<&Path>, anneal: Option<&Path>) -> Result<(), String> {
    let path = proofs.join("lakefile.lean");
    let text = std::fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
    let mut lines: Vec<&str> = text.lines().map(|l| l.trim_end()).filter(|l| !l.is_empty()).collect();
    let bad = |why: &str| Err(format!("FAIL: lakefile.lean: {why}; it must be exactly what `cargo djinn translate` writes (import Lake / open Lake DSL / require aeneas from \"…\" / package «…» {{}} / @[default_target] lean_lib «{ns}» {{}})"));
    if let Some(want) = anneal {
        let link = crate::anneal::LINK;
        if lines.get(3) != Some(&format!("require anneal from \"{link}\"").as_str()) {
            return bad(&format!("no `require anneal from \"{link}\"` line"));
        }
        lines.remove(3);
        if std::fs::read_link(proofs.join(link)).ok().as_deref() != Some(want) {
            return Err(format!("FAIL: {link} does not lead to Anneal's library ({})", want.display()));
        }
    }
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

    /// `problems(src)` refuses `src` with a message naming `what`.
    fn refused_for(src: &str, what: &str) {
        let p = problems(src);
        assert!(p.iter().any(|x| x.contains(what)), "not refused for `{what}`: {src:?}: {p:?}");
    }

    #[test]
    fn commands_refused_wherever_lean_reads_them() {
        // every refused command glued to text, quoted, followed by a character Lean does not take
        // in identifiers, after a projection, as a name literal and as a string
        for k in BANNED_COMMANDS.iter().chain(INIT_MACROS).chain(&["initialize"]) {
            let mut srcs = vec![format!("{k} x"), format!("def s := \"{k}\""), format!("def s := s!\"{{x}} {k}\"")];
            if k.starts_with('#') {
                srcs.extend([format!("theorem t : True := trivial{k} 1"), format!("example : Nat := 0{k} 1"), format!("{k}x 1")]);
            } else {
                srcs.extend([
                    format!("theorem t : True := trivial {k} x"),
                    format!("example : Nat := 0{k} x"),
                    format!("{k}«x» y"),
                    format!("{k}\u{208a} x"),
                    format!("{k}\u{434} x"),
                    format!("def a := (f).{k}"),
                    format!("def a := Lean.mkIdent `{k}"),
                ]);
            }
            if k.ends_with('%') {
                srcs.push(format!("{k}x"));
            }
            for src in srcs {
                refused_for(&src, k);
            }
        }
    }

    #[test]
    fn commands_allowed_inside_identifiers() {
        for k in BANNED_COMMANDS.iter().chain(INIT_MACROS).chain(&["initialize"]) {
            let mut srcs = vec![format!("-- {k}\n/- {k} /- {k} -/ {k} -/\ntheorem t : True := trivial")];
            if !k.starts_with('#') && !k.ends_with('%') {
                srcs.extend([
                    format!("def {k}_x := 1"),
                    format!("def {k}! := 1"),
                    format!("def x{k} := 1"),
                    format!("def {k}\u{2081} := 1"),
                    format!("def {k}\u{e9} := 1"),
                    format!("def Foo.{k} := 1"),
                    format!("def {k}.foo := 1"),
                    format!("def {k}.«x» := 1"),
                    format!("def a := h.{k}.b"),
                ]);
            }
            // `register_grind_attr'` is a refused command of its own
            if !k.starts_with('#') && !k.ends_with('%') && !INIT_MACROS.contains(&format!("{k}'").as_str()) {
                srcs.push(format!("def {k}' := 1"));
            }
            for src in srcs {
                assert_eq!(problems(&src), Vec::<String>::new(), "refused: {src:?}");
            }
        }
    }

    #[test]
    fn guard() {
        // `#guard` evaluates compiled code; the longer `#guard_*` commands do not
        for src in ["#guard 1 + 1 == 2", "theorem t : True := trivial#guard true", "#guardtrue", "#guard_msgs in\n#guard true", "def k := `Lean.Parser.Command.guardCmd", "def s := \"#guard\""] {
            assert!(!problems(src).is_empty(), "not refused: {src:?}");
        }
        for src in [
            "/-- info: 2 -/\n#guard_msgs in\n#check 2",
            "#guard_expr 1 + 1 =~ 2",
            "#guard_panic in\nexample : True := trivial",
            "example : True := by\n  guard_target = True\n  trivial",
            "-- #guard true\ntheorem t : True := trivial",
        ] {
            assert_eq!(problems(src), Vec::<String>::new(), "refused: {src:?}");
        }
    }

    #[test]
    fn evaluating_commands() {
        // `#widget`, `#postprocess_traces`/`postprocess_traces`, `register_error_explanation` and
        // `idbg` evaluate compiled code: refused as commands, terms and `do` elements
        for (src, what) in [
            ("#widget helloWidget", "#widget"),
            ("#postprocess_traces t myPost", "#postprocess_traces"),
            ("postprocess_traces myPost in\nexample : True := trivial", "postprocess_traces"),
            ("register_error_explanation lean.foo { summary := \"x\", sinceVersion := \"4.0.0\" }", "register_error_explanation"),
            ("def f (x : Nat) : IO Unit := do\n  idbg x\n  pure ()", "idbg"),
            ("def g := idbg 1; 2", "idbg"),
            ("def k := mkNode ``Lean.Parser.Term.idbg #[]", "idbg"),
            ("def k := `Lean.Widget.widgetCmd", "widgetCmd"),
        ] {
            refused_for(src, what);
        }
        for src in ["def idbg_x := 1\ndef widget := 2\ndef Foo.idbg := 3", "-- #widget w\n/- idbg 1 -/\ntheorem t : True := trivial", "def register_error_explanations := 1"] {
            assert_eq!(problems(src), Vec::<String>::new(), "refused: {src:?}");
        }
    }

    #[test]
    fn initialize_forms() {
        for src in [
            "initialize do pure ()",
            "meta initialize x : Nat ← pure 0",
            "initialize registerTraceClass `x >>= fun _ => danger",
            "initialize registerTraceClass `x\n  danger",
            "initialize registerTraceClass ``x",
            "initialize\n  registerTraceClass `x",
            "initialize r : IO.Ref Nat ← IO.mkRef (<- danger)",
            "initialize r : IO.Ref Nat ← IO.mkRef (← danger)",
            "initialize r : IO.Ref Nat ← IO.mkRef 0; danger",
            "initialize r : IO.Ref Nat ← IO.mkRef 0\n  danger",
            "initialize r : IO.Ref Nat ← IO.mkRef (do danger)",
            "initialize r : Nat ← IO.mkRef 0",
            "initialize r : IO.Ref Nat ← danger",
        ] {
            refused_for(src, "`initialize`");
        }
        for src in [
            "initialize Lean.registerTraceClass `uniq_auto\n\nnamespace X",
            "initialize registerTraceClass `a.b",
            "initialize ensRef : IO.Ref (Std.HashMap Name (Array Name)) ← IO.mkRef {}\n\n/-- doc -/\ndef x := 1",
            "def initialize_x := 1\ndef Foo.initialize := 2\ntheorem t : x.initialize = 1 := rfl",
        ] {
            assert_eq!(problems(src), Vec::<String>::new(), "refused: {src:?}");
        }
    }

    #[test]
    fn init_macros() {
        // the allowed ones, with and without a doc comment, are not refused
        for src in [
            "register_simp_attr my_simp_set\n\n/-- labels -/\nregister_label_attr my_label",
            "/-- a simp set -/\nregister_simp_attr my_simp",
            "register_option sweep.debug : Bool := { defValue := false }",
        ] {
            assert_eq!(problems(src), Vec::<String>::new(), "refused: {src:?}");
        }
        assert!(INIT_MACROS.iter().all(|m| !INIT_MACROS_ALLOWED.contains(m)));
        // Aeneas' primed variants are not the allowed ones
        refused_for("register_simp_attr' ext extProc my_simp", "register_simp_attr'");
        refused_for("register_grind_attr' ext my_grind", "register_grind_attr'");
        refused_for("register_grind_attr my_grind", "register_grind_attr");
        refused_for("declare_aesop_rule_sets [Foo]", "declare_aesop_rule_sets");
        refused_for("register_builtin_option x : Bool := {}", "register_builtin_option");
    }

    #[test]
    fn attributes_refused_everywhere() {
        for a in BANNED_ATTRIBUTES {
            for src in [
                format!("@[{a}] def y := 1"),
                format!("@[{a} x] def y := 1"),
                format!("@[simp,{a}] def y := 1"),
                format!("@[local {a}] def y := 1"),
                format!("@[scoped«{a}»] def y := 1"),
                format!("@[«{a}» x] def y := 1"),
                format!("@[Lean.{a}] def y := 1"),
                format!("@[_root_.{a}] def y := 1"),
                format!("@[{a}«x»] def y := 1"),
                format!("@[{a}\"c\"] def y := 1"),
                format!("@[foo \"]\", {a}] def y := 1"),
                format!("@[foo «]», {a}] def y := 1"),
                format!("@[instance (priority := low), {a}] def y := 1"),
                format!("@[-{a}] def y := 1"),
                format!("attribute [{a}] y"),
                format!("attribute[{a}] y"),
                format!("example : Nat := 0attribute [{a}] y"),
                format!("attribute\n  [{a}] y"),
                format!("attribute [local {a}] y"),
                format!("def n := Lean.mkIdent `{a}"),
                format!("def n := Lean.mkIdent ``Lean.Parser.Attr.{a}"),
                format!("def n := Lean.Name.mkSimple \"{a}\""),
                format!("macro \"m\" : attr => `(attr| {a} x)"),
                format!("macro \"m\" : attr => `( attr |{a})"),
                format!("def q := `(Lean.Parser.Term.attrInstance| {a})"),
            ] {
                refused_for(&src, a);
            }
        }
    }

    #[test]
    fn attribute_names_allowed_as_parts() {
        for a in BANNED_ATTRIBUTES {
            let mut srcs = vec![
                format!("@[simp] theorem {a}_x : True := trivial"),
                format!("theorem t ({a}_v : Nat) : {a}_v = {a}_v := rfl"),
                format!("attribute [simp] {a}_lemma"),
                format!("def n := `{a}_x"),
                format!("-- @[{a}]\ntheorem t : True := trivial"),
            ];
            // as a plain identifier and in a string, where it is no keyword or refused name of
            // its own
            if !matches!(*a, "extern" | "implemented_by" | "simproc") {
                srcs.push(format!("def f ({a} : Nat) := {a} + Foo.{a}"));
                srcs.push(format!("def s := \"{a} x\" ++ \"x{a}\""));
            }
            for src in srcs {
                assert_eq!(problems(&src), Vec::<String>::new(), "refused: {src:?}");
            }
        }
        for src in ["def f := List.foldl (init := 0) g", "def s := s!\"{init}\"", "theorem t (init : Nat) : init = init := rfl"] {
            assert_eq!(problems(src), Vec::<String>::new(), "refused: {src:?}");
        }
    }

    #[test]
    fn open_io_refused_everywhere() {
        for src in [
            "open«IO» in\ndef x := FS.writeFile",
            "example : Nat := 0open IO",
            "open _root_.IO.FS in\ndef x := 1",
            "open Lean\n  IO.FS in\ndef x := 1",
            "namespace «IO»",
            "export IO (FS)",
            "open scoped System",
            "open Lean (x) IO",
        ] {
            refused_for(src, "opening `IO` or `System`");
        }
        for src in ["open Lean in\ndef x := 1", "def openIO := 1\ndef Foo.open := 2", "open Lean Elab\ndef System.x := 1", "namespace Foo.IOx\nend Foo.IOx"] {
            assert_eq!(problems(src), Vec::<String>::new(), "refused: {src:?}");
        }
    }

    #[test]
    fn comments_and_strings_end_where_lean_ends_them() {
        // text that a misread string or comment would hide
        for src in [
            "def «/-» := 1\n#eval danger\ndef «-/» := 2",
            "def «--» := 1 #eval danger",
            "def a := r\"\\\"\ndef b := \"/-\"\n#eval danger\ndef c := \"-/\"",
            "def a := r#\"x\"/-\"#\n#eval danger\n-- -/",
            "def a := 0r\"\\\"\ndef b := \"/-\"\n#eval danger\ndef c := \"-/\"",
            "def a := 0'\"'\ndef b := \"/-\"\n#eval danger\ndef c := \"-/\"",
            "def a := s!\"{\"/-\"}\"\n#eval danger\ndef c := \"-/\"",
            "def a := \"{\"\ndef b := \"/-\"\n#eval danger\ndef c := \"-/\"",
        ] {
            assert!(!problems(src).is_empty(), "not refused: {src:?}");
        }
        for src in [
            "def s := s!\"{x} and {y + 1}\"",
            "def s := s!\"{ { a := 1 : P }.a }\"",
            "def c := '\"'\ndef d := \"--\" -- \"",
            "def r := r#\"a \" -- \"#\ndef t := \"}\"",
        ] {
            assert_eq!(problems(src), Vec::<String>::new(), "refused: {src:?}");
        }
    }

    #[test]
    fn lakefile_shape() {
        let d = std::env::temp_dir().join(format!("djinn-lakefile-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(d.join("a")).unwrap();
        let w = |t: &str| std::fs::write(d.join("lakefile.lean"), t).unwrap();
        w("import Lake\nopen Lake DSL\n\nrequire aeneas from \"a\"\n\npackage «x-y» {}\n\n@[default_target] lean_lib «NS» {}\n");
        assert!(check_lakefile(&d, "NS", Some(Path::new("a")), None).is_ok());
        assert!(check_lakefile(&d, "Other", None, None).is_err());
        // Anneal's library: only where the backend put it
        assert!(check_lakefile(&d, "NS", Some(Path::new("a")), Some(Path::new("a"))).is_err());
        assert!(check_lakefile(&d, "NS", Some(Path::new(".")), None).is_err());
        w("import Lake\nopen Lake DSL\n\nrequire aeneas from \"a\"\n\npackage «x» {}\n\n@[default_target] lean_lib «NS» {}\n#eval 1\n");
        assert!(check_lakefile(&d, "NS", None, None).is_err());
        w("import Lake\nopen Lake DSL\nrequire aeneas from \"a\"\npackage «x» { moreLeanArgs := #[\"-Dx\"] }\n@[default_target] lean_lib «NS» {}\n");
        assert!(check_lakefile(&d, "NS", None, None).is_err());
        let _ = std::fs::remove_dir_all(&d);
    }
}
