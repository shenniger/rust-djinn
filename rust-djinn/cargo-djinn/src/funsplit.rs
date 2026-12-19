//! Compartmentalized Aeneas model: `Code/Funs.lean` split into one Lean module per Rust module of
//! the translated program (`[package.metadata.djinn] split_funs = true`, or `DJINN_SPLIT_FUNS=1`).
//!
//! Aeneas writes the whole program's functions into one `Code/Funs.lean`, so every proof that
//! imports it is rebuilt after any change anywhere in the solution. Split, a proof imports only the
//! modules of the functions it reasons about (`<NS>.Code.Funs.Solution.Parser`, ...), and a
//! change to one Rust module rebuilds only the modules that (transitively) import its model.
//!
//! The split moves Aeneas's text, it never changes it: every declaration keeps its name, its
//! namespace, its attributes and its body, and the files keep Aeneas's header (options, `open`s,
//! `noncomputable section`). `Code/Funs.lean` stays, as the module that imports all the parts, so
//! the trusted files (`Statements.lean`, `Obligations.lean`) and every proof that imports it see
//! the same constants as before. The audit reads every module of the package wherever it lives
//! (`Audit.lean`: the modules under `.lake/build` reached from `Obligations`), so it replays the
//! parts like any other module.
//!
//! The parts:
//! - a declaration (a `def` with its doc comment and attributes, or a whole `mutual` block) belongs
//!   to the Rust source file Aeneas names in its doc comment (`Source: 'djinn/solution/x.rs'`):
//!   `Code/Funs/Solution/X.lean`; files outside the solution keep their path (`src/top.rs`:
//!   `Src.Top`);
//! - within a file, declarations are grouped by the other files they reach (transitively; files
//!   whose functions reach no other file, such as a `base.rs` of helpers, do not count):
//!   `Solution.Driver` holds what reaches nothing, `Solution.Driver_Lexer` what reaches `lexer.rs`,
//!   and a `run` calling `lexer::tokens` and `parser::parse` is in `Solution.Driver_Lexer_Parser`.
//!   So a proof about a function imports only the modules that function calls; a long reach is
//!   named by a hash (`<X>_R1234abcd`);
//! - files whose declarations depend on each other in a cycle are one module (the first name);
//! - each part imports Aeneas's own imports and the parts it uses, in dependency order.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

use crate::verify::{lean_tokens, LeanTok};

/// One top-level declaration of `Funs.lean`, or one `mutual` block, with the lines before it that
/// belong to it (doc comment, attributes).
#[derive(Debug, Clone)]
struct Chunk {
    text: String,
    /// The names it declares (as written: relative to the namespace)
    names: Vec<String>,
    /// The source files its doc comments name
    sources: Vec<String>,
    /// The Rust names of its doc comments (`my_crate::solution::x::f`)
    rust_names: Vec<String>,
}

/// The result of a split: the part files (relative to `Code/`) and their texts, the umbrella.
#[derive(Debug)]
pub struct Split {
    /// `(module suffix, text)`: `Solution.Parser` is `Code/Funs/Solution/Parser.lean`
    pub parts: Vec<(String, String)>,
    pub umbrella: String,
}

/// Is the split asked for: `split_funs = true` in the crate's `[package.metadata.djinn]`, or
/// `DJINN_SPLIT_FUNS=1`.
pub fn wanted(crate_dir: &Path) -> bool {
    if let Ok(v) = std::env::var("DJINN_SPLIT_FUNS") {
        return matches!(v.trim(), "1" | "true" | "yes");
    }
    fs::read_to_string(crate_dir.join("Cargo.toml"))
        .ok()
        .and_then(|t| t.parse::<toml::Value>().ok())
        .and_then(|v| v.get("package")?.get("metadata")?.get("djinn")?.get("split_funs")?.as_bool())
        .unwrap_or(false)
}

/// Split `code_dir/Funs.lean` in place: writes `code_dir/Funs/**.lean` and replaces `Funs.lean`
/// with the umbrella. `solution_rel`: the solution directory relative to the crate
/// (`djinn/solution`). Returns the number of parts.
pub fn split_in_place(code_dir: &Path, ns: &str, solution_rel: &str) -> Result<usize, String> {
    let path = code_dir.join("Funs.lean");
    let text = fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
    let split = split(&text, ns, solution_rel)?;
    let dir = code_dir.join("Funs");
    let _ = fs::remove_dir_all(&dir);
    for (m, t) in &split.parts {
        let f = dir.join(format!("{}.lean", m.replace('.', "/")));
        if let Some(p) = f.parent() {
            fs::create_dir_all(p).map_err(|e| format!("{}: {e}", p.display()))?;
        }
        fs::write(&f, t).map_err(|e| format!("{}: {e}", f.display()))?;
    }
    fs::write(&path, &split.umbrella).map_err(|e| format!("{}: {e}", path.display()))?;
    Ok(split.parts.len())
}

/// `verify --quick --only LIST` (or `DJINN_QUICK_ONLY=LIST`): the modules a compartment check
/// builds instead of the whole library, comma- or space-separated, each a module name or one
/// relative to the namespace (`Proofs.Parser` is `<NS>.Proofs.Parser`). Empty:
/// the whole library (an ordinary quick check).
pub fn quick_only(ns: &str) -> Vec<String> {
    only_modules(&std::env::var("DJINN_QUICK_ONLY").unwrap_or_default(), ns)
}

/// The module names of a `--only` list (see `quick_only`).
fn only_modules(v: &str, ns: &str) -> Vec<String> {
    v.split(|c: char| c == ',' || c.is_whitespace())
        .filter(|m| !m.is_empty())
        .map(|m| if m == ns || m.starts_with(&format!("{ns}.")) { m.to_string() } else { format!("{ns}.{m}") })
        .collect()
}

/// The modules of `only` that have no file under `proofs` (a typo would otherwise build nothing).
pub fn missing_modules(proofs: &Path, only: &[String]) -> Vec<String> {
    only.iter().filter(|m| !proofs.join(format!("{}.lean", m.replace('.', "/"))).exists()).cloned().collect()
}

/// The Lean module name component for a Rust path component (`elab_decl` → `ElabDecl`).
fn camel(s: &str) -> String {
    let mut out = String::new();
    let mut up = true;
    for c in s.chars() {
        if c == '_' || c == '-' {
            up = true;
        } else if c.is_ascii_alphanumeric() {
            if up {
                out.extend(c.to_uppercase());
            } else {
                out.push(c);
            }
            up = false;
        }
    }
    if out.is_empty() || out.starts_with(|c: char| c.is_ascii_digit()) {
        out.insert(0, 'M');
    }
    // keywords a module name component cannot be
    if matches!(out.as_str(), "Type" | "Sort" | "Prop") {
        out.push('_');
    }
    out
}

/// The part a source file's declarations go to: `djinn/solution/front/lexer.rs` →
/// `Solution.Front.Lexer`, `djinn/solution/mod.rs` → `Solution`, `src/top.rs` → `Src.Top`.
fn part_of_source(src: &str, solution_rel: &str) -> Option<String> {
    if src.starts_with('/') || src.contains("..") || !src.ends_with(".rs") {
        return None;
    }
    let sol = solution_rel.trim_end_matches('/');
    let rel = match src.strip_prefix(sol).and_then(|r| r.strip_prefix('/')) {
        Some(r) => format!("solution/{r}"),
        None => src.to_string(),
    };
    let rel = rel.trim_end_matches(".rs");
    let mut comps: Vec<&str> = rel.split('/').filter(|c| !c.is_empty()).collect();
    if comps.len() > 1 && (comps.last() == Some(&"mod") || comps.last() == Some(&"lib")) {
        comps.pop();
    }
    Some(comps.iter().map(|c| camel(c)).collect::<Vec<_>>().join("."))
}

/// The part from a Rust name (`krate::a::b::f` → `A.B`), when the source file is unknown.
fn part_of_rust_name(n: &str) -> String {
    let segs: Vec<&str> = n.split("::").collect();
    let mods: Vec<&str> = segs.iter().skip(1).take_while(|s| !s.starts_with('{')).copied().collect();
    // the last segment is the item's own name, unless an `{impl ...}` segment follows the modules
    let in_impl = segs.iter().any(|s| s.starts_with('{'));
    let mods = if !in_impl && mods.len() > 1 { &mods[..mods.len() - 1] } else { &mods[..] };
    if mods.is_empty() {
        "Root".into()
    } else {
        mods.iter().map(|c| camel(c)).collect::<Vec<_>>().join(".")
    }
}

/// The name a declaration line declares (`def`, `theorem`, `abbrev`, ... after attributes and
/// modifiers), if it is one.
fn declared_name(line: &str) -> Option<String> {
    let mut rest = line.trim_start();
    loop {
        if let Some(r) = rest.strip_prefix("@[") {
            let close = r.find(']')?;
            rest = r[close + 1..].trim_start();
            continue;
        }
        let mut progressed = false;
        for m in ["noncomputable ", "private ", "protected ", "partial ", "unsafe ", "nonrec "] {
            if let Some(r) = rest.strip_prefix(m) {
                rest = r.trim_start();
                progressed = true;
            }
        }
        if !progressed {
            break;
        }
    }
    for kw in ["def ", "theorem ", "abbrev ", "instance ", "opaque ", "axiom ", "irreducible_def "] {
        if let Some(r) = rest.strip_prefix(kw) {
            let name: String = r.trim_start().chars().take_while(|c| !c.is_whitespace() && !matches!(c, '(' | ':' | '{' | '[')).collect();
            return (!name.is_empty()).then_some(name);
        }
    }
    None
}

/// The column-0 lines that continue the declaration before them.
const CONTINUATIONS: &[&str] = &["partial_fixpoint", "termination_by", "decreasing_by", "where", "deriving"];

/// Is a column-0 line the start of a declaration's prefix or of a declaration?
fn starts_item(line: &str) -> bool {
    line.starts_with("/--") || line.starts_with("@[") || line.starts_with("set_option ") || declared_name(line).is_some()
}

/// The dotted identifiers of `text` (`a.b.c`, whitespace-free), from Lean's lexical rules
/// (comments, strings and chars skipped).
fn dotted_idents(text: &str) -> Result<Vec<String>, String> {
    let toks = lean_tokens(text)?;
    let mut out = Vec::new();
    let mut i = 0;
    while i < toks.len() {
        if let (LeanTok::Ident(s), _, mut e) = &toks[i] {
            let mut name = s.clone();
            let mut j = i + 1;
            while j + 1 < toks.len() {
                match (&toks[j], &toks[j + 1]) {
                    ((LeanTok::Other('.'), s1, e1), (LeanTok::Ident(n), s2, e2)) if *s1 == e && *s2 == *e1 => {
                        name.push('.');
                        name.push_str(n);
                        e = *e2;
                        j += 2;
                    }
                    _ => break,
                }
            }
            out.push(name);
            i = j;
        } else {
            i += 1;
        }
    }
    Ok(out)
}

/// Split Aeneas's `Funs.lean` text (see the module documentation).
pub fn split(text: &str, ns: &str, solution_rel: &str) -> Result<Split, String> {
    let lines: Vec<&str> = text.split_inclusive('\n').collect();
    let ns_line = format!("namespace {ns}");
    let end_line = format!("end {ns}");
    let ns_i = lines.iter().position(|l| l.trim_end() == ns_line).ok_or_else(|| format!("Funs.lean: no `{ns_line}` line"))?;
    let end_i = lines.iter().rposition(|l| l.trim_end() == end_line).ok_or_else(|| format!("Funs.lean: no `{end_line}` line"))?;
    if end_i <= ns_i {
        return Err("Funs.lean: `end` before `namespace`".into());
    }
    let header: String = lines[..ns_i].concat();
    let footer: String = lines[end_i + 1..].concat();
    if !footer.trim().is_empty() {
        return Err(format!("Funs.lean: text after `{end_line}`"));
    }
    // header: the leading comments, `module`, the imports, then the rest (options, opens, sections)
    let mut imports = Vec::new();
    let mut preamble = String::new();
    let mut seen_module = false;
    let mut in_imports = true;
    for l in header.split_inclusive('\n') {
        let t = l.trim();
        if in_imports && (t.is_empty() || t.starts_with("--")) {
            continue;
        }
        if in_imports && t == "module" {
            seen_module = true;
            continue;
        }
        if in_imports && (t.starts_with("import ") || t.starts_with("public import ")) {
            imports.push(t.to_string());
            continue;
        }
        in_imports = false;
        preamble.push_str(l);
    }
    if preamble.contains("/-") && !preamble.contains("-/") {
        return Err("Funs.lean: unterminated comment in the header".into());
    }
    // the chunks
    let mut chunks: Vec<Chunk> = Vec::new();
    let mut cur = String::new();
    let mut cur_has_decl = false;
    let mut depth = 0usize;
    let flush = |cur: &mut String, chunks: &mut Vec<Chunk>| {
        if !cur.trim().is_empty() {
            chunks.push(Chunk { text: std::mem::take(cur), names: Vec::new(), sources: Vec::new(), rust_names: Vec::new() });
        } else {
            cur.clear();
        }
    };
    for l in &lines[ns_i + 1..end_i] {
        let col0 = !l.starts_with(char::is_whitespace);
        if depth == 0 && col0 && !l.trim().is_empty() {
            if l.trim_end() == "mutual" {
                if cur_has_decl {
                    flush(&mut cur, &mut chunks);
                }
                cur_has_decl = true;
                depth = 1;
                cur.push_str(l);
                continue;
            }
            if starts_item(l) {
                if cur_has_decl {
                    flush(&mut cur, &mut chunks);
                    cur_has_decl = false;
                }
                if declared_name(l).is_some() {
                    cur_has_decl = true;
                }
            } else if !(cur_has_decl && CONTINUATIONS.iter().any(|k| l.starts_with(k))) {
                return Err(format!("Funs.lean: unexpected top-level line `{}`", l.trim_end()));
            }
        } else if depth > 0 && col0 && l.trim_end() == "end" {
            depth = 0;
        }
        cur.push_str(l);
    }
    if depth != 0 {
        return Err("Funs.lean: unterminated `mutual` block".into());
    }
    flush(&mut cur, &mut chunks);
    for c in chunks.iter_mut() {
        for l in c.text.lines() {
            if let Some(n) = declared_name(l) {
                c.names.push(n);
            }
            let t = l.trim_start();
            if let Some(r) = t.strip_prefix("Source: '") {
                if let Some(q) = r.find('\'') {
                    c.sources.push(r[..q].to_string());
                }
            }
            if let Some(r) = t.strip_prefix("/-- [") {
                if let Some(q) = r.find("]:") {
                    c.rust_names.push(r[..q].to_string());
                }
            }
        }
        if c.names.is_empty() {
            return Err(format!("Funs.lean: a top-level block declares nothing: `{}`", c.text.lines().next().unwrap_or("").trim()));
        }
    }
    let mut owner: BTreeMap<String, usize> = BTreeMap::new();
    for (i, c) in chunks.iter().enumerate() {
        for n in &c.names {
            owner.insert(n.clone(), i);
        }
    }
    // the chunks each chunk uses (a dotted name, or any of its prefixes, that a chunk declares;
    // with or without the namespace)
    let ns_dot = format!("{ns}.");
    let mut deps: Vec<BTreeSet<usize>> = Vec::with_capacity(chunks.len());
    for (i, c) in chunks.iter().enumerate() {
        let mut d = BTreeSet::new();
        for id in dotted_idents(&c.text).map_err(|e| format!("Funs.lean: {e}"))? {
            let mut n: &str = id.strip_prefix(&ns_dot).unwrap_or(&id);
            loop {
                if let Some(&k) = owner.get(n) {
                    if k != i {
                        d.insert(k);
                    }
                    break;
                }
                match n.rfind('.') {
                    Some(p) => n = &n[..p],
                    None => break,
                }
            }
        }
        if let Some(&k) = d.iter().find(|&&k| k > i) {
            return Err(format!("Funs.lean: `{}` uses `{}`, declared after it", chunks[i].names[0], chunks[k].names[0]));
        }
        deps.push(d);
    }
    // each chunk's file
    let file: Vec<String> = chunks
        .iter()
        .map(|c| c.sources.iter().find_map(|s| part_of_source(s, solution_rel)).unwrap_or_else(|| c.rust_names.first().map(|n| part_of_rust_name(n)).unwrap_or_else(|| "Root".into())))
        .collect();
    // the files each chunk reaches (transitively: chunks come in dependency order)
    let mut reach: Vec<BTreeSet<&str>> = Vec::with_capacity(chunks.len());
    for i in 0..chunks.len() {
        let mut r = BTreeSet::new();
        for &k in &deps[i] {
            r.insert(file[k].as_str());
            r.extend(reach[k].iter().copied());
        }
        r.remove(file[i].as_str());
        reach.push(r);
    }
    // leaf files (whose functions reach no other file) do not tell parts apart: depending on one
    // is cheap and almost everything does
    let mut file_reach: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
    for i in 0..chunks.len() {
        file_reach.entry(file[i].as_str()).or_default().extend(reach[i].iter().copied());
    }
    let leaf: BTreeSet<&str> = file_reach.iter().filter(|(_, r)| r.is_empty()).map(|(f, _)| *f).collect();
    // a file's functions are grouped by the other (non-leaf) files they reach: a proof about a
    // function imports only the passes that function really calls, never the ones a pipeline
    // driver of the same file calls (`run` calling `parser::parse`, ...)
    let short = |f: &str| f.strip_prefix("Solution.").unwrap_or(f).split('.').collect::<String>();
    let part: Vec<String> = (0..chunks.len())
        .map(|i| {
            let r: Vec<&str> = reach[i].iter().copied().filter(|f| !leaf.contains(f)).collect();
            if r.is_empty() {
                return file[i].clone();
            }
            let suffix: String = r.iter().map(|f| short(f)).collect::<Vec<_>>().join("_");
            if suffix.len() <= 48 {
                format!("{}_{suffix}", file[i])
            } else {
                // a stable short name for a long reach (FNV-1a of the reached files)
                let mut h: u32 = 0x811c9dc5;
                for b in r.join(",").bytes() {
                    h ^= b as u32;
                    h = h.wrapping_mul(0x01000193);
                }
                format!("{}_R{h:08x}", file[i])
            }
        })
        .collect();
    // the parts' graph; cycles merged (into the part whose first chunk comes first)
    let mut names: Vec<String> = Vec::new();
    for p in &part {
        if !names.contains(p) {
            names.push(p.clone());
        }
    }
    let idx: BTreeMap<&str, usize> = names.iter().enumerate().map(|(i, n)| (n.as_str(), i)).collect();
    let mut g: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); names.len()];
    for (i, d) in deps.iter().enumerate() {
        let a = idx[part[i].as_str()];
        for &k in d {
            let b = idx[part[k].as_str()];
            if a != b {
                g[a].insert(b);
            }
        }
    }
    let comp = sccs(&g);
    // representative of each component: its first part (by first appearance)
    let mut rep: Vec<usize> = (0..names.len()).collect();
    for c in &comp {
        let r = *c.iter().min().unwrap();
        for &m in c {
            rep[m] = r;
        }
    }
    let chunk_part: Vec<usize> = part.iter().map(|p| rep[idx[p.as_str()]]).collect();
    let mut members: BTreeMap<usize, Vec<String>> = BTreeMap::new();
    for (m, &r) in rep.iter().enumerate() {
        members.entry(r).or_default().push(names[m].clone());
    }
    let mut pdeps: BTreeMap<usize, BTreeSet<usize>> = BTreeMap::new();
    for (i, d) in deps.iter().enumerate() {
        let a = chunk_part[i];
        let e = pdeps.entry(a).or_default();
        for &k in d {
            if chunk_part[k] != a {
                e.insert(chunk_part[k]);
            }
        }
    }
    // a module name must not be a prefix-directory clash with a file of the same name: Lean allows
    // `A.lean` next to `A/B.lean`, so nothing to do there; distinct parts have distinct names
    let module = |p: usize| format!("{ns}.Code.Funs.{}", names[p]);
    let preamble_head = if seen_module { "module\n" } else { "" };
    let mut parts = Vec::new();
    let reps: Vec<usize> = members.keys().copied().collect();
    for &p in &reps {
        let mut t = String::new();
        t.push_str(&format!("-- THIS FILE WAS AUTOMATICALLY GENERATED BY AENEAS, split by `cargo djinn` (split_funs)\n-- [{}]: the functions of {}\n", ns, members[&p].join(", ")));
        t.push_str(preamble_head);
        for i in &imports {
            t.push_str(i);
            t.push('\n');
        }
        let kw = if seen_module { "public import" } else { "import" };
        for &d in pdeps.get(&p).into_iter().flatten() {
            t.push_str(&format!("{kw} {}\n", module(d)));
        }
        t.push_str(&preamble);
        t.push_str(&lines[ns_i]);
        for (i, c) in chunks.iter().enumerate() {
            if chunk_part[i] == p {
                t.push_str(&c.text);
            }
        }
        t.push_str(&lines[end_i]);
        if !t.ends_with('\n') {
            t.push('\n');
        }
        parts.push((names[p].clone(), t));
    }
    let mut u = String::new();
    u.push_str(&format!("-- THIS FILE WAS AUTOMATICALLY GENERATED BY AENEAS, split by `cargo djinn` (split_funs)\n-- [{ns}]: function definitions: every part of the model, in Code/Funs/\n"));
    u.push_str(preamble_head);
    let kw = if seen_module { "public import" } else { "import" };
    for i in &imports {
        u.push_str(i);
        u.push('\n');
    }
    for &p in &reps {
        u.push_str(&format!("{kw} {}\n", module(p)));
    }
    Ok(Split { parts, umbrella: u })
}

/// Strongly connected components (Tarjan, iterative).
fn sccs(g: &[BTreeSet<usize>]) -> Vec<Vec<usize>> {
    let n = g.len();
    let mut index = vec![usize::MAX; n];
    let mut low = vec![0; n];
    let mut on = vec![false; n];
    let mut stack = Vec::new();
    let mut out = Vec::new();
    let mut next = 0;
    let adj: Vec<Vec<usize>> = g.iter().map(|s| s.iter().copied().collect()).collect();
    for s in 0..n {
        if index[s] != usize::MAX {
            continue;
        }
        let mut work: Vec<(usize, usize)> = vec![(s, 0)];
        while let Some(&mut (v, ref mut ei)) = work.last_mut() {
            if *ei == 0 && index[v] == usize::MAX {
                index[v] = next;
                low[v] = next;
                next += 1;
                stack.push(v);
                on[v] = true;
            }
            if *ei < adj[v].len() {
                let w = adj[v][*ei];
                *ei += 1;
                if index[w] == usize::MAX {
                    work.push((w, 0));
                } else if on[w] {
                    low[v] = low[v].min(index[w]);
                }
            } else {
                work.pop();
                if let Some(&(u, _)) = work.last() {
                    low[u] = low[u].min(low[v]);
                }
                if low[v] == index[v] {
                    let mut c = Vec::new();
                    loop {
                        let w = stack.pop().unwrap();
                        on[w] = false;
                        c.push(w);
                        if w == v {
                            break;
                        }
                    }
                    out.push(c);
                }
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    const HEAD: &str = "-- THIS FILE WAS AUTOMATICALLY GENERATED BY AENEAS\nmodule\npublic import Aeneas\npublic import NS.Code.Types\n@[expose] public section\nopen Aeneas\nnoncomputable section\n\nnamespace NS\n\n";

    fn item(rust: &str, src: &str, body: &str) -> String {
        format!("/-- [k::{rust}]:\n    Source: '{src}'\n    Visibility: public -/\n{body}\n\n")
    }

    #[test]
    fn splits_by_file_with_drivers_and_cycles() {
        let mut t = HEAD.to_string();
        t += &item("solution::base::id", "djinn/solution/base.rs", "def solution.base.id (x : Nat) : Result Nat := ok x");
        t += &item("solution::lin::step", "djinn/solution/lin.rs", "def solution.lin.step (x : Nat) : Result Nat := solution.base.id x");
        t += &item("solution::lin::run", "djinn/solution/lin.rs", "def solution.lin.run (x : Nat) : Result Nat := solution.lin.step x");
        t += &item("solution::asm::emit", "djinn/solution/asm.rs", "@[reducible]\ndef solution.asm.emit (x : Nat) : Result Nat := solution.base.id x");
        t += &item("solution::asm::backend", "djinn/solution/asm.rs", "def solution.asm.backend (x : Nat) : Result Nat := do\n  let y ← solution.lin.run x\n  solution.asm.emit y");
        t += "mutual\n\n";
        t += &item("solution::a::f", "djinn/solution/a.rs", "def solution.a.f (x : Nat) : Result Nat := solution.b.g x\npartial_fixpoint");
        t += &item("solution::b::g", "djinn/solution/b.rs", "def solution.b.g (x : Nat) : Result Nat := solution.a.f x\npartial_fixpoint");
        t += "end\n\n";
        t += &item("solution::b::h", "djinn/solution/b.rs", "def solution.b.h (x : Nat) : Result Nat := solution.b.g x -- solution.asm.backend in a comment");
        t += &item("top::compile", "src/top.rs", "def top.compile (x : Nat) : Result Nat := solution.asm.backend x");
        t += "end NS\n";
        let s = split(&t, "NS", "djinn/solution").unwrap();
        let names: Vec<&str> = s.parts.iter().map(|(n, _)| n.as_str()).collect();
        assert_eq!(names, ["Solution.Base", "Solution.Lin", "Solution.Asm", "Solution.Asm_Lin", "Solution.A", "Solution.B", "Src.Top_Asm_Lin"]);
        let get = |n: &str| &s.parts.iter().find(|p| p.0 == n).unwrap().1;
        // the pass's own functions do not import the pass it drives
        assert!(get("Solution.Asm").contains("public import NS.Code.Funs.Solution.Base\n"));
        assert!(!get("Solution.Asm").contains("Solution.Lin"));
        assert!(get("Solution.Asm_Lin").contains("public import NS.Code.Funs.Solution.Lin\n"));
        assert!(get("Solution.Asm_Lin").contains("def solution.asm.backend"));
        // the mutual block stays whole (in the file of its first declaration), the comment is no use
        assert!(get("Solution.A").contains("mutual\n") && get("Solution.A").contains("def solution.b.g"));
        assert_eq!(get("Solution.B").matches("public import NS.Code.Funs").count(), 1);
        assert!(get("Src.Top_Asm_Lin").contains("public import NS.Code.Funs.Solution.Asm_Lin\n"));
        // every part keeps Aeneas's header and namespace
        for (_, p) in &s.parts {
            assert!(p.contains("\nmodule\npublic import Aeneas\npublic import NS.Code.Types\n"));
            assert!(p.contains("@[expose] public section\nopen Aeneas\nnoncomputable section\n\nnamespace NS\n") && p.ends_with("end NS\n"));
        }
        // the umbrella imports every part; the declarations are those of the input, each once
        for n in &names {
            assert!(s.umbrella.contains(&format!("public import NS.Code.Funs.{n}\n")));
        }
        let all: String = s.parts.iter().map(|p| p.1.clone()).collect();
        for d in ["solution.base.id", "solution.lin.step", "solution.lin.run", "solution.asm.emit", "solution.asm.backend", "solution.a.f", "solution.b.g", "solution.b.h", "top.compile"] {
            assert_eq!(all.matches(&format!("def {d} ")).count(), 1, "{d}");
        }
    }

    #[test]
    fn files_calling_each_other() {
        let mut t = HEAD.to_string();
        t += &item("solution::a::f", "djinn/solution/a.rs", "def solution.a.f : Result Nat := ok 0");
        t += &item("solution::b::g", "djinn/solution/b.rs", "def solution.b.g : Result Nat := solution.a.f");
        t += &item("solution::a::h", "djinn/solution/a.rs", "def solution.a.h : Result Nat := do\n  let _ ← solution.b.g\n  solution.a.f");
        // (without it `h` would be a driver of `b`, and no cycle)
        t += &item("solution::a::k", "djinn/solution/a.rs", "def solution.a.k : Result Nat := solution.a.h");
        t += "end NS\n";
        let s = split(&t, "NS", "djinn/solution").unwrap();
        // files that call each other: grouping by reach keeps the parts acyclic
        let names: Vec<&str> = s.parts.iter().map(|(n, _)| n.as_str()).collect();
        assert_eq!(names, ["Solution.A", "Solution.B_A", "Solution.A_B"]);
    }

    #[test]
    fn refuses_what_it_cannot_read() {
        let t = format!("{HEAD}def solution.a.f : Nat := 0\nexample : True := trivial\nend NS\n");
        assert!(split(&t, "NS", "djinn/solution").is_err());
        assert!(split("module\n", "NS", "djinn/solution").is_err());
    }

    #[test]
    fn names() {
        assert_eq!(part_of_source("djinn/solution/front/elab_decl.rs", "djinn/solution").as_deref(), Some("Solution.Front.ElabDecl"));
        assert_eq!(part_of_source("djinn/solution/mod.rs", "djinn/solution").as_deref(), Some("Solution"));
        assert_eq!(part_of_source("src/mc/assemble.rs", "djinn/solution").as_deref(), Some("Src.Mc.Assemble"));
        assert_eq!(part_of_source("/abs/x.rs", "djinn/solution"), None);
        assert_eq!(part_of_rust_name("k::solution::base::{impl Clone for X}::clone"), "Solution.Base");
        assert_eq!(declared_name("@[reducible] noncomputable def a.b (x : Nat) : Nat := x").as_deref(), Some("a.b"));
        assert_eq!(declared_name("  let x := 1"), None);
    }

    #[test]
    fn only_lists() {
        assert_eq!(only_modules("Proofs.A, NS.Proofs.B  Proofs.C,,NS", "NS"), ["NS.Proofs.A", "NS.Proofs.B", "NS.Proofs.C", "NS"]);
        assert_eq!(only_modules("NSX.Y", "NS"), ["NS.NSX.Y"]);
        assert!(only_modules(" ", "NS").is_empty());
        let d = std::env::temp_dir().join(format!("djinn-funsplit-{}", std::process::id()));
        std::fs::create_dir_all(d.join("NS/Proofs")).unwrap();
        std::fs::write(d.join("NS/Proofs/A.lean"), "").unwrap();
        assert_eq!(missing_modules(&d, &only_modules("Proofs.A,Proofs.Typo", "NS")), ["NS.Proofs.Typo"]);
        let _ = std::fs::remove_dir_all(&d);
    }

    /// `FUNSPLIT_IN=…/Funs.lean FUNSPLIT_NS=NS FUNSPLIT_OUT=DIR cargo test -- --ignored real_file`:
    /// split a real model into DIR (a manual check)
    #[test]
    #[ignore]
    fn real_file() {
        let (Ok(i), Ok(ns), Ok(o)) = (std::env::var("FUNSPLIT_IN"), std::env::var("FUNSPLIT_NS"), std::env::var("FUNSPLIT_OUT")) else { return };
        let s = split(&fs::read_to_string(i).unwrap(), &ns, "djinn/solution").unwrap();
        let dir = Path::new(&o);
        for (m, t) in &s.parts {
            let f = dir.join("Funs").join(format!("{}.lean", m.replace('.', "/")));
            fs::create_dir_all(f.parent().unwrap()).unwrap();
            fs::write(&f, t).unwrap();
            println!("{m}\t{}", t.lines().count());
        }
        fs::write(dir.join("Funs.lean"), &s.umbrella).unwrap();
    }
}
