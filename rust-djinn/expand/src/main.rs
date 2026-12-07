//! `djinn-expand`: rustc as a library, stopped after macro expansion.
//!
//! The specification of a crate is what its `djinn!` invocations see when
//! rustc expands the crate — typed into a source file or produced by another
//! macro. `djinn!` leaves each declaration behind as the transcriber of an
//! inert `macro_rules!` (`__djinn_decl_<name>_<hash>`; see `macros::trace`),
//! and this driver reads those definitions back from the expanded AST, with
//! every token's position, together with the crate's `struct`, `enum`,
//! `const` and `fn` items and their module paths, and writes a snapshot
//! that `cargo djinn` consumes instead of parsing source files.
//!
//! It runs as cargo's `RUSTC_WORKSPACE_WRAPPER`: for every crate but the one
//! selected (`CARGO_PRIMARY_PACKAGE`) it execs the real rustc, so that
//! dependencies and proc-macro crates build as usual; for that crate it is
//! the compiler, up to the end of expansion. The snapshot goes to the file
//! `DJINN_EXPAND_OUT` names (as JSON); without that variable the wrapper is
//! a plain pass-through.
//!
//! Extraction only: nothing here parses a constraint. Everything that
//! understands Djinn stays on stable in `djinn-syntax`; this crate is the few
//! hundred lines that depend on rustc's internal API.
#![feature(rustc_private)]

extern crate rustc_ast;
extern crate rustc_ast_pretty;
extern crate rustc_driver;
extern crate rustc_hir;
extern crate rustc_interface;
extern crate rustc_middle;
extern crate rustc_session;
extern crate rustc_span;

use rustc_ast::ast::{self, ItemKind, ModKind};
use rustc_ast::token::Delimiter;
use rustc_ast::tokenstream::{TokenStream, TokenTree};
use rustc_ast_pretty::pprust;
use rustc_driver::{Callbacks, Compilation};
use rustc_hir::def_id::LOCAL_CRATE;
use rustc_interface::interface::Compiler;
use rustc_middle::ty::TyCtxt;
use rustc_span::hygiene::{ExpnKind, MacroKind};
use rustc_span::source_map::SourceMap;
use rustc_span::{FileName, Span, SyntaxContext};
use serde::Serialize;
use std::path::{Path, PathBuf};
use std::process::{Command, exit};
use std::{env, fs};

/// A source position: file (index into `Snapshot::files`; `usize::MAX`
/// when the file is not local), 1-based line, 1-based column in characters.
#[derive(Serialize, Clone, Copy)]
struct Pos(usize, usize, usize);

/// A trace left by `djinn!` (`decl`), `djinn::stmts!` (`stmts`) or
/// `djinn::expr!` (`expr`): the tokens of a declaration, a statement list or
/// an expression, one space between tokens (`project::canonical`'s form,
/// except that an operator such as `->` is one token, as rustc lexes it, so
/// that the text parses again), with one position per token.
#[derive(Serialize)]
struct Trace {
    kind: String,
    /// The declaration's name (`decl` only; empty otherwise).
    name: String,
    /// `a::b` for `crate::a::b`; empty at the crate root.
    module: String,
    /// The user-visible call that produced it: the `djinn!` invocation of a
    /// handwritten block, the outermost macro call otherwise.
    call: Pos,
    /// Did a macro produce the `djinn!` block (so that the tokens may have no
    /// source text of their own)?
    generated: bool,
    /// One entry per token unit (`cargo djinn` joins them with spaces).
    tokens: Vec<String>,
    positions: Vec<Pos>,
    /// Per token, its hygiene: 0 for a token of the user's source (or a
    /// proc macro's call site), else the `macro_rules!` expansion that wrote
    /// it. Two equal identifiers with different marks are different names to
    /// rustc; `cargo djinn` renames a binder a macro introduced apart from
    /// the user's names (see `expand::hygiene`).
    hygiene: Vec<u32>,
}

/// A `struct`, `enum`, `const` or `fn` item of the crate, as rustc
/// pretty-prints it after expansion. `#[derive]` is gone from an expanded
/// item (its output is the `impl`s that follow it), so the derived traits
/// are listed again.
#[derive(Serialize)]
struct Item {
    kind: String,
    name: String,
    module: String,
    /// Where the item is: for one a macro produced, the user's call of the
    /// outermost macro.
    pos: Pos,
    generated: bool,
    text: String,
    derives: Vec<String>,
}

#[derive(Serialize)]
struct Snapshot {
    #[serde(rename = "crate")]
    crate_name: String,
    /// Source files, relative to the crate directory where possible.
    files: Vec<String>,
    traces: Vec<Trace>,
    items: Vec<Item>,
}

struct Walk<'a> {
    sm: &'a SourceMap,
    crate_dir: PathBuf,
    /// rustc's working directory, which cargo sets to the workspace root:
    /// what a relative source path is relative to.
    cwd: PathBuf,
    snap: Snapshot,
    module: Vec<String>,
    marks: std::collections::HashMap<SyntaxContext, u32>,
}

impl<'a> Walk<'a> {
    fn file_index(&mut self, name: &FileName) -> usize {
        let path = match name {
            FileName::Real(r) => match r.local_path() {
                // cargo hands rustc a path package's sources relative to the
                // workspace root, its working directory (`crates/foo/src/lib.rs`
                // for a member in a subdirectory; `src/lib.rs` when the crate is
                // the root): resolve the path before taking the crate directory
                // off, so that the snapshot's files are crate-relative either way
                Some(p) => {
                    let abs = if p.is_absolute() { p.to_path_buf() } else { self.cwd.join(p) };
                    normalize(abs.strip_prefix(&self.crate_dir).unwrap_or(&abs))
                }
                None => return usize::MAX,
            },
            _ => return usize::MAX,
        };
        if let Some(i) = self.snap.files.iter().position(|f| *f == path) {
            return i;
        }
        self.snap.files.push(path);
        self.snap.files.len() - 1
    }

    /// The position of a span's start: in the local file it points into —
    /// a token passed through a `macro_rules!` keeps its place, one made by
    /// a proc macro carries its call site — else at the nearest call site
    /// that is local (a token from a dependency's macro).
    fn pos(&mut self, span: Span) -> Pos {
        let mut sp = span;
        loop {
            let loc = self.sm.lookup_char_pos(sp.lo());
            let i = self.file_index(&loc.file.name);
            if i != usize::MAX || !sp.from_expansion() {
                return Pos(i, loc.line, loc.col.0 + 1);
            }
            let outer = sp.ctxt().outer_expn_data().call_site;
            if outer == sp {
                return Pos(i, loc.line, loc.col.0 + 1);
            }
            sp = outer;
        }
    }

    /// The outermost call site of an expanded span: where the user wrote
    /// the macro call that, through any number of expansions, produced it.
    fn call_site(&self, span: Span) -> Span {
        let mut sp = span;
        while sp.from_expansion() {
            let outer = sp.ctxt().outer_expn_data().call_site;
            if outer == sp {
                break;
            }
            sp = outer;
        }
        sp
    }

    /// The hygiene mark of a span (see `Trace::hygiene`): 0 for the root
    /// context, else a number per `macro_rules!` context.
    fn mark(&mut self, span: Span) -> u32 {
        let c = span.ctxt().normalize_to_macro_rules();
        if c == SyntaxContext::root() {
            return 0;
        }
        let n = self.marks.len() as u32 + 1;
        *self.marks.entry(c).or_insert(n)
    }

    fn module_path(&self) -> String {
        self.module.join("::")
    }

    fn walk(&mut self, items: &[Box<ast::Item>]) {
        for item in items {
            // what an entry point itself expands to (the delegation stubs,
            // the gate's trackers) is not specification
            if env::var_os("DJINN_EXPAND_DEBUG").is_some() {
                let d = item.span.ctxt().outer_expn_data();
                eprintln!("djinn-expand: item {:?} expn {:?} call_site_from_expansion={}", item.kind.ident().map(|i| i.to_string()), d.kind, d.call_site.from_expansion());
            }
            // — recognised by what they are, not by their spans, which a
            // stub inherits from the user's tokens: an unnamed `const _`
            // tracker, or a stub, whose doc comment the macro writes
            let stub = item.attrs.iter().filter_map(|a| a.doc_str()).any(|d| d.as_str().starts_with("djinn fn `"));
            if stub || item.kind.ident().is_some_and(|i| i.name == rustc_span::kw::Underscore) {
                continue;
            }
            match &item.kind {
                ItemKind::Mod(_, ident, ModKind::Loaded(inner, ..)) => {
                    self.module.push(ident.to_string());
                    self.walk(inner);
                    self.module.pop();
                }
                ItemKind::MacroDef(ident, def) => {
                    let name = ident.to_string();
                    let Some(rest) = name.strip_prefix("__djinn_") else { continue };
                    let (kind, decl) = match rest.split_once('_') {
                        Some(("decl", rest)) => ("decl", rest.rsplit_once('_').map(|(n, _)| n.to_string()).unwrap_or_default()),
                        Some(("stmts", _)) => ("stmts", String::new()),
                        Some(("expr", _)) => ("expr", String::new()),
                        _ => continue,
                    };
                    let Some(body) = transcriber(&def.body.tokens) else { continue };
                    let mut text = Vec::new();
                    let mut positions = Vec::new();
                    let mut hygiene = Vec::new();
                    self.canon(&body, &mut text, &mut positions, &mut hygiene);
                    // the trace's own tokens come from the entry point's
                    // expansion; its call site is the entry point's
                    // invocation, which a macro produced iff the block is
                    // generated
                    let entry = item.span.ctxt().outer_expn_data().call_site;
                    let call = self.call_site(item.span);
                    let call = self.pos(call);
                    self.snap.traces.push(Trace {
                        kind: kind.into(),
                        name: decl,
                        module: self.module_path(),
                        call,
                        generated: entry.from_expansion(),
                        tokens: text,
                        positions,
                        hygiene,
                    });
                }
                ItemKind::Struct(ident, ..) | ItemKind::Enum(ident, ..) => {
                    let kind = if matches!(item.kind, ItemKind::Struct(..)) { "struct" } else { "enum" };
                    self.record_item(kind, ident.to_string(), item);
                }
                ItemKind::Const(c) => self.record_item("const", c.ident.to_string(), item),
                ItemKind::Fn(f) => self.record_item("fn", f.ident.to_string(), item),
                ItemKind::Impl(_) => {
                    // the output of a `#[derive]` follows the item it was on
                    let data = item.span.ctxt().outer_expn_data();
                    if let ExpnKind::Macro(MacroKind::Derive, name) = data.kind {
                        let module = self.module_path();
                        if let Some(last) = self.snap.items.iter_mut().rev().find(|i| i.module == module && (i.kind == "struct" || i.kind == "enum")) {
                            let name = name.to_string();
                            if !last.derives.contains(&name) {
                                last.derives.push(name);
                            }
                        }
                    }
                }
                _ => {}
            }
        }
    }

    fn record_item(&mut self, kind: &str, name: String, item: &ast::Item) {
        let call = self.call_site(item.span);
        let pos = self.pos(call);
        self.snap.items.push(Item {
            kind: kind.into(),
            name,
            module: self.module_path(),
            pos,
            generated: item.span.from_expansion(),
            text: pprust::item_to_string(item),
            derives: Vec::new(),
        });
    }

    /// Canonical text of a token stream (see `djinn_syntax::project::canonical`),
    /// one entry per token, with the position and the hygiene of each.
    fn canon(&mut self, ts: &TokenStream, out: &mut Vec<String>, pos: &mut Vec<Pos>, hyg: &mut Vec<u32>) {
        for tt in ts.iter() {
            match tt {
                // one unit per rustc token: a multi-character operator (`->`,
                // `<=`) stays whole, so that the text parses again on the
                // other side, where it is one joint run of punctuation
                TokenTree::Token(tok, _) => {
                    out.push(pprust::token_to_string(tok).into_owned());
                    pos.push(self.pos(tok.span));
                    let h = self.mark(tok.span);
                    hyg.push(h);
                }
                TokenTree::Delimited(dspan, _, delim, inner) => {
                    let (o, c) = match delim {
                        Delimiter::Parenthesis => ("(", ")"),
                        Delimiter::Brace => ("{", "}"),
                        Delimiter::Bracket => ("[", "]"),
                        // a macro_rules fragment's invisible group: its contents
                        Delimiter::Invisible(_) => {
                            self.canon(inner, out, pos, hyg);
                            continue;
                        }
                    };
                    let open = self.pos(dspan.open);
                    let h = self.mark(dspan.open);
                    if inner.is_empty() {
                        out.push(format!("{o}{c}"));
                        pos.push(open);
                        hyg.push(h);
                        continue;
                    }
                    out.push(o.into());
                    pos.push(open);
                    hyg.push(h);
                    self.canon(inner, out, pos, hyg);
                    out.push(c.into());
                    pos.push(self.pos(dspan.close));
                    hyg.push(h);
                }
            }
        }
    }
}

/// Every value of `--crate-type` (also `--crate-type=…`, and comma lists).
fn crate_types(args: &[String]) -> Vec<String> {
    let mut out = Vec::new();
    for (i, a) in args.iter().enumerate() {
        let v = match a.strip_prefix("--crate-type=") {
            Some(v) => Some(v.to_string()),
            None if a == "--crate-type" => args.get(i + 1).cloned(),
            None => None,
        };
        if let Some(v) = v {
            out.extend(v.split(',').map(|t| t.trim().to_string()));
        }
    }
    out
}

/// A path without `.` and `..` components (`src/../djinn/solution/mod.rs`,
/// as a `#[path]` module is named, is `djinn/solution/mod.rs`).
fn normalize(p: &Path) -> String {
    let mut parts: Vec<String> = Vec::new();
    for c in p.components() {
        match c {
            std::path::Component::CurDir => {}
            std::path::Component::ParentDir if parts.last().is_some_and(|l| l != "..") => {
                parts.pop();
            }
            other => parts.push(other.as_os_str().to_string_lossy().into_owned()),
        }
    }
    parts.join("/")
}

/// The transcriber of `() => { … }`: the brace group after the arrow.
fn transcriber(body: &TokenStream) -> Option<TokenStream> {
    let mut seen_arrow = false;
    for tt in body.iter() {
        match tt {
            TokenTree::Token(tok, _) if tok.kind == rustc_ast::token::TokenKind::FatArrow => seen_arrow = true,
            TokenTree::Delimited(_, _, Delimiter::Brace, inner) if seen_arrow => return Some(inner.clone()),
            _ => {}
        }
    }
    None
}

struct Expand {
    out: PathBuf,
    crate_dir: PathBuf,
}

impl Callbacks for Expand {
    fn after_expansion<'tcx>(&mut self, _compiler: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        let (_, krate) = tcx.resolver_for_lowering();
        let krate = krate.borrow();
        let mut w = Walk {
            sm: tcx.sess.source_map(),
            crate_dir: self.crate_dir.clone(),
            cwd: env::current_dir().unwrap_or_default(),
            snap: Snapshot { crate_name: tcx.crate_name(LOCAL_CRATE).to_string(), files: Vec::new(), traces: Vec::new(), items: Vec::new() },
            module: Vec::new(),
            marks: Default::default(),
        };
        w.walk(&krate.items);
        let json = serde_json::to_string(&w.snap).expect("snapshot");
        let tmp = self.out.with_extension("json.tmp");
        if let Err(e) = fs::write(&tmp, json).and_then(|_| fs::rename(&tmp, &self.out)) {
            eprintln!("djinn-expand: cannot write {}: {e}", self.out.display());
            exit(1);
        }
        Compilation::Stop
    }
}

fn main() -> std::process::ExitCode {
    // as a wrapper: `djinn-expand <rustc> <args…>`
    let args: Vec<String> = env::args().collect();
    // `--toolchain`: the channel this driver is built on, for `cargo djinn`
    // to run cargo under
    if args.get(1).is_some_and(|a| a == "--toolchain") {
        let pinned = include_str!("../rust-toolchain.toml");
        let channel = pinned.lines().find_map(|l| l.trim().strip_prefix("channel")).and_then(|r| r.split('"').nth(1)).unwrap_or("nightly");
        println!("{channel}");
        return std::process::ExitCode::SUCCESS;
    }
    let is_wrapper = args.get(1).is_some_and(|a| Path::new(a).file_stem().is_some_and(|s| s == "rustc"));
    let out = env::var_os("DJINN_EXPAND_OUT").map(PathBuf::from);
    let primary = env::var_os("CARGO_PRIMARY_PACKAGE").is_some();
    if !is_wrapper {
        eprintln!("djinn-expand is cargo's RUSTC_WORKSPACE_WRAPPER: `cargo djinn expand` runs it; do not call it directly");
        exit(2);
    }
    // the selected package's library target: not its build script or a
    // binary, which cargo also compiles as the primary package. A library
    // may have several crate types (`crate-type = ["cdylib", "rlib"]`), one
    // `--crate-type` each: any library type will do
    let lib = crate_types(&args).iter().any(|t| matches!(t.as_str(), "lib" | "rlib" | "dylib" | "cdylib" | "staticlib"));
    let (Some(out), true, true) = (out, primary, lib) else {
        // every other crate: the real compiler
        let status = Command::new(&args[1]).args(&args[2..]).status().unwrap_or_else(|e| {
            eprintln!("djinn-expand: cannot run {}: {e}", args[1]);
            exit(1)
        });
        exit(status.code().unwrap_or(1));
    };
    // the features `cargo djinn` expands the selected package under, for the
    // macros' `#[cfg]` (its build script's `DJINN_ACTIVE_FEATURES`, which
    // cargo passes to this crate alone, takes precedence as before); only
    // here, so that no dependency sees this crate's features as its own
    if env::var_os("DJINN_ACTIVE_FEATURES").is_none() {
        if let Some(f) = env::var_os("DJINN_EXPAND_FEATURES") {
            env::set_var("DJINN_ACTIVE_FEATURES", f);
        }
    }
    let crate_dir = env::var_os("CARGO_MANIFEST_DIR").map(PathBuf::from).unwrap_or_default();
    let mut cb = Expand { out, crate_dir };
    // rustc's argv: the compiler path, then its arguments
    let rustc_args: Vec<String> = args[1..].to_vec();
    // rustc's own verdict: an expansion error (a macro that does not match,
    // a `compile_error!`) ends the compilation before `after_expansion`
    rustc_driver::catch_with_exit_code(|| rustc_driver::run_compiler(&rustc_args, &mut cb))
}
