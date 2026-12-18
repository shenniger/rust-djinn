//! djinn-syntax: the specification language shared by the `djinn` macros
//! (which only parse and check) and `cargo-djinn` (which also lowers to Lean).

pub mod ambient_verus;
pub mod ast;
pub mod cfg;
pub mod check;
pub mod emit;
pub mod emit_rocq;
pub mod emit_verus;
pub mod lower;
pub mod lower_rocq;
pub mod lower_verus;
pub mod parse;
pub mod pre;
pub mod project;
pub mod sha256;
pub mod types;

pub use ast::*;
pub use cfg::Features;
pub use parse::{parse_block, parse_block_full, parse_block_items_with_features, parse_block_with_features, parse_decl, parse_decl_with_features, Block};
pub use project::DepSources;

use std::collections::{HashMap, HashSet};

/// Parse a Rust source file: every `djinn! { … }` block (and the older
/// `func!`/`rel!` forms), plus the `struct`, `enum` and literal `const`
/// items the specifications may mention.
pub fn parse_program(src: &str) -> Result<Program> {
    parse_program_with_features(src, &Features::new())
}

/// Like `parse_program`, filtering `#[cfg(..)]` / `#[cfg_attr(..)]` items,
/// enum variants, struct fields, declarations, match arms and statements under
/// the active Cargo feature set `features`.
pub fn parse_program_with_features(src: &str, features: &Features) -> Result<Program> {
    let file: syn::File = syn::parse_str(src).map_err(|e| Error::new(e.span(), format!("{e}")))?;
    let types = parse::collect_types_with_features(&file, features)?;
    let mut decls = Vec::new();
    let mut imports = HashMap::new();
    let mut macro_calls = false;
    for item in file.items {
        if let syn::Item::Macro(m) = item {
            if !cfg::attrs_enabled(&m.attrs, features, cfg::CfgScope::Item)? {
                continue;
            }
            let name = m.mac.path.segments.last().map(|s| s.ident.to_string()).unwrap_or_default();
            match name.as_str() {
                "djinn" => {
                    let b = parse_block_full(m.mac.tokens.clone(), features)?;
                    macro_calls |= !b.hoisted.is_empty();
                    decls.extend(b.decls);
                    imports.extend(b.imports);
                }
                "func" => {
                    if let Some(d) = parse_decl_with_features(Kind::Func, m.mac.tokens.clone(), features)? {
                        decls.push(d);
                    }
                }
                "rel" => {
                    if let Some(d) = parse_decl_with_features(Kind::Rel, m.mac.tokens.clone(), features)? {
                        decls.push(d);
                    }
                }
                // another macro at item level, one that may produce specification
                // (not `macro_rules!`, Djinn's `solution!`, std's `thread_local!`):
                // what it produces is seen in the expansion
                n if project::may_produce_spec(n) => macro_calls = true,
                _ => {}
            }
        }
    }
    macro_calls |= decls.iter().any(|d| !d.calls.is_empty());
    let mut origin = HashMap::new();
    for n in decls.iter().map(|d| &d.name).chain(types.enums.keys()).chain(types.structs.keys()).chain(types.consts.keys()).chain(types.ambient.keys()) {
        origin.insert(n.clone(), 0);
    }
    Ok(Program { decls, types, origin, items: Default::default(), imports, deps: Vec::new(), macro_calls })
}

const SEVERAL: &str = "it is defined in several specification files";

/// Parse several specification files into one program. Declarations,
/// types, constants and ambient functions share one namespace across the
/// files (every `fn` delegates to `crate::solution::<name>`); `origin` and
/// `Decl::file` record which file each comes from, `Error::file` where an
/// error is.
pub fn parse_sources(srcs: &[String]) -> Result<Program> {
    parse_sources_with_features(srcs, &Features::new())
}

/// Like `parse_sources`, evaluating `#[cfg(..)]` / `#[cfg_attr(..)]` under `features`.
pub fn parse_sources_with_features(srcs: &[String], features: &Features) -> Result<Program> {
    let mut all = Program { decls: Vec::new(), types: Default::default(), origin: HashMap::new(), items: Default::default(), imports: HashMap::new(), deps: Vec::new(), macro_calls: false };
    for (i, src) in srcs.iter().enumerate() {
        let p = parse_program_with_features(src, features).map_err(|e| e.in_file(i))?;
        all.macro_calls |= p.macro_calls;
        let (types, decls) = (p.types, p.decls);
        let mut claim = |n: &str, span: proc_macro2::Span| -> Result<()> {
            match all.origin.insert(n.to_string(), i) {
                Some(j) if j != i => Err(Error::new(span, format!("`{n}` is also defined in another specification file; the specification's names are shared across the crate")).in_file(i)),
                _ => Ok(()),
            }
        };
        for d in &decls {
            claim(&d.name, d.name_span)?;
        }
        for n in types.enums.keys().chain(types.structs.keys()).chain(types.consts.keys()) {
            claim(n, proc_macro2::Span::call_site())?;
        }
        // an ordinary function of the same name in two files is fine for
        // Rust; a constraint just cannot call it by that name
        for (n, a) in types.ambient {
            if all.types.ambient.remove(&n).is_some() || all.types.ambient_errors.get(&n).is_some_and(|r| r == SEVERAL) {
                all.types.ambient_errors.insert(n, SEVERAL.into());
            } else {
                all.origin.insert(n.clone(), i);
                all.types.ambient.insert(n, a);
            }
        }
        all.decls.extend(decls.into_iter().map(|mut d| {
            d.file = i;
            d
        }));
        all.types.enums.extend(types.enums);
        all.types.structs.extend(types.structs);
        all.types.consts.extend(types.consts);
        all.types.structural.extend(types.structural);
        all.types.ghost.extend(types.ghost);
        for (n, r) in types.ambient_errors {
            all.types.ambient_errors.entry(n).or_insert(r);
        }
        all.imports.extend(p.imports);
    }
    Ok(all)
}

/// Parse a crate's specification together with its Djinn dependencies'
/// (MODULES.md). A dependency's declarations join the program under
/// qualified names (`ukanren::appendo`), with `Decl::krate` set and their
/// own calls qualified; the crate's `use dep::name;` imports and `dep::name`
/// calls are resolved against them; only the dependency declarations the
/// crate's own declarations reach (transitively) are kept. Types, constants
/// and ambient functions of a dependency join the one namespace unqualified.
pub fn parse_crate_with_features(srcs: &[String], features: &Features, deps: &[DepSources]) -> Result<Program> {
    parse_crate_opts(srcs, features, deps, true)
}

/// `parse_crate_with_features` with every declaration of the dependencies
/// kept (`prune = false`): for the report and the build gate, which read the
/// source files and so may not see every call (a macro's expansion, say),
/// and which must find the entries the report names.
pub fn parse_crate_opts(srcs: &[String], features: &Features, deps: &[DepSources], prune: bool) -> Result<Program> {
    let mut root = parse_sources_with_features(srcs, features)?;
    root.deps = deps.iter().map(|d| d.name.clone()).collect();
    let own: HashSet<String> = root.decls.iter().map(|d| d.name.clone()).collect();
    for dep in deps {
        let sub = parse_crate_opts(&dep.texts, &dep.features, &dep.deps, prune).map_err(|e| Error::new(e.span, format!("in the Djinn dependency `{}`: {}", dep.name, e.msg)))?;
        // a dependency whose own files call macros: its sources are not the
        // whole of it (`cargo djinn` hands in its expansion instead)
        root.macro_calls |= sub.macro_calls;
        let local: HashSet<String> = sub.decls.iter().filter(|d| d.krate.is_none()).map(|d| d.name.clone()).collect();
        for mut d in sub.decls {
            if d.krate.is_none() {
                d.module = dep.modules.get(d.file).cloned().flatten();
                d.krate = Some(dep.name.clone());
                d.name = format!("{}::{}", dep.name, d.name);
                let k = dep.name.clone();
                d.rename_calls(&|g| (!g.contains("::") && local.contains(g)).then(|| format!("{k}::{g}")));
            }
            d.file = usize::MAX;
            if root.decls.iter().any(|x| x.name == d.name) {
                continue; // reached through two dependencies: the same crate
            }
            root.origin.insert(d.name.clone(), usize::MAX);
            root.decls.push(d);
        }
        // the dependency's types, constants and ambient functions
        let clash = |n: &str| Error::new(proc_macro2::Span::call_site(), format!("`{n}` is defined both in this crate's specification and in the Djinn dependency `{}`", dep.name));
        for (n, e) in sub.types.enums {
            if root.types.enums.contains_key(&n) {
                if own.contains(&n) || root.origin.get(&n) != Some(&usize::MAX) {
                    return Err(clash(&n));
                }
                continue;
            }
            root.origin.insert(n.clone(), usize::MAX);
            root.types.enums.insert(n, e);
        }
        for (n, e) in sub.types.structs {
            if root.types.structs.contains_key(&n) {
                if root.origin.get(&n) != Some(&usize::MAX) {
                    return Err(clash(&n));
                }
                continue;
            }
            root.origin.insert(n.clone(), usize::MAX);
            root.types.structs.insert(n, e);
        }
        for (n, e) in sub.types.consts {
            if root.types.consts.contains_key(&n) {
                if root.origin.get(&n) != Some(&usize::MAX) {
                    return Err(clash(&n));
                }
                continue;
            }
            root.origin.insert(n.clone(), usize::MAX);
            root.types.consts.insert(n, e);
        }
        for (n, a) in sub.types.ambient {
            if root.types.ambient.contains_key(&n) {
                if root.origin.get(&n) != Some(&usize::MAX) {
                    return Err(clash(&n));
                }
                continue;
            }
            root.origin.insert(n.clone(), usize::MAX);
            root.types.ambient.insert(n, a);
        }
        root.types.structural.extend(sub.types.structural);
        root.types.ghost.extend(sub.types.ghost);
    }
    // the imports: `use dep::name;` and `use dep::*;`
    let all: HashSet<String> = root.decls.iter().map(|d| d.name.clone()).collect();
    let mut aliases: HashMap<String, String> = HashMap::new();
    let imports: Vec<(String, String)> = root.imports.iter().map(|(a, b)| (a.clone(), b.clone())).collect();
    for (local, q) in imports {
        let dep = q.split("::").next().unwrap_or_default().to_string();
        if !root.deps.contains(&dep) {
            return Err(Error::new(proc_macro2::Span::call_site(), format!("`use {q}`: `{dep}` is not a Djinn dependency of this crate (a dependency in Cargo.toml whose manifest has `[package.metadata.djinn]`, named in a specification file)")));
        }
        if q.ends_with("::*") {
            for d in root.decls.iter().filter(|d| d.krate.as_deref() == Some(dep.as_str())) {
                let short = d.name[dep.len() + 2..].to_string();
                if !own.contains(&short) {
                    aliases.entry(short).or_insert(d.name.clone());
                }
            }
            continue;
        }
        if !all.contains(&q) {
            return Err(Error::new(proc_macro2::Span::call_site(), format!("`use {q}`: `{dep}` declares no `{}`", &q[dep.len() + 2..])));
        }
        if own.contains(&local) {
            return Err(Error::new(proc_macro2::Span::call_site(), format!("`use {q} as {local}` clashes with this crate's own `{local}`")));
        }
        if let Some(prev) = aliases.insert(local.clone(), q.clone()) {
            if prev != q {
                return Err(Error::new(proc_macro2::Span::call_site(), format!("`{local}` is imported twice, as `{prev}` and as `{q}`")));
            }
        }
    }
    root.imports = aliases.clone();
    let direct = root.deps.clone();
    for d in root.decls.iter_mut().filter(|d| d.krate.is_none()) {
        let mut bad: Option<String> = None;
        d.rename_calls(&|g| {
            if let Some(q) = aliases.get(g) {
                return Some(q.clone());
            }
            if let Some(dep) = g.split("::").next().filter(|_| g.contains("::")) {
                if !direct.contains(&dep.to_string()) {
                    // reported below, with the declaration's span
                    let _ = &bad;
                }
            }
            None
        });
        for g in d.callees() {
            if let Some((dep, short)) = g.split_once("::") {
                if !direct.contains(&dep.to_string()) {
                    bad = Some(format!("`{g}`: `{dep}` is not a Djinn dependency of this crate"));
                } else if !all.contains(&g) {
                    bad = Some(format!("`{g}`: `{dep}` declares no `{short}`"));
                }
            }
        }
        if let Some(m) = bad {
            return Err(Error::new(d.name_span, m).in_file(d.file));
        }
    }
    // keep of the dependencies only what the crate reaches
    if !prune {
        return Ok(root);
    }
    let mut keep: HashSet<String> = root.decls.iter().filter(|d| d.krate.is_none()).map(|d| d.name.clone()).collect();
    let mentions: HashMap<String, Vec<String>> = root.decls.iter().map(|d| (d.name.clone(), decl_mentions(d))).collect();
    let mut todo: Vec<String> = keep.iter().cloned().collect();
    while let Some(n) = todo.pop() {
        for m in mentions.get(&n).into_iter().flatten() {
            if keep.insert(m.clone()) {
                todo.push(m.clone());
            }
        }
    }
    root.decls.retain(|d| keep.contains(&d.name));
    root.origin.retain(|n, i| *i != usize::MAX || keep.contains(n) || !all.contains(n));
    Ok(root)
}

/// Every declaration a declaration mentions: its calls, and `range(f)` /
/// `domain(f)`.
pub fn decl_mentions(d: &Decl) -> Vec<String> {
    let mut d = d.clone();
    let out = std::cell::RefCell::new(Vec::new());
    d.rename_calls(&|g| {
        out.borrow_mut().push(g.to_string());
        None
    });
    let mut v = out.into_inner();
    v.sort();
    v.dedup();
    v
}

/// The declarations in dependency order: every callee before its callers,
/// otherwise as in the source (so a program already in that order keeps it).
/// Within a cycle of mutual recursion the source order stands.
pub fn dependency_order(decls: &[Decl]) -> Vec<&Decl> {
    let index: HashMap<&str, usize> = decls.iter().enumerate().map(|(i, d)| (d.name.as_str(), i)).collect();
    fn visit<'a>(i: usize, decls: &'a [Decl], index: &HashMap<&str, usize>, state: &mut Vec<u8>, out: &mut Vec<&'a Decl>) {
        if state[i] != 0 {
            return;
        }
        state[i] = 1;
        for c in decls[i].callees() {
            if let Some(&j) = index.get(c.as_str()) {
                visit(j, decls, index, state, out);
            }
        }
        state[i] = 2;
        out.push(&decls[i]);
    }
    let mut state = vec![0u8; decls.len()];
    let mut out = Vec::with_capacity(decls.len());
    for i in 0..decls.len() {
        visit(i, decls, &index, &mut state, &mut out);
    }
    out
}

/// The declarations of a source file (see `parse_program`).
pub fn parse_file(src: &str) -> Result<Vec<Decl>> {
    parse_program(src).map(|p| p.decls)
}

/// Like `parse_file`, evaluating `#[cfg(..)]` / `#[cfg_attr(..)]` under `features`.
pub fn parse_file_with_features(src: &str, features: &Features) -> Result<Vec<Decl>> {
    parse_program_with_features(src, features).map(|p| p.decls)
}

/// Lower a whole program.
pub fn lower_program(prog: &Program) -> Result<Vec<lower::Lowered>> {
    lower_program_named(prog, &types::TypeNames::new())
}

/// Lower a whole program, naming user types by their Lean names.
pub fn lower_program_named(prog: &Program, names: &types::TypeNames) -> Result<Vec<lower::Lowered>> {
    if let Some(d) = prog.decls.iter().find(|d| d.rocq.is_some()) {
        return Err(Error::new(d.name_span, format!("`{}` is a `#[rocq(..)]` rel, whose meaning is a Rocq term: only the Rocq backend can use it (`--backend rocq`), not Lean", d.name)).in_file(d.file));
    }
    let mut infos = HashMap::new();
    for d in &prog.decls {
        if infos.insert(d.name.clone(), lower::decl_info(d)).is_some() {
            return Err(Error::new(d.name_span, format!("duplicate declaration `{}`", d.name)).in_file(d.file));
        }
    }
    // callees first: a weakly specified callee's choices, known once it is
    // lowered, are lifted into its callers; and `Spec.lean` defines each
    // relation before its users
    // `#[inductive]` rels: each group of mutual recursion becomes one
    // `mutual` block of `inductive_fixpoint` definitions (`emit::spec_lean`)
    let groups = lower::recursion_groups(&prog.decls);
    let mut out = Vec::with_capacity(prog.decls.len());
    for d in dependency_order(&prog.decls) {
        let mut l = lower::lower_with(d, &infos, &prog.types, names).map_err(|e| e.in_file(d.file))?;
        if d.inductive {
            let g = groups.get(&d.name).cloned().unwrap_or_else(|| vec![d.name.clone()]);
            if let Some(m) = g.iter().find(|m| prog.decls.iter().any(|e| &e.name == *m && !e.inductive)) {
                return Err(Error::new(d.name_span, format!("`{}` is `#[inductive]` and recursive with `{m}`, which is not: mark the whole group `#[inductive]`", d.name)).in_file(d.file));
            }
            if !l.choices.is_empty() || d.weakly_specified {
                return Err(Error::new(d.name_span, format!("`{}` is `#[inductive]` and weakly specified: not supported", d.name)).in_file(d.file));
            }
            l.rec_group = g;
        }
        if let Some(i) = infos.get_mut(&d.name) {
            i.choices = l.choices.clone();
        }
        out.push(l);
    }
    lower::resolve_assumptions(prog, &mut out, names)?;
    Ok(out)
}

#[cfg(test)]
mod dep_tests {
    use crate::project::DepSources;

    fn dep() -> DepSources {
        let src = "use djinn::djinn;\ndjinn! {\n    pub rel membero(l: &[i64]) -> x: i64 { x in l; }\n    pub rel all(x: i64) -> xs: Vec<i64> { x in xs; xs.windows(2).all(|w| w[0] < w[1]); }\n    pub rel appendo(l: &[i64], s: &[i64]) -> out: Vec<i64> { out.len() == l.len() + s.len(); out[..l.len()] == l; out[l.len()..] == s; }\n    pub fn append(l: &[i64], s: &[i64]) -> out: Vec<i64> { appendo(l, s) == out; }\n    pub fn unused(l: &[i64]) -> n: usize { n == l.len(); }\n}\n";
        DepSources { name: "ukanren".into(), texts: vec![src.to_string()], modules: vec![Some("spec".into())], features: Default::default(), deps: vec![] }
    }

    #[test]
    fn imports_qualify_and_prune() {
        let src = "use djinn::djinn;\ndjinn! {\n    use ukanren::{membero, all};\n    pub fn positives(l: &[i64]) -> r: Vec<i64> { for y in r { membero(l) == y; y > 0; } for x in l { x > 0 => all(x) == r; } }\n    pub fn concat(l: &[i64], s: &[i64]) -> out: Vec<i64> { ukanren::append(l, s) == out; }\n}\n";
        let p = crate::parse_crate_with_features(&[src.to_string()], &Default::default(), &[dep()]).unwrap();
        let mut names: Vec<&str> = p.decls.iter().map(|d| d.name.as_str()).collect();
        names.sort();
        assert_eq!(names, vec!["concat", "positives", "ukanren::all", "ukanren::append", "ukanren::appendo", "ukanren::membero"]);
        let pos = p.decls.iter().find(|d| d.name == "positives").unwrap();
        assert_eq!(pos.callees(), vec!["ukanren::membero", "ukanren::all"]);
        let app = p.decls.iter().find(|d| d.name == "ukanren::append").unwrap();
        assert_eq!(app.callees(), vec!["ukanren::appendo"]);
        assert_eq!(app.krate.as_deref(), Some("ukanren"));
        assert_eq!(app.module.as_deref(), Some("spec"));
        let entries = crate::project::index_program(&p);
        let concat = entries.iter().find(|e| e.name == "concat").unwrap();
        assert_eq!(concat.uses, vec!["ukanren::append"]);
        let lowered = crate::lower_program(&p).unwrap();
        let l = lowered.iter().find(|l| l.name == "ukanren.append").unwrap();
        assert_eq!(l.dep.as_deref(), Some("ukanren"));
        assert!(l.spec.iter().any(|s| s.contains("ukanren.appendo_spec")), "{:?}", l.spec);
    }

    #[test]
    fn unknown_dependency_and_name_are_errors() {
        let bad_dep = "use djinn::djinn;\ndjinn! {\n    pub fn f(l: &[i64]) -> n: i64 { other::membero(l) == n; }\n}\n";
        let e = crate::parse_crate_with_features(&[bad_dep.to_string()], &Default::default(), &[dep()]).unwrap_err();
        assert!(e.msg.contains("not a Djinn dependency"), "{}", e.msg);
        let bad_name = "use djinn::djinn;\ndjinn! {\n    use ukanren::nothing;\n    pub fn f(l: &[i64]) -> n: i64 { n == 0; }\n}\n";
        let e = crate::parse_crate_with_features(&[bad_name.to_string()], &Default::default(), &[dep()]).unwrap_err();
        assert!(e.msg.contains("declares no `nothing`"), "{}", e.msg);
        let glob = "use djinn::djinn;\ndjinn! {\n    use ukanren::*;\n    pub fn f(l: &[i64]) -> n: i64 { membero(l) == n; }\n}\n";
        let p = crate::parse_crate_with_features(&[glob.to_string()], &Default::default(), &[dep()]).unwrap();
        assert_eq!(p.decls.len(), 2);
    }

    #[test]
    fn block_use_items_parse() {
        let src = "use djinn::djinn;\ndjinn! {\n    use ukanren::{membero, all};\n    pub fn f(l: &[i64]) -> r: Vec<i64> { for y in r { membero(l) == y; } }\n}\n";
        let p = crate::parse_program(src).unwrap();
        assert_eq!(p.decls.len(), 1);
        assert_eq!(p.imports.get("membero").map(|s| s.as_str()), Some("ukanren::membero"));
    }
}
