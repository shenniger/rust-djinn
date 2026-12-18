//! The mirror: Rust types generated from inductive types of a Rocq library,
//! with the trusted conversions from their Aeneas models back to the Rocq
//! values (`Mirror.v`). It is how a specification refers to a library's
//! definitions (CompCert's C syntax, say) without copying them: a
//! `#[rocq("term")]` rel receives the converted values.
//!
//! Nothing is written by hand. `cargo djinn` asks Rocq itself
//! (`rocq/MirrorDump.v`, an Ltac2 program) for the constructors of the
//! requested types and of every inductive they mention, with argument types
//! as fully qualified terms; from that it generates
//! - the Rust file (`mirror.rust`, a specification file): one `enum` per
//!   inductive (a `struct` for a record), the constructors kept by `only`,
//!   `Box` where a type recurs;
//! - `Mirror.v` in the proof project: `djinn_mirror_<T> : <T's Aeneas type>
//!   -> <the Rocq type>`, constructor for constructor (a `Fixpoint` where the
//!   types recur), leaves converted by the functions the configuration gives.
//!
//! ```toml
//! [package.metadata.djinn.mirror]
//! rust = "src/cc.rs"                                   # generated; list it in `spec`
//! require = ["compcert.cfrontend.Clight"]              # the Rocq modules to load
//! types = [
//!   { rocq = "compcert.cfrontend.Clight.expr", only = ["Econst_int", "Ebinop"] },
//!   { rocq = "compcert.x86.Asm.instruction", rust = "Instruction", only = ["Pret"] },
//! ]
//! [package.metadata.djinn.mirror.leaves]
//! "compcert.lib.Integers.Int.int" = { rust = "i32", rocq = "fun x => compcert.lib.Integers.Int.repr (to_Z x)" }
//! ```
//!
//! An inductive a kept constructor mentions that `types` does not list is
//! mirrored whole. The leaves are trusted: each says which Rocq value a Rust
//! value stands for (built in: `bool`; `Z` as `i64`; `N` and `positive` as
//! `u64`, `positive` shifted by one). Lists become `Vec`s, options `Option`s;
//! anything else (a dependent or polymorphic type, a product) is refused.

use crate::config::Config;
use crate::verify::Log;
use djinn_syntax::types::TypeNames;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::fs;
use std::path::PathBuf;
use std::process::Command;

const DUMP_V: &str = include_str!("rocq/MirrorDump.v");

/// The leaves every mirror knows: (Rocq inductive, Rust type, conversion).
const BUILTIN_LEAVES: &[(&str, &str, &str)] = &[
    ("Corelib.Init.Datatypes.bool", "bool", "(fun x : bool => x)"),
    ("Corelib.Init.Datatypes.unit", "()", "(fun _ : unit => tt)"),
    ("Corelib.Numbers.BinNums.Z", "i64", "(fun x : i64 => to_Z x)"),
    ("Corelib.Numbers.BinNums.N", "u64", "(fun x : u64 => Z.to_N (to_Z x))"),
    ("Corelib.Numbers.BinNums.positive", "u64", "(fun x : u64 => Z.to_pos (to_Z x + 1))"),
];
const LIST: &str = "Corelib.Init.Datatypes.list";
const LIST_NIL: &str = "Corelib.Init.Datatypes.nil";
const LIST_CONS: &str = "Corelib.Init.Datatypes.cons";
const OPTION: &str = "Corelib.Init.Datatypes.option";
const PROD: &str = "Corelib.Init.Datatypes.prod";
const PAIR: &str = "Corelib.Init.Datatypes.pair";

// ------------------------------------------------------------ configuration

#[derive(Debug, Clone)]
pub struct TypeReq {
    pub rocq: String,
    pub rust: Option<String>,
    pub only: Option<Vec<String>>,
}

#[derive(Debug, Clone)]
pub struct MirrorCfg {
    /// The generated Rust file, relative to the crate.
    pub rust: String,
    pub require: Vec<String>,
    pub types: Vec<TypeReq>,
    /// Rocq type (inductive or constant) → (Rust type, conversion function).
    pub leaves: BTreeMap<String, (String, String)>,
    /// Generated Rust name, or the Rocq type, → the name to use instead (for
    /// instantiations of parameterized types, whose generated names are long
    /// and may collide).
    pub rename: BTreeMap<String, String>,
}

pub fn parse_cfg(v: &toml::Value) -> Result<MirrorCfg, String> {
    let bad = |m: &str| format!("[package.metadata.djinn.mirror]: {m}");
    let rust = v.get("rust").and_then(|x| x.as_str()).ok_or_else(|| bad("`rust = \"src/….rs\"` (the generated Rust file) is missing"))?.to_string();
    let strs = |x: Option<&toml::Value>| -> Vec<String> { x.and_then(|a| a.as_array()).map(|a| a.iter().filter_map(|s| s.as_str().map(|s| s.to_string())).collect()).unwrap_or_default() };
    let require = strs(v.get("require"));
    let mut types = Vec::new();
    for t in v.get("types").and_then(|x| x.as_array()).ok_or_else(|| bad("`types = [{ rocq = \"…\" }, …]` is missing"))? {
        let rocq = t.get("rocq").and_then(|x| x.as_str()).ok_or_else(|| bad("every entry of `types` needs `rocq = \"fully.qualified.inductive\"` (or an applied one, `\"(p.t p.a p.b)\"`)"))?.to_string();
        types.push(TypeReq { rocq, rust: t.get("rust").and_then(|x| x.as_str()).map(|s| s.to_string()), only: t.get("only").map(|o| strs(Some(o))) });
    }
    let mut leaves = BTreeMap::new();
    for (p, r, f) in BUILTIN_LEAVES {
        leaves.insert(p.to_string(), (r.to_string(), f.to_string()));
    }
    if let Some(t) = v.get("leaves").and_then(|x| x.as_table()) {
        for (k, l) in t {
            let r = l.get("rust").and_then(|x| x.as_str()).ok_or_else(|| bad(&format!("leaf `{k}` needs `rust = \"…\"`")))?;
            let f = l.get("rocq").and_then(|x| x.as_str()).ok_or_else(|| bad(&format!("leaf `{k}` needs `rocq = \"fun x => …\"`")))?;
            if f.contains("(*") || f.contains("*)") || f.contains('"') || f.char_indices().any(|(i, c)| c == '.' && f[i + 1..].chars().next().is_none_or(|n| n.is_whitespace())) {
                return Err(bad(&format!("leaf `{k}`: `rocq` must be one term (no `.` ending a sentence, comments or strings)")));
            }
            leaves.insert(k.clone(), (r.to_string(), format!("({f})")));
        }
    }
    let mut rename = BTreeMap::new();
    if let Some(t) = v.get("rename").and_then(|x| x.as_table()) {
        for (k, n) in t {
            let n = n.as_str().ok_or_else(|| bad(&format!("rename `{k}`: give the new name as a string")))?;
            rename.insert(k.clone(), n.to_string());
        }
    }
    Ok(MirrorCfg { rust, require, types, leaves, rename })
}

// ------------------------------------------------------------ the dump

/// A type in the dump: `(I path args..)`, `(C path args..)`, `(R n)`, `(S)`, `(?)`.
#[derive(Debug, Clone, PartialEq)]
pub enum Ty {
    I(String, Vec<Ty>),
    C(String, Vec<Ty>),
    R(i64),
    Other,
}

impl Ty {
    fn show(&self) -> String {
        match self {
            Ty::I(p, a) | Ty::C(p, a) if a.is_empty() => p.clone(),
            Ty::I(p, a) | Ty::C(p, a) => format!("({p} {})", a.iter().map(|t| t.show()).collect::<Vec<_>>().join(" ")),
            Ty::R(n) => format!("(a bound variable, #{n})"),
            Ty::Other => "(a term the mirror cannot read)".into(),
        }
    }
}

fn parse_sexp(s: &str) -> Ty {
    fn go(toks: &[String], i: &mut usize) -> Ty {
        // at "("
        *i += 1;
        let head = toks.get(*i).cloned().unwrap_or_default();
        *i += 1;
        let mut words = Vec::new();
        let mut args = Vec::new();
        while *i < toks.len() && toks[*i] != ")" {
            if toks[*i] == "(" {
                args.push(go(toks, i));
            } else {
                words.push(toks[*i].clone());
                *i += 1;
            }
        }
        *i += 1;
        let w = words.first().cloned().unwrap_or_default();
        match head.as_str() {
            "I" => Ty::I(w, args),
            "C" => Ty::C(w, args),
            "R" => Ty::R(w.parse().unwrap_or(0)),
            _ => Ty::Other,
        }
    }
    let toks: Vec<String> = s.replace('(', " ( ").replace(')', " ) ").split_whitespace().map(|x| x.to_string()).collect();
    if toks.first().map(|t| t.as_str()) != Some("(") {
        return Ty::Other;
    }
    go(&toks, &mut 0)
}

#[derive(Debug, Clone)]
pub struct Ctor {
    pub path: String,
    pub args: Vec<(String, Ty)>,
}

impl Ctor {
    fn name(&self) -> &str {
        self.path.rsplit('.').next().unwrap_or(&self.path)
    }
}

#[derive(Debug, Clone)]
pub struct Ind {
    pub nparams: usize,
    pub ctors: Vec<Ctor>,
}

/// The roots the dump read, in the order of `types` (`DJINN-ROOT` lines).
pub fn parse_roots(out: &str) -> Vec<Ty> {
    out.lines().filter_map(|l| l.trim().strip_prefix("DJINN-ROOT ")).map(parse_sexp).collect()
}

pub fn parse_dump(out: &str) -> Result<BTreeMap<String, Ind>, String> {
    let mut inds: BTreeMap<String, Ind> = BTreeMap::new();
    let mut cur: Option<String> = None;
    let mut ended = false;
    for l in out.lines() {
        let l = l.trim();
        if let Some(r) = l.strip_prefix("DJINN-IND ") {
            let mut w = r.split_whitespace();
            let p = w.next().unwrap_or_default().to_string();
            let np = w.next().and_then(|n| n.parse().ok()).unwrap_or(0);
            inds.insert(p.clone(), Ind { nparams: np, ctors: Vec::new() });
            cur = Some(p);
        } else if let Some(r) = l.strip_prefix("DJINN-CTOR ") {
            let c = cur.as_ref().and_then(|p| inds.get_mut(p)).ok_or("mirror dump: a constructor before its type")?;
            c.ctors.push(Ctor { path: r.trim().to_string(), args: Vec::new() });
        } else if let Some(r) = l.strip_prefix("DJINN-ARG ") {
            let (n, t) = r.split_once(' ').ok_or("mirror dump: a malformed argument")?;
            let c = cur.as_ref().and_then(|p| inds.get_mut(p)).and_then(|i| i.ctors.last_mut()).ok_or("mirror dump: an argument before its constructor")?;
            c.args.push((n.to_string(), parse_sexp(t)));
        } else if let Some(r) = l.strip_prefix("DJINN-MISSING ") {
            return Err(format!("mirror: `{}` is not an inductive type of the libraries loaded (`require`)", r.trim()));
        } else if l == "DJINN-END" {
            ended = true;
        }
    }
    if !ended {
        return Err("mirror: the dump did not finish (see the log)".into());
    }
    Ok(inds)
}

// ------------------------------------------------------------ selection

/// A field's type in the mirror.
#[derive(Debug, Clone, PartialEq)]
pub enum Field {
    /// A leaf: the Rust type and the conversion function.
    Leaf(String, String),
    /// A mirrored type (by its Rocq path).
    Mirror(String),
    Vec(Box<Field>),
    Option(Box<Field>),
}

#[derive(Debug, Clone)]
pub struct MCtor {
    pub rocq: String,
    pub name: String,
    pub fields: Vec<(String, Field)>,
}

#[derive(Debug, Clone)]
pub struct MType {
    /// The Rocq inductive's path; for a cons list, `list:<element's path>`.
    pub rocq: String,
    /// The Rocq type the values stand for: the path, or `(list <element>)`.
    pub rocq_ty: String,
    pub rust: String,
    /// A record: one constructor, every argument named: a Rust `struct`.
    pub record: bool,
    pub ctors: Vec<MCtor>,
    /// How many constructors the Rocq type has.
    pub of: usize,
}

#[derive(Debug, Clone)]
pub struct Mirror {
    pub cfg: MirrorCfg,
    pub types: Vec<MType>,
}

const RUST_KEYWORDS: &[&str] = &[
    "as", "break", "const", "continue", "crate", "else", "enum", "extern", "false", "fn", "for", "if", "impl", "in", "let", "loop", "match", "mod", "move", "mut", "pub", "ref", "return", "self", "Self", "static", "struct", "super", "trait", "true", "type", "unsafe", "use", "where", "while", "async", "await", "dyn", "abstract", "become", "box", "do", "final", "macro", "override", "priv", "typeof", "unsized", "virtual", "yield", "try", "gen",
];

fn camel(s: &str) -> String {
    s.split('_').filter(|p| !p.is_empty()).map(|p| {
        let mut c = p.chars();
        c.next().map(|h| h.to_uppercase().collect::<String>() + c.as_str()).unwrap_or_default()
    }).collect()
}

fn rust_ident_ok(s: &str) -> bool {
    !s.is_empty() && !RUST_KEYWORDS.contains(&s) && s.chars().next().is_some_and(|c| c.is_alphabetic() || c == '_') && s.chars().all(|c| c.is_alphanumeric() || c == '_')
}

pub fn select(cfg: &MirrorCfg, inds: &BTreeMap<String, Ind>) -> Result<Mirror, String> {
    let roots: Vec<Ty> = cfg.types.iter().map(|t| Ty::I(t.rocq.clone(), vec![])).collect();
    select_roots(cfg, inds, &roots)
}

/// A type with every parameter of its inductive given: the substitution of
/// the arguments for the bound variables of a constructor argument's type.
/// `i` is the argument's position after the parameters: the variables in
/// scope are the parameters, then the earlier arguments.
fn subst(t: &Ty, args: &[Ty], i: usize) -> Result<Ty, String> {
    let np = args.len();
    Ok(match t {
        Ty::R(n) => {
            let n = *n as usize;
            if n <= i || n > i + np {
                return Err("it depends on another argument".into());
            }
            args[np + i - n].clone()
        }
        Ty::I(p, a) => Ty::I(p.clone(), a.iter().map(|x| subst(x, args, i)).collect::<Result<_, _>>()?),
        Ty::C(p, a) => Ty::C(p.clone(), a.iter().map(|x| subst(x, args, i)).collect::<Result<_, _>>()?),
        Ty::Other => Ty::Other,
    })
}

/// The key of a type in the mirror: its path, or the applied type.
fn key(t: &Ty) -> String {
    t.show()
}

/// A Rust-name fragment for a type (a leaf's Rust type, capitalized).
fn name_part(cfg: &MirrorCfg, named: &HashMap<String, String>, t: &Ty) -> String {
    let cap = |s: &str| -> String {
        let w: String = s.chars().filter(|c| c.is_alphanumeric()).collect();
        let mut c = w.chars();
        let r = c.next().map(|h| h.to_uppercase().collect::<String>() + c.as_str()).unwrap_or_default();
        if r.is_empty() { "Unit".into() } else { r }
    };
    match t {
        Ty::I(p, a) | Ty::C(p, a) if a.is_empty() && cfg.leaves.contains_key(p) => cap(&cfg.leaves[p].0),
        _ if named.contains_key(&key(t)) => named[&key(t)].clone(),
        Ty::I(p, a) | Ty::C(p, a) => {
            let short = p.rsplit('.').next().unwrap_or(p);
            camel(short) + &a.iter().map(|x| name_part(cfg, named, x)).collect::<String>()
        }
        _ => "X".into(),
    }
}

pub fn select_roots(cfg: &MirrorCfg, inds: &BTreeMap<String, Ind>, roots: &[Ty]) -> Result<Mirror, String> {
    if roots.len() != cfg.types.len() {
        return Err(format!("mirror: the dump read {} of the {} types in `types`", roots.len(), cfg.types.len()));
    }
    // the listed types, by key, and their Rust names
    let listed: HashMap<String, &TypeReq> = roots.iter().zip(&cfg.types).map(|(r, t)| (key(r), t)).collect();
    let named: HashMap<String, String> = roots.iter().zip(&cfg.types).filter_map(|(r, t)| t.rust.clone().map(|n| (key(r), n))).collect();
    let mut order: Vec<Ty> = roots.to_vec();
    let mut done: Vec<MType> = Vec::new();
    let mut k = 0;
    while k < order.len() {
        let ty = order[k].clone();
        k += 1;
        let tkey = key(&ty);
        if done.iter().any(|d| d.rocq == tkey) {
            continue;
        }
        let (path, args) = match &ty {
            Ty::I(p, a) => (p.clone(), a.clone()),
            _ => return Err(format!("mirror: `{}` is not an inductive type", ty.show())),
        };
        let req = listed.get(&tkey);
        let auto = name_part(cfg, &named, &ty);
        let rust = req.and_then(|r| r.rust.clone()).or_else(|| cfg.rename.get(&tkey).cloned()).or_else(|| cfg.rename.get(&auto).cloned()).unwrap_or(auto);
        if !rust_ident_ok(&rust) {
            return Err(format!("mirror: `{rust}` (for `{tkey}`) is not a Rust type name: give one with `rust = \"…\"`"));
        }
        let mut found: Vec<Ty> = Vec::new();
        // a pair: a struct of its two components
        if path == PROD && args.len() == 2 {
            let fields = vec![("fst".to_string(), field(cfg, inds, &args[0], &mut found)?), ("snd".to_string(), field(cfg, inds, &args[1], &mut found)?)];
            let rocq = format!("@{PAIR} {} {}", args[0].show(), args[1].show());
            done.push(MType { rocq: tkey.clone(), rocq_ty: tkey.clone(), rust, record: true, ctors: vec![MCtor { rocq, name: "pair".into(), fields }], of: 1 });
            for f in found {
                order.push(f);
            }
            continue;
        }
        let ind = inds.get(&path).ok_or_else(|| format!("mirror: `{path}` is not in the dump (is it an inductive type? is its module in `require`?)"))?;
        if ind.nparams != args.len() {
            return Err(format!("mirror: `{tkey}` gives {} of the {} parameters of `{path}`", args.len(), ind.nparams));
        }
        let kept: Vec<&Ctor> = match req.and_then(|r| r.only.as_ref()) {
            Some(only) => {
                for o in only {
                    if !ind.ctors.iter().any(|c| c.name() == o) {
                        return Err(format!("mirror: `{path}` has no constructor `{o}` (it has {})", ind.ctors.iter().map(|c| c.name()).collect::<Vec<_>>().join(", ")));
                    }
                }
                ind.ctors.iter().filter(|c| only.iter().any(|o| o == c.name())).collect()
            }
            None => ind.ctors.iter().collect(),
        };
        if kept.is_empty() {
            return Err(format!("mirror: `{tkey}` keeps no constructor; Rust cannot have a value of it"));
        }
        let mut ctors = Vec::new();
        for c in kept {
            if !rust_ident_ok(c.name()) {
                return Err(format!("mirror: the constructor `{}` is not a Rust identifier", c.path));
            }
            let mut fields = Vec::new();
            for (i, (n, t)) in c.args.iter().enumerate() {
                let what = |what: String| {
                    format!(
                        "mirror: `{}` (argument {} of `{}`, in `{tkey}`) has the type {}: {what}. Drop the constructor (`only` in `types`), or map the type with a leaf ([package.metadata.djinn.mirror.leaves])",
                        if n == "_" { format!("#{i}") } else { n.clone() },
                        i + 1,
                        c.path,
                        t.show()
                    )
                };
                let t = subst(t, &args, i).map_err(what)?;
                let f = field(cfg, inds, &t, &mut found).map_err(what)?;
                fields.push((n.clone(), f));
            }
            let rocq = if args.is_empty() { c.path.clone() } else { format!("@{} {}", c.path, args.iter().map(|a| a.show()).collect::<Vec<_>>().join(" ")) };
            ctors.push(MCtor { rocq, name: c.name().to_string(), fields });
        }
        // one constructor with arguments: a struct (Aeneas mistranslates a
        // match on a one-variant enum); fields by their binder names, a
        // keyword escaped (`const_`), an unnamed one by position (`f0`)
        let record = ind.ctors.len() == 1 && !ctors[0].fields.is_empty();
        if record {
            for (i, (n, _)) in ctors[0].fields.iter_mut().enumerate() {
                if n == "_" {
                    *n = format!("f{i}");
                } else if !rust_ident_ok(n) {
                    *n = format!("{n}_");
                }
            }
        }
        done.push(MType { rocq: tkey.clone(), rocq_ty: tkey.clone(), rust, record, ctors, of: ind.ctors.len() });
        for f in found {
            order.push(f);
        }
    }
    let mut m = Mirror { cfg: cfg.clone(), types: done };
    // recursion through a list: the Aeneas model of `Vec` is a subset type,
    // and Rocq rejects an inductive nested in it (not strictly positive). A
    // list of a type that leads back to its holder becomes a cons list of its
    // own, `<T>List`, which Aeneas models as a plain inductive.
    let snapshot = m.clone();
    let mut lists: Vec<MType> = Vec::new();
    for t in m.types.iter_mut() {
        for c in t.ctors.iter_mut() {
            for (_, f) in c.fields.iter_mut() {
                relist(f, &t.rocq, &snapshot, &mut lists);
            }
        }
    }
    m.types.extend(lists);
    let mut names: HashMap<String, String> = HashMap::new();
    for t in &m.types {
        if let Some(other) = names.insert(t.rust.clone(), t.rocq.clone()) {
            return Err(format!(
                "mirror: `{other}` and `{}` would both be named `{}`: rename one in [package.metadata.djinn.mirror.rename] (`\"{}\" = \"…\"`)",
                t.rocq, t.rust, t.rocq
            ));
        }
    }
    for t in &m.types {
        for c in &t.ctors {
            for (_, f) in &c.fields {
                if let Some(u) = in_vec(f).into_iter().find(|u| m.reaches(u, &t.rocq)) {
                    return Err(format!("mirror: `{}` recurs through a list (`{}` holds a list of `{u}`, inside another type): Rocq rejects the Aeneas model of such a type (not strictly positive)", t.rocq, c.rocq));
                }
            }
        }
    }
    Ok(m)
}

/// Replace, in `f`, a list of a mirrored type that leads back to `owner` by
/// that type's cons list (added to `lists` once).
fn relist(f: &mut Field, owner: &str, m: &Mirror, lists: &mut Vec<MType>) {
    match f {
        Field::Vec(e) => {
            if let Field::Mirror(u) = &**e {
                if m.reaches(u, owner) {
                    let key = format!("list:{u}");
                    if !lists.iter().any(|l| l.rocq == key) {
                        let elem = m.get(u).map(|t| t.rocq_ty.clone()).unwrap_or_else(|| u.clone());
                        lists.push(MType {
                            rocq: key.clone(),
                            rocq_ty: format!("(list {elem})"),
                            rust: format!("{}List", m.rust_of(u)),
                            record: false,
                            ctors: vec![
                                MCtor { rocq: format!("@{LIST_NIL} {elem}"), name: "Nil".into(), fields: vec![] },
                                MCtor { rocq: format!("@{LIST_CONS} {elem}"), name: "Cons".into(), fields: vec![("hd".into(), Field::Mirror(u.clone())), ("tl".into(), Field::Mirror(key.clone()))] },
                            ],
                            of: 2,
                        });
                    }
                    *f = Field::Mirror(key);
                    return;
                }
            }
            relist(e, owner, m, lists);
        }
        Field::Option(e) => relist(e, owner, m, lists),
        _ => {}
    }
}

/// The mirrored types inside a list in `f`.
fn in_vec(f: &Field) -> Vec<String> {
    fn go(f: &Field, under: bool, out: &mut Vec<String>) {
        match f {
            Field::Mirror(p) if under => out.push(p.clone()),
            Field::Vec(e) => go(e, true, out),
            Field::Option(e) => go(e, under, out),
            _ => {}
        }
    }
    let mut v = Vec::new();
    go(f, false, &mut v);
    v
}

/// The field for the type `t`; the types to mirror it reaches go to `found`.
fn field(cfg: &MirrorCfg, inds: &BTreeMap<String, Ind>, t: &Ty, found: &mut Vec<Ty>) -> Result<Field, String> {
    match t {
        Ty::I(p, a) | Ty::C(p, a) if a.is_empty() && cfg.leaves.contains_key(p) => {
            let (r, f) = &cfg.leaves[p];
            Ok(Field::Leaf(r.clone(), f.clone()))
        }
        Ty::I(p, a) if p == LIST && a.len() == 1 => Ok(Field::Vec(Box::new(field(cfg, inds, &a[0], found)?))),
        Ty::I(p, a) if p == OPTION && a.len() == 1 => Ok(Field::Option(Box::new(field(cfg, inds, &a[0], found)?))),
        Ty::I(p, a) if (p == PROD && a.len() == 2) || inds.contains_key(p) => {
            found.push(t.clone());
            Ok(Field::Mirror(key(t)))
        }
        Ty::C(..) => Err("a defined type without a leaf".into()),
        Ty::R(_) => Err("it depends on another argument".into()),
        _ => Err("it has no mirror".into()),
    }
}

impl Mirror {
    fn get(&self, rocq: &str) -> Option<&MType> {
        self.types.iter().find(|t| t.rocq == rocq)
    }
    /// The mirrored types the fields of `from` mention directly.
    fn succ(&self, from: &str) -> Vec<String> {
        let mut v = Vec::new();
        fn each(f: &Field, out: &mut Vec<String>) {
            match f {
                Field::Mirror(p) => out.push(p.clone()),
                Field::Vec(e) | Field::Option(e) => each(e, out),
                Field::Leaf(..) => {}
            }
        }
        if let Some(t) = self.get(from) {
            for c in &t.ctors {
                for (_, f) in &c.fields {
                    each(f, &mut v);
                }
            }
        }
        v
    }
    /// Does `from` reach `to` through fields (in one step or more)?
    fn reaches(&self, from: &str, to: &str) -> bool {
        let mut seen = HashSet::new();
        let mut stack = vec![from.to_string()];
        while let Some(x) = stack.pop() {
            if x == to {
                return true;
            }
            if seen.insert(x.clone()) {
                stack.extend(self.succ(&x));
            }
        }
        false
    }
    fn rust_of(&self, rocq: &str) -> String {
        self.get(rocq).map(|t| t.rust.clone()).unwrap_or_default()
    }

    // -------------------------------------------------------- the Rust file

    fn rust_field(&self, owner: &str, f: &Field) -> String {
        match f {
            Field::Leaf(r, _) => r.clone(),
            Field::Mirror(p) => {
                let n = self.rust_of(p);
                if self.reaches(p, owner) {
                    format!("Box<{n}>")
                } else {
                    n
                }
            }
            Field::Vec(e) => format!("Vec<{}>", self.rust_field(owner, e)),
            Field::Option(e) => format!("Option<{}>", self.rust_field(owner, e)),
        }
    }

    pub fn rust_text(&self, libs: &str) -> String {
        let mut s = String::new();
        s.push_str("//! GENERATED by `cargo djinn` (the mirror, docs/ROCQ.md): Rust types for inductive\n");
        s.push_str(&format!("//! types of {libs}, read from the compiled library. Do not edit: every\n"));
        s.push_str("//! `cargo djinn verify` (and `cargo djinn mirror`) rewrites this file from\n");
        s.push_str("//! `[package.metadata.djinn.mirror]`. `Mirror.v` in the proof project converts\n");
        s.push_str("//! each value back to the Rocq value it stands for.\n");
        s.push_str("#![allow(non_camel_case_types, clippy::enum_variant_names)]\n");
        for t in &self.types {
            s.push('\n');
            let kept = if t.ctors.len() == t.of { "all".to_string() } else { format!("{} of {}", t.ctors.len(), t.of) };
            match t.rocq.strip_prefix("list:") {
                Some(e) => s.push_str(&format!("/// A list of `{e}`, as a cons list: the type recurs through it.\n")),
                None => s.push_str(&format!("/// Mirror of `{}` ({kept} constructors).\n", t.rocq)),
            }
            s.push_str("#[derive(Clone, Debug, PartialEq, Eq)]\n");
            if t.record {
                s.push_str(&format!("pub struct {} {{\n", t.rust));
                for (n, f) in &t.ctors[0].fields {
                    s.push_str(&format!("    pub {n}: {},\n", self.rust_field(&t.rocq, f)));
                }
                s.push_str("}\n");
            } else {
                s.push_str(&format!("pub enum {} {{\n", t.rust));
                for c in &t.ctors {
                    if c.fields.is_empty() {
                        s.push_str(&format!("    {},\n", c.name));
                    } else {
                        s.push_str(&format!("    {}({}),\n", c.name, c.fields.iter().map(|(_, f)| self.rust_field(&t.rocq, f)).collect::<Vec<_>>().join(", ")));
                    }
                }
                s.push_str("}\n");
            }
        }
        s
    }

    // -------------------------------------------------------- Mirror.v

    /// The conversion function of a mirrored type.
    pub fn conv_name(rust: &str) -> String {
        format!("djinn_mirror_{rust}")
    }

    /// `mirror:<Rust type>` → its conversion, for the lowering (`lower_rocq::bridge`).
    pub fn type_names(&self) -> Vec<(String, String)> {
        self.types.iter().map(|t| (format!("mirror:{}", t.rust), Self::conv_name(&t.rust))).collect()
    }

    fn conv(&self, f: &Field, v: &str, depth: usize) -> String {
        match f {
            Field::Leaf(_, fun) => format!("({fun} {v})"),
            Field::Mirror(p) => format!("({} {v})", Self::conv_name(&self.rust_of(p))),
            Field::Option(e) => {
                let y = format!("y{depth}");
                format!("(match {v} with Some {y} => Some {} | None => None end)", self.conv(e, &y, depth + 1))
            }
            Field::Vec(e) => {
                let y = format!("y{depth}");
                format!("(List.map (fun {y} => {}) (alloc_vec_Vec_to_list {v}))", self.conv(e, &y, depth + 1))
            }
        }
    }

    /// The strongly connected groups of mutually recursive types, callees first.
    fn groups(&self) -> Vec<Vec<&MType>> {
        let mut out: Vec<Vec<&MType>> = Vec::new();
        let mut placed: HashSet<String> = HashSet::new();
        // a type's group: the types it reaches that reach it back
        let mut pending: Vec<&MType> = self.types.iter().collect();
        while !pending.is_empty() {
            // a group whose members only mention placed types or each other
            let mut progress = false;
            for i in 0..pending.len() {
                let t = pending[i];
                let group: Vec<&MType> = pending.iter().copied().filter(|u| u.rocq == t.rocq || (self.reaches(&t.rocq, &u.rocq) && self.reaches(&u.rocq, &t.rocq))).collect();
                let ready = group.iter().all(|g| self.succ(&g.rocq).iter().all(|s| placed.contains(s) || group.iter().any(|h| &h.rocq == s)));
                if ready {
                    for g in &group {
                        placed.insert(g.rocq.clone());
                    }
                    pending.retain(|p| !group.iter().any(|g| g.rocq == p.rocq));
                    out.push(group);
                    progress = true;
                    break;
                }
            }
            if !progress {
                // cannot happen (every cycle is one group); keep the order
                out.push(std::mem::take(&mut pending));
            }
        }
        out
    }

    pub fn rocq_text(&self, ns: &str, code: &str, tn: &TypeNames) -> Result<String, String> {
        let ty = |t: &MType| tn.get(&t.rust).cloned().ok_or_else(|| format!("mirror: no Aeneas name for `{}` (is `{}` among the specification files?)", t.rust, self.cfg.rust));
        let mut s = String::new();
        s.push_str("(** Mirror.v — generated by `cargo djinn` (the mirror, docs/ROCQ.md). TRUSTED:\n");
        s.push_str("    each `djinn_mirror_T` says which value of the Rocq library a value of the\n");
        s.push_str("    generated Rust type `T` stands for: constructor for constructor, the\n");
        s.push_str("    leaves by the configuration's functions. *)\n");
        s.push_str("From Stdlib Require Import ZArith List.\n");
        s.push_str(&format!("Require Import {ns}.Primitives.\nImport Primitives.\nRequire Import {ns}.{code}_Types.\nImport {code}_Types.\n"));
        for r in &self.cfg.require {
            s.push_str(&format!("Require {r}.\n"));
        }
        s.push_str("Local Open Scope Z_scope.\n\n");
        for group in self.groups() {
            let recursive = group.len() > 1 || group.iter().any(|t| self.succ(&t.rocq).contains(&t.rocq));
            let mut defs = Vec::new();
            for t in &group {
                let aeneas = ty(t)?;
                let mut arms = Vec::new();
                for c in &t.ctors {
                    let pat = if t.record {
                        tn.get(&format!("mk:{}", t.rust)).cloned().ok_or_else(|| format!("mirror: no Aeneas constructor for the record `{}`", t.rust))?
                    } else {
                        tn.get(&format!("ctor:{}::{}", t.rust, c.name)).cloned().ok_or_else(|| format!("mirror: no Aeneas constructor for `{}::{}`", t.rust, c.name))?
                    };
                    let vars: Vec<String> = (0..c.fields.len()).map(|i| format!("a{i}")).collect();
                    let args: Vec<String> = c.fields.iter().zip(&vars).map(|((_, f), v)| self.conv(f, v, 0)).collect();
                    arms.push(format!("  | {pat}{} => {}{}", vars.iter().map(|v| format!(" {v}")).collect::<String>(), c.rocq, args.iter().map(|a| format!(" {a}")).collect::<String>()));
                }
                let rocq_ty = &t.rocq_ty;
                let head = format!("{} (x : {aeneas}){} : {rocq_ty} :=", Self::conv_name(&t.rust), if recursive { " {struct x}" } else { "" });
                defs.push(format!("{head}\n  match x with\n{}\n  end", arms.join("\n")));
            }
            if recursive {
                s.push_str(&format!("Fixpoint {}.\n\n", defs.join("\nwith ")));
            } else {
                for d in defs {
                    s.push_str(&format!("Definition {d}.\n\n"));
                }
            }
        }
        Ok(s)
    }
}

// ------------------------------------------------------------ running it

/// The libraries, for the generated file's header.
fn libs_display(cfg: &Config) -> String {
    let v: Vec<String> = cfg.rocq_libs.iter().map(|p| format!("`{}`", cfg.rel(p))).collect();
    if v.is_empty() {
        "the Rocq libraries".into()
    } else {
        v.join(", ")
    }
}

/// The mirror's configuration, if the crate has one.
pub fn config(cfg: &Config) -> Result<Option<MirrorCfg>, String> {
    cfg.mirror.as_ref().map(parse_cfg).transpose()
}

/// Read the inductive types from the compiled libraries (Rocq's own view of
/// them), select the mirror and write its Rust file (when it changed).
pub fn prepare(cfg: &Config, log: &mut Log) -> Result<Option<Mirror>, String> {
    let Some(mc) = config(cfg)? else { return Ok(None) };
    let rust_path = cfg.crate_dir.join(&mc.rust);
    let canon = |p: &std::path::Path| p.canonicalize().unwrap_or(p.to_path_buf());
    if !cfg.spec_sources().iter().any(|f| canon(&f.path) == canon(&rust_path)) && rust_path.exists() {
        return Err(format!("mirror: {} holds the mirrored types; list it among the specification files (`spec = [\"src/spec.rs\", \"{}\"]`)", mc.rust, mc.rust));
    }
    let dir = cfg.state_dir().join("mirror");
    fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let q = |v: Vec<String>| format!("[{}]", v.iter().map(|s| format!("\"{s}\"")).collect::<Vec<_>>().join("; "));
    for r in mc.require.iter().chain(mc.leaves.keys()) {
        if !r.chars().all(|c| c.is_alphanumeric() || c == '_' || c == '.' || c == '\'') {
            return Err(format!("mirror: `{r}` is not a qualified Rocq name"));
        }
    }
    // a type: qualified names, applied with parentheses
    for t in &mc.types {
        let r = &t.rocq;
        let depth_ok = r.chars().try_fold(0i32, |d, c| match c {
            '(' => Some(d + 1),
            ')' if d > 0 => Some(d - 1),
            ')' => None,
            _ => Some(d),
        }) == Some(0);
        let sentence_end = r.char_indices().any(|(i, c)| c == '.' && r[i + 1..].chars().next().is_none_or(|n| !(n.is_alphanumeric() || n == '_')));
        if !depth_ok || sentence_end || r.contains("(*") || !r.chars().all(|c| c.is_alphanumeric() || " _.'()".contains(c)) {
            return Err(format!("mirror: `{r}` is not a Rocq type (a qualified name, or one applied to others: `(p.t p.a p.b)`)"));
        }
    }
    let stops: Vec<String> = mc.leaves.keys().cloned().chain([LIST.to_string(), OPTION.to_string()]).collect();
    let text = DUMP_V
        .replace("@@REQUIRES@@", &mc.require.iter().map(|r| format!("Require {r}.")).collect::<Vec<_>>().join("\n"))
        .replace("@@STOPS@@", &q(stops))
        .replace("@@ROOTS@@", &format!("[{}]", mc.types.iter().map(|t| format!("constr:({})", t.rocq)).collect::<Vec<_>>().join("; ")));
    fs::write(dir.join("MirrorDump.v"), text).map_err(|e| e.to_string())?;
    let mut c = Command::new(&cfg.rocq);
    c.arg("compile").args(cfg.rocq_lib_flags()?).arg("MirrorDump.v").current_dir(&dir);
    let (ok, out) = crate::verify::run_capture(&mut c, "rocq (mirror: reading the library's types)", log)?;
    if !ok {
        return Err(format!("mirror: Rocq could not read the types\n{}", out.lines().take(30).collect::<Vec<_>>().join("\n")));
    }
    let m = select_roots(&mc, &parse_dump(&out)?, &parse_roots(&out))?;
    let rust = m.rust_text(&libs_display(cfg));
    if fs::read_to_string(&rust_path).ok().as_deref() != Some(rust.as_str()) {
        if let Some(p) = rust_path.parent() {
            fs::create_dir_all(p).map_err(|e| e.to_string())?;
        }
        fs::write(&rust_path, &rust).map_err(|e| format!("{}: {e}", rust_path.display()))?;
        log.line(&format!("mirror: wrote {} ({} types)", mc.rust, m.types.len()));
    }
    if !cfg.spec_sources().iter().any(|f| canon(&f.path) == canon(&rust_path)) {
        return Err(format!("mirror: wrote {}; list it among the specification files (`spec = [\"src/spec.rs\", \"{}\"]`) and declare it as a module (`pub mod …;`)", mc.rust, mc.rust));
    }
    Ok(Some(m))
}

/// `Mirror.v`, once the model names the types.
pub fn write_rocq(cfg: &Config, m: &Mirror, code: &str, tn: &TypeNames) -> Result<PathBuf, String> {
    let p = cfg.rocq_proofs().join("Mirror.v");
    fs::write(&p, m.rocq_text(&cfg.ns, code, tn)?).map_err(|e| format!("{}: {e}", p.display()))?;
    Ok(p)
}

#[cfg(test)]
mod tests {
    use super::*;

    const DUMP: &str = "DJINN-IND m.Clight.statement 0
DJINN-CTOR m.Clight.Sskip
DJINN-CTOR m.Clight.Ssequence
DJINN-ARG _ (I m.Clight.statement)
DJINN-ARG _ (I m.Clight.statement)
DJINN-CTOR m.Clight.Sreturn
DJINN-ARG _ (I Corelib.Init.Datatypes.option (I m.Clight.expr))
DJINN-CTOR m.Clight.Sgoto
DJINN-ARG _ (C m.Clight.label)
DJINN-IND m.Clight.expr 0
DJINN-CTOR m.Clight.Econst_int
DJINN-ARG _ (I m.Integers.Int.int)
DJINN-ARG _ (I m.Ctypes.type)
DJINN-CTOR m.Clight.Ebinop
DJINN-ARG _ (I m.Cop.binary_operation)
DJINN-ARG _ (I m.Clight.expr)
DJINN-ARG _ (I m.Clight.expr)
DJINN-ARG _ (I m.Ctypes.type)
DJINN-IND m.Ctypes.type 0
DJINN-CTOR m.Ctypes.Tint
DJINN-ARG _ (I m.Ctypes.attr)
DJINN-CTOR m.Ctypes.Tarray
DJINN-ARG _ (I m.Ctypes.type)
DJINN-ARG _ (I Corelib.Numbers.BinNums.Z)
DJINN-IND m.Ctypes.attr 0
DJINN-CTOR m.Ctypes.mk_attr
DJINN-ARG attr_volatile (I Corelib.Init.Datatypes.bool)
DJINN-ARG attr_alignas (I Corelib.Init.Datatypes.option (I Corelib.Numbers.BinNums.N))
DJINN-IND m.Cop.binary_operation 0
DJINN-CTOR m.Cop.Oadd
DJINN-CTOR m.Cop.Osub
DJINN-END
";

    fn cfg(types: Vec<(&str, Option<Vec<&str>>)>) -> MirrorCfg {
        let mut leaves: BTreeMap<String, (String, String)> = BUILTIN_LEAVES.iter().map(|(p, r, f)| (p.to_string(), (r.to_string(), f.to_string()))).collect();
        leaves.insert("m.Integers.Int.int".into(), ("i32".into(), "(fun x => Int.repr (to_Z x))".into()));
        MirrorCfg {
            rust: "src/cc.rs".into(),
            require: vec!["m.Clight".into()],
            types: types.into_iter().map(|(r, o)| TypeReq { rocq: r.into(), rust: None, only: o.map(|v| v.into_iter().map(|s| s.to_string()).collect()) }).collect(),
            leaves,
            rename: BTreeMap::new(),
        }
    }

    #[test]
    fn sexps() {
        assert_eq!(parse_sexp("(I a.b (C c.d) (R 2))"), Ty::I("a.b".into(), vec![Ty::C("c.d".into(), vec![]), Ty::R(2)]));
        assert_eq!(parse_sexp("(?)"), Ty::Other);
    }

    #[test]
    fn selection_boxes_and_texts() {
        let inds = parse_dump(DUMP).unwrap();
        let m = select(&cfg(vec![("m.Clight.statement", Some(vec!["Sskip", "Ssequence", "Sreturn"])), ("m.Ctypes.type", Some(vec!["Tint"]))]), &inds).unwrap();
        let rust = m.rust_text("CompCert");
        assert!(rust.contains("pub enum Statement {\n    Sskip,\n    Ssequence(Box<Statement>, Box<Statement>),\n    Sreturn(Option<Expr>),\n}"), "{rust}");
        assert!(rust.contains("Ebinop(BinaryOperation, Box<Expr>, Box<Expr>, Type)"), "{rust}");
        assert!(rust.contains("pub struct Attr {\n    pub attr_volatile: bool,\n    pub attr_alignas: Option<u64>,\n}"), "{rust}");
        assert!(rust.contains("/// Mirror of `m.Ctypes.type` (1 of 2 constructors)."), "{rust}");
        let mut tn = TypeNames::new();
        for t in &m.types {
            tn.insert(t.rust.clone(), format!("{}_t", t.rust));
            for c in &t.ctors {
                tn.insert(format!("ctor:{}::{}", t.rust, c.name), format!("{}_{}", t.rust, c.name));
            }
            tn.insert(format!("mk:{}", t.rust), format!("mk{}_t", t.rust));
        }
        let v = m.rocq_text("NS", "Code", &tn).unwrap();
        // callees first; recursive types as a Fixpoint
        assert!(v.find("djinn_mirror_Attr").unwrap() < v.find("Fixpoint djinn_mirror_Statement").unwrap(), "{v}");
        assert!(v.contains("Fixpoint djinn_mirror_Expr (x : Expr_t) {struct x} : m.Clight.expr :="), "{v}");
        assert!(v.contains("| Statement_Sreturn a0 => m.Clight.Sreturn (match a0 with Some y0 => Some (djinn_mirror_Expr y0) | None => None end)"), "{v}");
        assert!(v.contains("| mkAttr_t a0 a1 => m.Ctypes.mk_attr ((fun x : bool => x) a0) (match a1 with Some y0 => Some ((fun x : u64 => Z.to_N (to_Z x)) y0) | None => None end)"), "{v}");
        assert!(v.contains("| Expr_Econst_int a0 a1 => m.Clight.Econst_int ((fun x => Int.repr (to_Z x)) a0) (djinn_mirror_Type a1)"), "{v}");
        assert!(v.contains("Definition djinn_mirror_BinaryOperation (x : BinaryOperation_t) : m.Cop.binary_operation :="), "{v}");
    }

    #[test]
    fn refusals() {
        let inds = parse_dump(DUMP).unwrap();
        // `Sgoto` takes a label, a constant without a leaf
        let e = select(&cfg(vec![("m.Clight.statement", None)]), &inds).unwrap_err();
        assert!(e.contains("m.Clight.Sgoto") && e.contains("a defined type without a leaf"), "{e}");
        let e = select(&cfg(vec![("m.Clight.statement", Some(vec!["Sloop"]))]), &inds).unwrap_err();
        assert!(e.contains("no constructor `Sloop`"), "{e}");
        assert!(parse_dump("DJINN-MISSING a.b\n").unwrap_err().contains("`a.b`"));
    }

    #[test]
    fn recursion_through_a_list_becomes_a_cons_list() {
        let dump = "DJINN-IND m.Ctypes.type 0
DJINN-CTOR m.Ctypes.Tint
DJINN-CTOR m.Ctypes.Tfunction
DJINN-ARG _ (I Corelib.Init.Datatypes.list (I m.Ctypes.type))
DJINN-ARG _ (I m.Ctypes.type)
DJINN-END
";
        let m = select(&cfg(vec![("m.Ctypes.type", None)]), &parse_dump(dump).unwrap()).unwrap();
        let rust = m.rust_text("m");
        assert!(rust.contains("Tfunction(Box<TypeList>, Box<Type>)"), "{rust}");
        assert!(rust.contains("pub enum TypeList {\n    Nil,\n    Cons(Box<Type>, Box<TypeList>),\n}"), "{rust}");
        let mut tn = TypeNames::new();
        for (k, v) in [("Type", "Type_t"), ("TypeList", "TypeList_t"), ("ctor:Type::Tint", "Type_Tint"), ("ctor:Type::Tfunction", "Type_Tfunction"), ("ctor:TypeList::Nil", "TypeList_Nil"), ("ctor:TypeList::Cons", "TypeList_Cons")] {
            tn.insert(k.into(), v.into());
        }
        let v = m.rocq_text("NS", "Code", &tn).unwrap();
        // one mutual fixpoint; the list converts to Rocq's own list
        assert!(v.contains("Fixpoint djinn_mirror_Type (x : Type_t) {struct x} : m.Ctypes.type"), "{v}");
        assert!(v.contains("with djinn_mirror_TypeList (x : TypeList_t) {struct x} : (list m.Ctypes.type)"), "{v}");
        assert!(v.contains("| TypeList_Cons a0 a1 => @Corelib.Init.Datatypes.cons m.Ctypes.type (djinn_mirror_Type a0) (djinn_mirror_TypeList a1)"), "{v}");
        assert!(v.contains("| Type_Tfunction a0 a1 => m.Ctypes.Tfunction (djinn_mirror_TypeList a0) (djinn_mirror_Type a1)"), "{v}");
    }

    #[test]
    fn parameterized_types_are_instantiated() {
        let dump = "DJINN-ROOT (I m.AST.program (I m.Ctypes.fundef (I m.Clight.function)) (I m.Ctypes.type))
DJINN-IND m.AST.program 2
DJINN-CTOR m.AST.mkprogram
DJINN-ARG prog_defs (I Corelib.Init.Datatypes.list (I Corelib.Init.Datatypes.prod (I Corelib.Numbers.BinNums.positive) (I m.AST.globdef (R 2) (R 1))))
DJINN-ARG prog_main (I Corelib.Numbers.BinNums.positive)
DJINN-IND m.AST.globdef 2
DJINN-CTOR m.AST.Gfun
DJINN-ARG f (R 2)
DJINN-CTOR m.AST.Gvar
DJINN-ARG v (R 1)
DJINN-CTOR m.AST.Gbad
DJINN-ARG n (I Corelib.Numbers.BinNums.positive)
DJINN-ARG x (R 1)
DJINN-IND m.Ctypes.fundef 1
DJINN-CTOR m.Ctypes.Internal
DJINN-ARG _ (R 1)
DJINN-CTOR m.Ctypes.External
DJINN-ARG _ (I Corelib.Init.Datatypes.unit)
DJINN-IND m.Clight.function 0
DJINN-CTOR m.Clight.mkfunction
DJINN-ARG fn_main (I Corelib.Init.Datatypes.bool)
DJINN-IND m.Ctypes.type 0
DJINN-CTOR m.Ctypes.Tvoid
DJINN-END
";
        let mut c = cfg(vec![("(m.AST.program (m.Ctypes.fundef m.Clight.function) m.Ctypes.type)", None)]);
        c.types[0].rust = Some("CProgram".into());
        let roots = parse_roots(dump);
        let inds = parse_dump(dump).unwrap();
        // `Gbad`'s `x` is the bound `n`: a dependent argument
        let e = select_roots(&c, &inds, &roots).unwrap_err();
        assert!(e.contains("m.AST.Gbad") && e.contains("depends on another argument"), "{e}");
        let dump = dump.replace("DJINN-CTOR m.AST.Gbad\nDJINN-ARG n (I Corelib.Numbers.BinNums.positive)\nDJINN-ARG x (R 1)\n", "");
        c.rename.insert("ProdU64GlobdefFundefFunctionType".into(), "Def".into());
        let m = select_roots(&c, &parse_dump(&dump).unwrap(), &roots).unwrap();
        let rust = m.rust_text("m");
        assert!(rust.contains("pub struct CProgram {\n    pub prog_defs: Vec<Def>,\n    pub prog_main: u64,\n}"), "{rust}");
        assert!(rust.contains("pub struct Def {\n    pub fst: u64,\n    pub snd: GlobdefFundefFunctionType,\n}"), "{rust}");
        assert!(rust.contains("pub enum GlobdefFundefFunctionType {\n    Gfun(FundefFunction),\n    Gvar(Type),\n}"), "{rust}");
        assert!(rust.contains("pub enum FundefFunction {\n    Internal(Function),\n    External(()),\n}"), "{rust}");
        let mut tn = TypeNames::new();
        for t in &m.types {
            tn.insert(t.rust.clone(), format!("{}_t", t.rust));
            for c in &t.ctors {
                tn.insert(format!("ctor:{}::{}", t.rust, c.name), format!("{}_{}", t.rust, c.name));
            }
            tn.insert(format!("mk:{}", t.rust), format!("mk{}", t.rust));
        }
        let v = m.rocq_text("NS", "Code", &tn).unwrap();
        // constructors of an instantiation take its parameters explicitly
        assert!(v.contains("| GlobdefFundefFunctionType_Gfun a0 => @m.AST.Gfun (m.Ctypes.fundef m.Clight.function) m.Ctypes.type (djinn_mirror_FundefFunction a0)"), "{v}");
        assert!(v.contains("| mkDef a0 a1 => @Corelib.Init.Datatypes.pair Corelib.Numbers.BinNums.positive (m.AST.globdef (m.Ctypes.fundef m.Clight.function) m.Ctypes.type)"), "{v}");
        assert!(v.contains("| FundefFunction_External a0 => @m.Ctypes.External m.Clight.function ((fun _ : unit => tt) a0)"), "{v}");
        assert!(v.contains(": (m.AST.program (m.Ctypes.fundef m.Clight.function) m.Ctypes.type) :="), "{v}");
    }
}
