//! The `djinn!` block macro (and the older `djinn::func!` / `djinn::rel!`).
//!
//! Why function-like rather than attribute macros: rustc parses the item an
//! attribute macro is attached to *before* the macro runs, so the body would
//! have to be valid Rust. A function-like macro receives raw tokens, which
//! keeps the constraint language free (`r in list;`, `some x: T { … }`, …).
//!
//! What the items expand to:
//! - `fn`: a delegation stub `pub fn f(..) { crate::solution::f(..) }` — or,
//!   while the solution has no `f` yet, a stub that panics, so that the crate
//!   (and so Charon) builds before the implementation exists;
//! - `rel`: nothing;
//! - beside each `fn` (not translated: Charon starts from the specification's
//!   declarations, which never reach them), its boundary companions:
//!   `<f>_pre(..) -> bool`, its `#[requires]` as executable Rust
//!   (`djinn_syntax::pre`), and `<f>_checked(..) -> Result<R,
//!   djinn::PreconditionFailed>`, the checked call for unverified callers;
//!   or, when a `requires` is not executable, neither, and a hidden
//!   `__DJINN_NO_PRE_<f>` constant saying why (fail-closed). Both are
//!   `#[inline]`: code is generated only where they are called. Off per crate
//!   with `checked_calls = false` in `[package.metadata.djinn]`.


use djinn_syntax::{parse_block_full, parse_decl_with_features, Decl, Features, Kind, Program};
use proc_macro::TokenStream;
use quote::{quote, quote_spanned};

mod gate;
mod nostd;

fn active_features(project: Option<&gate::Project>) -> Features {
    match project {
        Some(p) => p.features.clone(),
        None => djinn_syntax::cfg::features_from_cargo_env(&std::collections::BTreeSet::new()).unwrap_or_default(),
    }
}

/// `djinn! { … }`: any number of `fn` / `rel` items, and macro calls among
/// them, which are hoisted to item position for rustc to expand.
#[proc_macro]
pub fn djinn(input: TokenStream) -> TokenStream {
    let tokens: proc_macro2::TokenStream = input.into();
    let project = gate::project();
    let features = active_features(project.as_ref());
    match parse_block_full(tokens, &features) {
        Ok(block) => expand_all_with(&block.decls, &block.hoisted, project.as_ref()).into(),
        Err(e) => {
            let msg = e.msg;
            quote_spanned! { e.span => compile_error!(#msg); }.into()
        }
    }
}

/// `djinn::solution!();` in `src/lib.rs`: the `solution` module, read from
/// the solution directory of the backend the build is for (`djinn/solution`
/// for Lean, `djinn/verus/solution` for Verus; `Backend::resolve`), with
/// `#[forbid(unsafe_code)]`. `DJINN_BACKEND` is also read through
/// `option_env!`, so that changing it recompiles the crate.
///
/// A crate that declares a cargo feature `std`, on by default (`no_std`
/// support, see `nostd.rs`), gets the same module under `#[cfg(feature = "std")]`, and,
/// for the build without it, `__solution_no_std!()`: the same files as an
/// inline module with the alloc prelude. Every other crate's expansion is
/// exactly what it was.
#[proc_macro]
pub fn solution(_input: TokenStream) -> TokenStream {
    let dir = solution_dir();
    let path = dir.join("mod.rs").to_string_lossy().into_owned();
    let manifest = std::path::PathBuf::from(std::env::var("CARGO_MANIFEST_DIR").unwrap_or_default());
    if nostd::declares_std(&manifest) {
        return quote! {
            #[cfg(feature = "std")]
            #[forbid(unsafe_code)]
            #[path = #path]
            pub mod solution;
            #[cfg(not(feature = "std"))]
            ::djinn::__solution_no_std!();
            const _: (Option<&str>, Option<&str>) = (option_env!("DJINN_BACKEND"), option_env!("DJINN_ACTIVE_FEATURES"));
        }
        .into();
    }
    quote! {
        #[forbid(unsafe_code)]
        #[path = #path]
        pub mod solution;
        const _: (Option<&str>, Option<&str>) = (option_env!("DJINN_BACKEND"), option_env!("DJINN_ACTIVE_FEATURES"));
    }
    .into()
}

fn solution_dir() -> std::path::PathBuf {
    match gate::project() {
        Some(p) => p.solution,
        None => std::path::PathBuf::from(std::env::var("CARGO_MANIFEST_DIR").unwrap_or_default()).join("djinn").join("solution"),
    }
}

/// The `no_std` arm of `solution!()` (only ever expanded with the crate's
/// `std` feature off): `#[forbid(unsafe_code)] pub mod solution { .. }`, the
/// solution files inlined with the alloc prelude (`nostd.rs`).
#[doc(hidden)]
#[proc_macro]
pub fn __solution_no_std(_input: TokenStream) -> TokenStream {
    let file = solution_dir().join("mod.rs");
    let name = proc_macro2::Ident::new("solution", proc_macro2::Span::call_site());
    nostd::inline_module(quote! { #[forbid(unsafe_code)] }, quote! { pub }, &name, &file, true).into()
}

/// `djinn::no_std_mod!(pub mod spec);` in `src/lib.rs`, for the build of a
/// crate without its `std` feature, in place of `pub mod spec;`:
///
/// ```ignore
/// #[cfg(feature = "std")]
/// pub mod spec;
/// #[cfg(not(feature = "std"))]
/// djinn::no_std_mod!(pub mod spec);
/// ```
///
/// The module's file (`<lib dir>/spec.rs` or `<lib dir>/spec/mod.rs`, or the
/// path given as `pub mod spec = "src/x.rs"`, relative to the crate) and its
/// out-of-line children, as an inline module with the alloc prelude in every
/// module (`nostd.rs`); the files are not changed.
#[proc_macro]
pub fn no_std_mod(input: TokenStream) -> TokenStream {
    struct In {
        attrs: Vec<syn::Attribute>,
        vis: syn::Visibility,
        name: syn::Ident,
        path: Option<syn::LitStr>,
    }
    impl syn::parse::Parse for In {
        fn parse(s: syn::parse::ParseStream) -> syn::Result<Self> {
            let attrs = s.call(syn::Attribute::parse_outer)?;
            let vis: syn::Visibility = s.parse()?;
            s.parse::<syn::Token![mod]>()?;
            let name: syn::Ident = s.parse()?;
            let path = if s.peek(syn::Token![=]) {
                s.parse::<syn::Token![=]>()?;
                Some(s.parse()?)
            } else {
                None
            };
            if s.peek(syn::Token![;]) {
                s.parse::<syn::Token![;]>()?;
            }
            Ok(In { attrs, vis, name, path })
        }
    }
    let In { attrs, vis, name, path } = match syn::parse::<In>(input) {
        Ok(i) => i,
        Err(e) => return e.to_compile_error().into(),
    };
    let manifest = std::path::PathBuf::from(std::env::var("CARGO_MANIFEST_DIR").unwrap_or_default());
    let (file, mod_rs) = match &path {
        Some(p) => (manifest.join(p.value()), true),
        None => {
            let dir = nostd::lib_dir(&manifest);
            let a = dir.join(format!("{name}.rs"));
            if a.is_file() {
                (a, false)
            } else {
                (dir.join(name.to_string()).join("mod.rs"), true)
            }
        }
    };
    nostd::inline_module(quote! { #(#attrs)* }, quote! { #vis }, &name, &file, mod_rs).into()
}

#[proc_macro]
pub fn func(input: TokenStream) -> TokenStream {
    expand(Kind::Func, input)
}

#[proc_macro]
pub fn rel(input: TokenStream) -> TokenStream {
    expand(Kind::Rel, input)
}

fn expand(kind: Kind, input: TokenStream) -> TokenStream {
    let tokens: proc_macro2::TokenStream = input.into();
    let project = gate::project();
    let features = active_features(project.as_ref());
    match parse_decl_with_features(kind, tokens, &features) {
        Ok(Some(d)) => expand_all_with(std::slice::from_ref(&d), &[], project.as_ref()).into(),
        Ok(None) => TokenStream::new(),
        Err(e) => {
            let msg = e.msg;
            quote_spanned! { e.span => compile_error!(#msg); }.into()
        }
    }
}

/// Calls to names the specification does not declare are the commonest way
/// to reach for ordinary Rust inside a constraint: report them at the call,
/// at `cargo build`, with the whole file's declarations as the reference.
fn check_calls(decls: &[Decl], whole: Option<&Program>) -> Option<djinn_syntax::Error> {
    let mut names: Vec<String> = decls.iter().map(|d| d.name.clone()).collect();
    // the whole specification: its other blocks and files and its ambient
    // functions; without it
    // (no project metadata) only the block's own declarations are known, and
    // a call to anything else is left to the driver to judge
    let reasons: std::collections::HashMap<String, String> = match whole {
        Some(prog) => {
            names.extend(prog.decls.iter().map(|d| d.name.clone()));
            names.extend(prog.types.ambient.keys().cloned());
            // `use dep::name;`: the local names of the imports
            names.extend(prog.imports.keys().cloned());
            prog.types.ambient_errors.clone()
        }
        None => return None,
    };
    fn walk_e(e: &djinn_syntax::Expr, names: &[String], reasons: &std::collections::HashMap<String, String>) -> Option<djinn_syntax::Error> {
        use djinn_syntax::ExprKind as K;
        let rec = |x: &djinn_syntax::Expr| walk_e(x, names, reasons);
        match &e.kind {
            K::Call(f, args) => {
                if !names.iter().any(|n| n == f) {
                    return Some(djinn_syntax::Error::new(e.span, djinn_syntax::lowered::undeclared_call(f, reasons.get(f).map(|s| s.as_str()))));
                }
                args.iter().find_map(rec)
            }
            K::Int(_) | K::Bool(_) | K::Char(_) | K::Str(_) | K::Var(_) | K::Old(_) => None,
            K::Bin(_, l, r) | K::In(l, r) | K::Index(l, r) => rec(l).or_else(|| rec(r)),
            K::Not(x) | K::Neg(x) | K::Cast(x, _) | K::InRange(x, _) | K::InDomain(x, _) | K::Field(x, _) => rec(x),
            K::Ctor(_, a) => a.iter().find_map(rec),
            K::Variant { fields, .. } => fields.iter().find_map(|(_, x)| rec(x)),
            K::Slice(a, b, c) | K::IfVal(a, b, c) => rec(a).or_else(|| rec(b)).or_else(|| rec(c)),
            K::Method(m) => m.children().into_iter().find_map(rec),
        }
    }
    fn walk_s(s: &djinn_syntax::Stmt, names: &[String], reasons: &std::collections::HashMap<String, String>) -> Option<djinn_syntax::Error> {
        use djinn_syntax::StmtKind as S;
        let we = |e: &djinn_syntax::Expr| walk_e(e, names, reasons);
        let ws = |x: &djinn_syntax::Stmt| walk_s(x, names, reasons);
        match &s.kind {
            S::Constraint(e) => we(e),
            S::ForIn { seq, body, .. } => we(seq).or_else(|| body.iter().find_map(ws)),
            S::ForRange { lo, hi, body, .. } => we(lo).or_else(|| we(hi)).or_else(|| body.iter().find_map(ws)),
            S::Some { body, .. } => body.iter().find_map(ws),
            S::Any { wherec, .. } => we(wherec),
            S::Cases(v) => v.iter().find_map(ws),
            S::If { cond, then, els } => we(cond).or_else(|| then.iter().find_map(ws)).or_else(|| els.iter().flatten().find_map(ws)),
            S::Implies(c, b) => we(c).or_else(|| ws(b)),
            S::Match { scrutinee, arms } => we(scrutinee).or_else(|| arms.iter().find_map(|a| a.body.iter().find_map(ws))),
        }
    }
    for d in decls {
        if let Some(e) = d.requires.iter().chain(d.ensures.iter()).chain(d.decreases.iter()).find_map(|e| walk_e(e, &names, &reasons)).or_else(|| d.body.iter().find_map(|s| walk_s(s, &names, &reasons))) {
            return Some(e);
        }
    }
    None
}

/// Is this expansion `djinn-expand`'s (`cargo djinn expand`)? Then each
/// declaration is also left behind as a trace (`trace`) for it to read. The
/// rest of the expansion is the ordinary one (rustc resolves the crate's
/// names before the driver reads it), and every other build (`cargo build`,
/// Charon's) expands as if the macro system did not exist, apart from the
/// hoisted calls of a block that has any.
fn under_driver() -> bool {
    std::env::var_os("DJINN_EXPAND_OUT").is_some()
}

fn expand_all_with(decls: &[Decl], hoisted: &[proc_macro2::TokenStream], project: Option<&gate::Project>) -> proc_macro2::TokenStream {
    // the whole specification (every block and file, under the active features), parsed once per block
    let texts = project.and_then(|p| p.texts());
    let whole: Option<Program> = project.zip(texts.as_ref()).and_then(|(p, t)| djinn_syntax::parse_crate_with_features(t, &p.features, &p.deps).ok());
    // a call to a name no file declares may be one a macro produces: then
    // the judge is `cargo djinn`, once it has read the crate's expansion
    let hoists = !hoisted.is_empty() || decls.iter().any(|d| !d.calls.is_empty()) || whole.as_ref().is_some_and(|w| w.macro_calls);
    if !hoists {
        if let Some(e) = check_calls(decls, whole.as_ref()) {
            let msg = e.msg;
            return quote_spanned! { e.span => compile_error!(#msg); };
        }
    }
    let mut out = gate::check(decls, project);
    // `None` when the project layout is unknown (no Cargo.toml metadata): then
    // every `fn` delegates, as it always did
    let implemented: Option<Vec<String>> = project.map(|p| djinn_syntax::project::solution_fns_in(&p.solution));
    for d in decls {
        if under_driver() {
            out.extend(trace(d));
        }
        // the macro calls inside a declaration, right after its trace:
        // rustc expands them in place, so that their pieces follow it in the
        // expanded crate in the order of the calls (in an ordinary build the
        // gate checks a piece's text against the report: `gate::check_piece`)
        for call in &d.calls {
            out.extend(quote! { #call ; });
        }
        out.extend(stub(d, &implemented));
    }
    // the macro calls among the block's items, in item position
    for call in hoisted {
        out.extend(quote! { #call ; });
    }
    out.extend(leaf_items(decls, whole.as_ref()));
    if emit_companions(project) {
        out.extend(companions(decls, whole, texts.as_deref().unwrap_or(&[]), project));
    }
    out
}

/// `djinn::stmts! { … }`: what a macro in statement position expands to —
/// constraint statements, which `cargo djinn` puts in the place of the call
/// (read from the crate's expansion, where this leaves them as a trace,
/// `__djinn_stmts_<hash>`). Macro calls inside are hoisted like a
/// declaration's. In an ordinary build: the gate's check of the text
/// against the last verify (`gate::check_piece`), and the hoisted calls.
#[proc_macro]
pub fn stmts(input: TokenStream) -> TokenStream {
    piece("stmts", input.into()).into()
}

/// `djinn::expr! { … }`: what a macro in expression position expands to —
/// an expression of the constraint language, put in the place of the call
/// in parentheses (traced as `__djinn_expr_<hash>`).
#[proc_macro]
pub fn expr(input: TokenStream) -> TokenStream {
    piece("expr", input.into()).into()
}

fn piece(kind: &str, tokens: proc_macro2::TokenStream) -> proc_macro2::TokenStream {
    let mut calls = Vec::new();
    let _ = djinn_syntax::parse::strip_macro_calls(tokens.clone(), &mut calls);
    let canonical = djinn_syntax::project::canonical(&tokens);
    let mut out = if under_driver() {
        let name = proc_macro2::Ident::new(&format!("__djinn_{kind}_{:08x}", hash(&canonical)), proc_macro2::Span::call_site());
        quote! {
            #[doc(hidden)]
            #[allow(unused_macros)]
            macro_rules! #name { () => { #tokens } }
        }
    } else {
        gate::check_piece(kind, &canonical)
    };
    for call in &calls {
        out.extend(quote! { #call ; });
    }
    out
}

/// The leaves of the block (`djinn_syntax::leaf`): the block's ghost module,
/// one dictionary trait per declaration its leaves call, and one function per
/// constraint. Charon translates them; `Spec.lean` is stated over their
/// Aeneas models. A constraint the printer cannot express is a build error
/// at the constraint.
fn leaf_items(decls: &[Decl], whole: Option<&Program>) -> proc_macro2::TokenStream {
    let Some(first) = decls.first() else { return proc_macro2::TokenStream::new() };
    // specification produced by macros is not seen here (a macro-generated
    // declaration may be a callee, a constraint may hold a call's placeholder):
    // no leaves, and `cargo djinn translate` says why (docs/LEAVES.md)
    if whole.is_some_and(|p| p.macro_calls) || decls.iter().any(|d| !d.calls.is_empty()) {
        return proc_macro2::TokenStream::new();
    }
    let mut prog = whole.cloned().unwrap_or_default();
    for d in decls {
        if !prog.decls.iter().any(|x| x.name == d.name) {
            prog.decls.push(d.clone());
        }
    }
    fn has_map(t: &djinn_syntax::RType) -> bool {
        use djinn_syntax::RType;
        match t {
            RType::Map(..) => true,
            RType::Seq(e, _) | RType::Option(e) => has_map(e),
            RType::Result(a, b) => has_map(a) || has_map(b),
            _ => false,
        }
    }
    let with_maps = decls.iter().any(|d| d.params.iter().any(|p| has_map(&p.ty)) || d.ret.as_ref().is_some_and(|(_, t)| has_map(t)));
    let block = first.block.clone();
    let mut out = djinn_syntax::leaf::ghost_module(&block, with_maps);
    let all = match djinn_syntax::spec::leaves_of(&prog) {
        Ok(a) => a,
        Err(e) => {
            let msg = e.msg;
            // an error in another file is reported there; here only its text
            let span = if e.file == 0 && prog.decls.iter().any(|d| decls.iter().any(|b| b.name == d.name) && d.file == 0) { e.span } else { first.name_span };
            return quote_spanned! { span => compile_error!(#msg); };
        }
    };
    let callees = djinn_syntax::spec::callee_sigs(&prog);
    let mut traits: Vec<String> = Vec::new();
    for (name, leaves, rels) in all {
        if !decls.iter().any(|d| d.name == name) {
            continue;
        }
        for r in rels {
            if !traits.contains(&r) {
                if let Some(sig) = callees.get(&r) {
                    out.extend(djinn_syntax::leaf::rel_trait(&block, &r, sig));
                }
                traits.push(r);
            }
        }
        for l in leaves {
            match djinn_syntax::leaf::leaf_fn(&prog, &callees, &l) {
                Ok(t) => out.extend(t),
                Err(e) => {
                    let msg = e.msg;
                    return quote_spanned! { e.span => compile_error!(#msg); };
                }
            }
        }
    }
    out
}

/// FNV-1a, 32 bits: a trace's suffix.
fn hash(s: &str) -> u32 {
    let mut h: u64 = 0xcbf29ce484222325;
    for b in s.bytes() {
        h ^= b as u64;
        h = h.wrapping_mul(0x100000001b3);
    }
    h as u32
}

/// The trace of a declaration: its tokens as written, left in the expansion
/// as the transcriber of a `macro_rules!` that nothing invokes. Such a body
/// is balanced token trees that rustc never parses as Rust, so the
/// specification survives expansion with every token's span, where
/// `djinn-expand` (rustc as a library, stopped after expansion) reads it
/// from the crate — whether the block was typed into a source file or
/// produced by another macro. The suffix keeps two declarations of one name
/// in different blocks apart.
fn trace(d: &Decl) -> proc_macro2::TokenStream {
    let tokens = &d.tokens;
    let name = proc_macro2::Ident::new(&format!("__djinn_decl_{}_{:08x}", d.name, hash(&d.source)), proc_macro2::Span::call_site());
    quote! {
        #[doc(hidden)]
        #[allow(unused_macros)]
        macro_rules! #name { () => { #tokens } }
    }
}

/// The boundary companions (`<f>_pre`, `<f>_checked`; see
/// `djinn_syntax::pre::companions`) are emitted unless the crate's metadata
/// says `checked_calls = false`. Also in Charon's expansion: glue compiled in
/// the same crate calls them, and Charon builds the whole crate. They are not
/// translated: `cargo djinn verify` starts Charon from the specification's
/// declarations (`--start-from`), and nothing there reaches a companion (a
/// companion calls its `fn`, never the reverse), so the translated program,
/// every Lean/Verus file and every obligation are the same with and without
/// them.
fn emit_companions(project: Option<&gate::Project>) -> bool {
    project.is_none_or(|p| p.checked_calls)
}

/// Top-level item names of the specification files (functions, constants,
/// imports, ..): a companion is not emitted over one of them.
fn item_names(texts: &[String]) -> std::collections::HashSet<String> {
    fn use_names(t: &syn::UseTree, out: &mut std::collections::HashSet<String>) {
        match t {
            syn::UseTree::Path(p) => use_names(&p.tree, out),
            syn::UseTree::Name(n) => {
                out.insert(n.ident.to_string());
            }
            syn::UseTree::Rename(r) => {
                out.insert(r.rename.to_string());
            }
            syn::UseTree::Glob(_) => {}
            syn::UseTree::Group(g) => g.items.iter().for_each(|i| use_names(i, out)),
        }
    }
    let mut out = std::collections::HashSet::new();
    for t in texts {
        let Ok(f) = syn::parse_file(t) else { continue };
        for it in &f.items {
            let id = match it {
                syn::Item::Fn(x) => Some(&x.sig.ident),
                syn::Item::Const(x) => Some(&x.ident),
                syn::Item::Static(x) => Some(&x.ident),
                syn::Item::Struct(x) => Some(&x.ident),
                syn::Item::Enum(x) => Some(&x.ident),
                syn::Item::Union(x) => Some(&x.ident),
                syn::Item::Type(x) => Some(&x.ident),
                syn::Item::Mod(x) => Some(&x.ident),
                syn::Item::Trait(x) => Some(&x.ident),
                syn::Item::Use(u) => {
                    use_names(&u.tree, &mut out);
                    None
                }
                _ => None,
            };
            if let Some(i) = id {
                out.insert(i.to_string());
            }
        }
    }
    out
}

/// For each `fn` of the block: its `_pre` and `_checked` functions, or, when
/// a `requires` is not executable (or a name is taken), a hidden
/// `__DJINN_NO_PRE_<f>: &str` constant with the reason (and neither
/// companion, so that a caller fails to build: fail-closed). A crate that
/// reaches the macros as `djinn = { package = "djinn-macros" }` has no
/// `djinn::PreconditionFailed`: it gets `_pre` only.
fn companions(decls: &[Decl], whole: Option<Program>, texts: &[String], project: Option<&gate::Project>) -> proc_macro2::TokenStream {
    // the whole specification (relations, types, constants of every block
    // and file); without project metadata only this block's declarations
    let mut prog = whole.unwrap_or_default();
    // a block outside the specification files (a test, an example): its own declarations
    for d in decls {
        if !prog.decls.iter().any(|x| x.name == d.name) {
            prog.decls.push(d.clone());
        }
    }
    // a companion is not emitted over a top-level item of the files (`pre::taken`), and so none
    // is for a `fn` whose `requires` call such a `fn`
    prog.items = item_names(texts);
    let checked = !project.is_some_and(|p| p.djinn_is_macros);
    let err = quote! { ::djinn::PreconditionFailed };
    let mut out = proc_macro2::TokenStream::new();
    for d in decls.iter().filter(|d| d.kind == Kind::Func) {
        let full = prog.decls.iter().find(|x| x.name == d.name).unwrap_or(d);
        let r = if checked { djinn_syntax::pre::companions(full, &prog, &err) } else { djinn_syntax::pre::pre_fn(full, &prog) };
        match r {
            Ok(Some(t)) => out.extend(t),
            Ok(None) => {}
            Err(why) => {
                let vis = &d.vis_tokens;
                let c = proc_macro2::Ident::new(&format!("__DJINN_NO_PRE_{}", d.name), d.name_span);
                let msg = format!("`{}` has no `{}_pre` / `{}_checked`: {why}", d.name, d.name, d.name);
                out.extend(quote! {
                    #[doc = #msg]
                    #[doc(hidden)]
                    #[allow(dead_code, non_upper_case_globals)]
                    #vis const #c: &str = #msg;
                });
            }
        }
    }
    out
}


/// What a declaration expands to. A relation is never executable: nothing.
/// A func becomes a delegation stub; the solution module must provide a
/// function with exactly this signature or the crate does not build. Until
/// it exists, a stub that panics keeps the crate buildable (the gate still
/// refuses to compile it outside the verifier and the jails).
fn stub(decl: &Decl, implemented: &Option<Vec<String>>) -> proc_macro2::TokenStream {
    match decl.kind {
        Kind::Rel => proc_macro2::TokenStream::new(),
        Kind::Func => {
            let vis = &decl.vis_tokens;
            let name = proc_macro2::Ident::new(&decl.name, decl.name_span);
            let params = &decl.params_tokens;
            let ret = match &decl.ret_tokens {
                Some(t) => quote! { -> #t },
                None => quote! {},
            };
            let args: Vec<proc_macro2::Ident> = decl.params.iter().map(|p| proc_macro2::Ident::new(&p.name, p.span)).collect();
            if implemented.as_ref().map(|v| v.iter().any(|f| f == &decl.name)).unwrap_or(true) {
                let doc = format!("djinn fn `{}` — implemented in `crate::solution`; relation in the generated `Spec.lean`.", decl.name);
                quote! {
                    #[doc = #doc]
                    #vis fn #name(#params) #ret {
                        crate::solution::#name(#(#args),*)
                    }
                }
            } else {
                let doc = format!("djinn fn `{}` — NOT IMPLEMENTED YET: `crate::solution::{}` does not exist, so this stub panics.", decl.name, decl.name);
                let msg = format!("djinn fn `{}` is not implemented", decl.name);
                quote! {
                    #[doc = #doc]
                    #[allow(unused_variables)]
                    #vis fn #name(#params) #ret {
                        panic!(#msg)
                    }
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The companions are emitted in Charon's expansion too (glue in the same crate calls
    /// them); the stub itself is the same either way.
    #[test]
    fn companions_beside_the_stub() {
        let decls = djinn_syntax::parse_block(quote! {
            #[requires(n < 10)]
            pub fn f(n: u8, out: &mut Vec<u8>) -> r: u8 { r == n; }
            pub rel g(n: u8) { n > 0; }
        })
        .unwrap();
        let normal = expand_all_with(&decls, &[], gate::project().as_ref()).to_string();
        assert!(normal.contains("fn f_pre") && normal.contains("fn f_checked") && normal.contains(":: djinn :: PreconditionFailed"), "{normal}");
        assert!(!normal.contains("g_checked"), "relations have none");
        std::env::set_var("CHARON_DJINN_TEST", "1");
        let charon = expand_all_with(&decls, &[], gate::project().as_ref()).to_string();
        std::env::remove_var("CHARON_DJINN_TEST");
        assert!(charon.contains("fn f_checked"), "{charon}");
        let implemented = gate::project().map(|p| djinn_syntax::project::solution_fns_in(&p.solution));
        let stub_text = stub(&decls[0], &implemented).to_string();
        assert!(normal.contains(&stub_text) && charon.contains(&stub_text));
    }

    #[test]
    fn clashing_items_and_unexecutable_requires_get_the_reason_only() {
        let decls = djinn_syntax::parse_block(quote! {
            pub rel has_zero(s: &[u8]) { some i: int { 0 <= i < s.len(); s[i] == 0; } }
            #[requires(has_zero(s))]
            pub fn z(s: &[u8]) -> r: u8 { r == 0; }
            #[requires(n > 0)]
            pub fn h(n: u8) -> r: u8 { r == n; }
        })
        .unwrap();
        let out = companions(&decls, None, &["pub fn h_checked() {}".to_string()], None).to_string();
        assert!(out.contains("__DJINN_NO_PRE_z") && !out.contains("fn z_checked"), "{out}");
        assert!(out.contains("__DJINN_NO_PRE_h") && out.contains("already an item"), "{out}");
    }

    /// A `fn` whose `requires` call a `fn` without companions gets none either (its `_pre` would
    /// call a `_pre` that does not exist), whatever the reason.
    #[test]
    fn a_caller_of_a_fn_without_companions_gets_none() {
        let decls = djinn_syntax::parse_block(quote! {
            #[requires(n > 0)]
            pub fn g(n: u8) -> r: u8 { r == n; }
            #[requires(g(n) > 1)]
            pub fn f(n: u8) -> r: u8 { r == n; }
        })
        .unwrap();
        let out = companions(&decls, None, &[], None).to_string();
        assert!(out.contains("fn g_pre") && out.contains("fn f_pre") && out.contains("g_pre ("), "{out}");
        let out = companions(&decls, None, &["pub fn g_checked() {}".to_string()], None).to_string();
        assert!(out.contains("__DJINN_NO_PRE_g") && !out.contains("fn g_pre"), "{out}");
        assert!(out.contains("__DJINN_NO_PRE_f") && !out.contains("fn f_pre") && !out.contains("g_pre ("), "{out}");
    }
}
