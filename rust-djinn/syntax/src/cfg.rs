//! Conditional compilation (`#[cfg(...)]`, `#[cfg_attr(...)]`) and Cargo
//! feature profile resolution shared by `djinn-syntax`, `djinn-macros`, and
//! `cargo-djinn`.

use crate::ast::{Error, Result};
use proc_macro2::{Delimiter, Span, TokenStream, TokenTree};
use quote::quote_spanned;
use std::collections::{BTreeMap, BTreeSet};
use syn::parse::Parser;
use syn::punctuated::Punctuated;
use syn::spanned::Spanned;

/// Active Cargo feature names (e.g. `{"cnsa1"}`).
pub type Features = BTreeSet<String>;

/// Where a `#[cfg(..)]` predicate stands: what it may mention besides
/// `feature = "…"` (combined with `all`/`any`/`not`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CfgScope {
    /// An item of the specification file outside `djinn!` (a `struct`, an
    /// `enum`, a `const`, an ambient `fn`, or a `djinn!` block as a whole).
    /// `test`, `doctest`, `doc`, `kani` and `miri` are false: such items are
    /// not part of the crate the verifier checks. Anything else (a platform,
    /// say) cannot be evaluated here and is an error.
    Item,
    /// Inside `djinn!` (a declaration, a statement, a `match` arm) and in any
    /// `#[cfg_attr(..)]`: only features, so that a spec never silently differs
    /// from the crate `rustc` compiles.
    Spec,
}

const FALSE_OUTSIDE_SPEC: &[&str] = &["test", "doctest", "doc", "kani", "miri"];

fn unsupported(span: Span, scope: CfgScope) -> Error {
    Error::new(
        span,
        match scope {
            CfgScope::Spec => "cannot evaluate this `#[cfg(..)]` predicate: inside `djinn!` and in `#[cfg_attr(..)]`, only `feature = \"…\"` (combined with `all`, `any` and `not`) is supported".to_string(),
            CfgScope::Item => format!(
                "cannot evaluate this `#[cfg(..)]` predicate: only `feature = \"…\"` (combined with `all`, `any` and `not`) and {} are supported in a specification",
                FALSE_OUTSIDE_SPEC.iter().map(|p| format!("`{p}`")).collect::<Vec<_>>().join(", ")
            ),
        },
    )
}

/// Evaluate a parsed `#[cfg(...)]` predicate under `features` (see `CfgScope`
/// for what else it may say). A malformed predicate is an error.
pub fn eval_cfg_meta(meta: &syn::Meta, features: &Features, scope: CfgScope) -> Result<bool> {
    match meta {
        syn::Meta::NameValue(nv) if nv.path.is_ident("feature") => match &nv.value {
            syn::Expr::Lit(syn::ExprLit { lit: syn::Lit::Str(s), .. }) => Ok(features.contains(&s.value())),
            other => Err(Error::new(other.span(), "`feature = ...` in `#[cfg(..)]` expects a string literal")),
        },
        syn::Meta::List(ml) if ml.path.is_ident("all") || ml.path.is_ident("any") || ml.path.is_ident("not") => {
            let metas = ml
                .parse_args_with(Punctuated::<syn::Meta, syn::Token![,]>::parse_terminated)
                .map_err(|e| Error::new(e.span(), format!("invalid `#[cfg(..)]` predicate: {e}")))?;
            if ml.path.is_ident("all") {
                for m in &metas {
                    if !eval_cfg_meta(m, features, scope)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            } else if ml.path.is_ident("any") {
                for m in &metas {
                    if eval_cfg_meta(m, features, scope)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            } else {
                if metas.len() != 1 {
                    return Err(Error::new(ml.span(), "`not(...)` in `#[cfg(..)]` expects exactly one predicate"));
                }
                Ok(!eval_cfg_meta(&metas[0], features, scope)?)
            }
        }
        syn::Meta::Path(p) if scope == CfgScope::Item && FALSE_OUTSIDE_SPEC.iter().any(|w| p.is_ident(w)) => Ok(false),
        other => Err(unsupported(other.span(), scope)),
    }
}

/// Evaluate `#[cfg(<tokens>)]`.
pub fn eval_cfg_tokens(tokens: TokenStream, _span: Span, features: &Features, scope: CfgScope) -> Result<bool> {
    let meta: syn::Meta = syn::parse2(tokens).map_err(|e| Error::new(e.span(), format!("invalid `#[cfg(..)]`: {e}")))?;
    eval_cfg_meta(&meta, features, scope)
}

/// The predicate and the attributes of a `#[cfg_attr(pred, a1, a2, ...)]`.
fn cfg_attr_parts(attr: &syn::Attribute) -> Result<(syn::Meta, Vec<syn::Attribute>)> {
    let syn::Meta::List(ml) = &attr.meta else {
        return Err(Error::new(attr.span(), "expected `#[cfg_attr(pred, attr, ...)]`"));
    };
    let items = ml
        .parse_args_with(Punctuated::<syn::Meta, syn::Token![,]>::parse_terminated)
        .map_err(|e| Error::new(e.span(), format!("invalid `#[cfg_attr(..)]`: {e}")))?;
    let mut it = items.into_iter();
    let Some(pred) = it.next() else {
        return Err(Error::new(attr.span(), "`#[cfg_attr(..)]` requires a predicate"));
    };
    let mut inner = Vec::new();
    for m in it {
        let sp = m.span();
        let ts = quote_spanned! { sp => #[#m] };
        let parsed = syn::Attribute::parse_outer
            .parse2(ts)
            .map_err(|e| Error::new(e.span(), format!("invalid attribute inside `#[cfg_attr]`: {e}")))?;
        inner.extend(parsed);
    }
    Ok((pred, inner))
}

/// Are all `#[cfg(...)]` attributes in `attrs` satisfied under `features`?
/// A `#[cfg(..)]` that a `#[cfg_attr(..)]` yields counts too, as in `rustc`.
pub fn attrs_enabled(attrs: &[syn::Attribute], features: &Features, scope: CfgScope) -> Result<bool> {
    for attr in attrs {
        if attr.path().is_ident("cfg") {
            let syn::Meta::List(ml) = &attr.meta else {
                return Err(Error::new(attr.span(), "expected `#[cfg(..)]`"));
            };
            if !eval_cfg_tokens(ml.tokens.clone(), attr.span(), features, scope)? {
                return Ok(false);
            }
        } else if attr.path().is_ident("cfg_attr") {
            // predicates of `cfg_attr` are always spec-scoped: they decide a spec
            let (pred, inner) = cfg_attr_parts(attr)?;
            if eval_cfg_meta(&pred, features, CfgScope::Spec)? && !attrs_enabled(&inner, features, scope)? {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

/// Expand `#[cfg_attr(pred, a1, a2, ...)]` under `features` and drop `#[cfg(..)]`
/// attributes (already judged by `attrs_enabled`), leaving all remaining
/// attributes in order.
pub fn expand_cfg_attrs(attrs: &[syn::Attribute], features: &Features) -> Result<Vec<syn::Attribute>> {
    let mut out = Vec::new();
    for attr in attrs {
        if attr.path().is_ident("cfg") {
            continue;
        }
        if attr.path().is_ident("cfg_attr") {
            let (pred, inner) = cfg_attr_parts(attr)?;
            if eval_cfg_meta(&pred, features, CfgScope::Spec)? {
                out.extend(expand_cfg_attrs(&inner, features)?);
            }
            continue;
        }
        out.push(attr.clone());
    }
    Ok(out)
}

/// Statements and `match` arms take `#[cfg(..)]` and nothing else.
pub fn only_cfg(attrs: &[syn::Attribute], what: &str) -> Result<()> {
    for attr in attrs {
        if !attr.path().is_ident("cfg") {
            return Err(Error::new(attr.span(), format!("unknown attribute on a {what}: only `#[cfg(..)]` is allowed here")));
        }
    }
    Ok(())
}

/// Parse zero or more leading outer attributes (`#[...]`) from `tts[start..]`,
/// returning `(attrs, next_index)`.
pub fn parse_leading_attrs_tts(tts: &[TokenTree], start: usize) -> Result<(Vec<syn::Attribute>, usize)> {
    let mut i = start;
    let mut attr_tts = Vec::new();
    while i + 1 < tts.len()
        && matches!(&tts[i], TokenTree::Punct(p) if p.as_char() == '#')
        && matches!(&tts[i + 1], TokenTree::Group(g) if g.delimiter() == Delimiter::Bracket)
    {
        attr_tts.push(tts[i].clone());
        attr_tts.push(tts[i + 1].clone());
        i += 2;
    }
    if attr_tts.is_empty() {
        return Ok((Vec::new(), start));
    }
    let ts: TokenStream = attr_tts.into_iter().collect();
    let attrs = syn::Attribute::parse_outer
        .parse2(ts)
        .map_err(|e| Error::new(e.span(), format!("invalid attribute: {e}")))?;
    Ok((attrs, i))
}

/// A crate's features as Cargo sees them: the `[features]` table, plus the
/// implicit feature of every optional dependency that no `dep:name` entry
/// refers to. (`cargo` sets `CARGO_FEATURE_<NAME>` for those too, so this is
/// the table `DJINN_ACTIVE_FEATURES` must be read against.)
pub fn feature_table(manifest: &toml::Value) -> BTreeMap<String, Vec<String>> {
    let mut table = BTreeMap::new();
    if let Some(ft) = manifest.get("features").and_then(|v| v.as_table()) {
        for (k, v) in ft {
            let deps: Vec<String> = v.as_array().into_iter().flatten().filter_map(|x| x.as_str().map(|s| s.to_string())).collect();
            table.insert(k.clone(), deps);
        }
    }
    let explicit: BTreeSet<String> = table.values().flatten().filter_map(|d| d.strip_prefix("dep:")).map(|d| d.to_string()).collect();
    let mut dep_tables: Vec<&toml::Value> = Vec::new();
    for k in ["dependencies", "build-dependencies"] {
        dep_tables.extend(manifest.get(k));
    }
    if let Some(targets) = manifest.get("target").and_then(|v| v.as_table()) {
        for t in targets.values() {
            for k in ["dependencies", "build-dependencies"] {
                dep_tables.extend(t.get(k));
            }
        }
    }
    for deps in dep_tables {
        let Some(deps) = deps.as_table() else { continue };
        for (name, spec) in deps {
            let optional = spec.get("optional").and_then(|v| v.as_bool()).unwrap_or(false);
            if optional && !explicit.contains(name) {
                table.entry(name.clone()).or_insert_with(|| vec![format!("dep:{name}")]);
            }
        }
    }
    table
}

/// Is `f`, as given to `--features`, a feature of this crate (rather than a
/// dependency's, `serde/std` or `dep:serde`)?
pub fn own_feature(f: &str) -> bool {
    !f.contains('/') && !f.starts_with("dep:")
}

/// The names given to `--features` (comma- or space-separated).
pub fn split_feature_list(extra: &[String]) -> Vec<String> {
    extra.iter().flat_map(|f| f.split([',', ' '])).map(str::trim).filter(|p| !p.is_empty()).map(|p| p.to_string()).collect()
}

/// The crate's own features named by `--features` that `table` does not
/// declare (Cargo rejects them; the profile must not be named after them).
pub fn undeclared_features(table: &BTreeMap<String, Vec<String>>, extra: &[String]) -> Vec<String> {
    split_feature_list(extra).into_iter().filter(|f| own_feature(f) && !table.contains_key(f)).collect()
}

/// Resolve active Cargo features from a crate's feature table (see
/// `feature_table`), matching Cargo's `--no-default-features` and
/// `--features` semantics for the crate's own features. A dependency's
/// feature on the command line (`serde/std`) is passed on to Cargo but is not
/// a feature of this crate.
pub fn resolve_features(table: &BTreeMap<String, Vec<String>>, no_default: bool, extra: &[String]) -> Features {
    let mut active = Features::new();
    let mut queue: Vec<String> = Vec::new();
    if !no_default && table.contains_key("default") {
        queue.push("default".to_string());
    }
    queue.extend(split_feature_list(extra).into_iter().filter(|f| own_feature(f)));
    while let Some(f) = queue.pop() {
        if !active.insert(f.clone()) {
            continue;
        }
        if let Some(deps) = table.get(&f) {
            for d in deps {
                // Only intra-crate features (skip `dep:foo`, `crate/feat`, `crate?/feat`).
                if own_feature(d) && table.contains_key(d) {
                    queue.push(d.clone());
                }
            }
        }
    }
    // `"default"` is Cargo's default-feature alias, not a semantic feature:
    // strip it so `default = ["cnsa1"]` and `--no-default-features --features cnsa1`
    // map to the exact same effective feature set `{"cnsa1"}`.
    active.remove("default");
    active
}

/// The active Cargo features of the crate being compiled, from
/// `DJINN_ACTIVE_FEATURES` (`build.rs` forwards them with `cargo:rustc-env`:
/// Cargo sets `CARGO_FEATURE_*` for build scripts only, never for the `rustc`
/// a proc macro runs in). `None` when the variable is not set (no `build.rs`
/// yet, or one of the crate's own without the line).
pub fn features_from_cargo_env(declared: &BTreeSet<String>) -> Option<Features> {
    let val = std::env::var("DJINN_ACTIVE_FEATURES").ok()?;
    let mut norm_to_name: BTreeMap<String, String> = BTreeMap::new();
    for name in declared {
        norm_to_name.insert(name.to_ascii_lowercase().replace('-', "_"), name.clone());
    }
    let mut active = Features::new();
    for part in val.split(',') {
        let p = part.trim();
        if p.is_empty() || p == "default" {
            continue;
        }
        let norm = p.to_ascii_lowercase().replace('-', "_");
        active.insert(norm_to_name.get(&norm).cloned().unwrap_or_else(|| p.to_string()));
    }
    Some(active)
}

/// Whether the crate opts in to `no_std` builds: it declares a feature `std` that its default
/// features turn on. The one rule for the macros (`djinn::solution!()` and `djinn::no_std_mod!`
/// include the files with the alloc prelude in the build without `std`), the verifier (its
/// `no_std` stage builds the library without `std`) and the profiles (`verified_features`). A
/// `std` that is not on by default is an ordinary feature.
pub fn no_std_opt_in(table: &BTreeMap<String, Vec<String>>) -> bool {
    table.contains_key("std") && resolve_features(table, false, &[]).contains("std")
}

/// The features the verifier and the build gate work with. A crate that opts in to `no_std`
/// builds (`no_std_opt_in`) has the build without `std` compile the same verified files on core +
/// alloc. So `std` names no profile and the specification is read with it on: the active
/// features plus `std`. Any other crate: the active features.
pub fn verified_features(table: &BTreeMap<String, Vec<String>>, default: &Features, mut active: Features) -> Features {
    if table.contains_key("std") && default.contains("std") {
        active.insert("std".to_string());
    }
    active
}

/// The crate's features its verified files test: every `feature = "X"` (any spacing) in the
/// specification files (`project::spec_files`) and in the solution files under `work_dir`
/// (`djinn/solution/`, and each `djinn/profiles/*/solution/`).
pub fn tested_features(crate_dir: &std::path::Path, spec_manual: Option<&[String]>, work_dir: &std::path::Path) -> BTreeSet<String> {
    fn rs(d: &std::path::Path, out: &mut Vec<std::path::PathBuf>) {
        for e in std::fs::read_dir(d).into_iter().flatten().flatten() {
            let p = e.path();
            if p.is_dir() {
                rs(&p, out);
            } else if p.extension().is_some_and(|x| x == "rs") {
                out.push(p);
            }
        }
    }
    let mut files: Vec<std::path::PathBuf> = crate::project::spec_files(crate_dir, spec_manual).into_iter().map(|f| f.path).collect();
    rs(&work_dir.join("solution"), &mut files);
    for e in std::fs::read_dir(work_dir.join("profiles")).into_iter().flatten().flatten() {
        rs(&e.path().join("solution"), &mut files);
    }
    let mut out = BTreeSet::new();
    for f in files {
        let t: String = std::fs::read_to_string(&f).unwrap_or_default().split_whitespace().collect();
        let mut rest = t.as_str();
        while let Some(i) = rest.find("feature=\"") {
            rest = &rest[i + 9..];
            if let Some(j) = rest.find('"') {
                out.insert(rest[..j].to_string());
                rest = &rest[j..];
            }
        }
    }
    out
}

/// The feature set that names the profile: the verified features (`verified_features`), with
/// every feature the verified files do not test (`tested_features`) at its default value. A
/// feature nothing verified depends on (a C ABI's `capi`, a benchmark's) selects no profile: the
/// build with it compiles exactly the verified files, so the default profile's verification is the
/// one that holds.
pub fn profile_features(table: &BTreeMap<String, Vec<String>>, default: &Features, active: Features, tested: &BTreeSet<String>) -> Features {
    let v = verified_features(table, default, active);
    let mut out: Features = default.iter().filter(|f| !tested.contains(*f)).cloned().collect();
    out.extend(v.into_iter().filter(|f| tested.contains(f)));
    out
}

/// Deterministic profile subdirectory under `work_dir` for a feature set.
/// Returns `None` when `active == default` (keeping the standard `djinn/`
/// layout 100% backwards-compatible).
pub fn profile_subdir(active: &Features, default: &Features) -> Option<String> {
    if active == default {
        return None;
    }
    if active.is_empty() {
        return Some("profiles/no-default-features".to_string());
    }
    let names: Vec<&str> = active.iter().filter(|f| f.as_str() != "default").map(|s| s.as_str()).collect();
    if names.is_empty() {
        Some("profiles/default".to_string())
    } else {
        Some(format!("profiles/{}", names.join("+")))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn feats(xs: &[&str]) -> Features {
        xs.iter().map(|s| s.to_string()).collect()
    }

    #[test]
    fn std_names_no_profile_when_it_is_the_no_std_opt_in() {
        let mut t: BTreeMap<String, Vec<String>> = BTreeMap::new();
        t.insert("default".into(), vec!["std".into(), "fast".into()]);
        t.insert("std".into(), vec![]);
        t.insert("fast".into(), vec![]);
        let def = resolve_features(&t, false, &[]);
        // `--no-default-features --features fast`: the default profile
        let nostd = verified_features(&t, &def, resolve_features(&t, true, &["fast".into()]));
        assert_eq!(profile_subdir(&nostd, &def), None);
        // `--no-default-features`: the profile of `std` alone
        let bare = verified_features(&t, &def, resolve_features(&t, true, &[]));
        assert_eq!(profile_subdir(&bare, &def).as_deref(), Some("profiles/std"));
        assert!(no_std_opt_in(&t));
        // a `std` that is not on by default is an ordinary feature
        t.insert("default".into(), vec!["fast".into()]);
        let def = resolve_features(&t, false, &[]);
        assert_eq!(verified_features(&t, &def, feats(&["fast"])), feats(&["fast"]));
        assert!(!no_std_opt_in(&t));
        t.remove("std");
        assert!(!no_std_opt_in(&t));
    }

    #[test]
    fn eval_feature_predicates() {
        let on = feats(&["cnsa1", "extra"]);
        let off = feats(&[]);
        let eval = |s: &str, f: &Features| eval_cfg_tokens(s.parse().unwrap(), Span::call_site(), f, CfgScope::Spec).unwrap();
        assert!(eval(r#"feature = "cnsa1""#, &on));
        assert!(!eval(r#"feature = "cnsa1""#, &off));
        assert!(eval(r#"not(feature = "cnsa1")"#, &off));
        assert!(!eval(r#"not(feature = "cnsa1")"#, &on));
        assert!(eval(r#"all(feature = "cnsa1", feature = "extra")"#, &on));
        assert!(!eval(r#"all(feature = "cnsa1", feature = "missing")"#, &on));
        assert!(eval(r#"all()"#, &off));
        assert!(!eval(r#"any()"#, &on));
        assert!(eval(r#"any(feature = "missing", feature = "cnsa1")"#, &on));
        // Malformed predicates are rejected rather than silently treated as false.
        let err = |s: &str, scope: CfgScope| eval_cfg_tokens(s.parse().unwrap(), Span::call_site(), &on, scope).unwrap_err().msg;
        assert!(err(r#"feature = 123"#, CfgScope::Spec).contains("string literal"));
        assert!(err(r#"not(feature = "a", feature = "b")"#, CfgScope::Spec).contains("exactly one"));
        assert!(err(r#"not()"#, CfgScope::Spec).contains("exactly one"));
    }

    #[test]
    fn non_feature_predicates_by_scope() {
        let on = feats(&["cnsa1"]);
        let eval = |s: &str, scope: CfgScope| eval_cfg_tokens(s.parse().unwrap(), Span::call_site(), &on, scope);
        // outside `djinn!`: test-only items are absent, a platform cannot be judged
        assert!(!eval("test", CfgScope::Item).unwrap());
        assert!(!eval("kani", CfgScope::Item).unwrap());
        assert!(eval("not(test)", CfgScope::Item).unwrap());
        assert!(eval("unix", CfgScope::Item).unwrap_err().msg.contains("cannot evaluate"));
        assert!(eval(r#"target_os = "linux""#, CfgScope::Item).unwrap_err().msg.contains("cannot evaluate"));
        assert!(eval(r#"not(target_pointer_width = "64")"#, CfgScope::Item).is_err());
        // inside: features only
        assert!(eval("test", CfgScope::Spec).unwrap_err().msg.contains("only `feature"));
        assert!(eval("unix", CfgScope::Spec).is_err());
        assert!(eval(r#"all(feature = "cnsa1", unix)"#, CfgScope::Spec).is_err());
    }

    #[test]
    fn cfg_attr_yielding_cfg_counts() {
        let attrs = syn::Attribute::parse_outer.parse_str(r#"#[cfg_attr(feature = "a", cfg(feature = "b"))]"#).unwrap();
        assert!(attrs_enabled(&attrs, &feats(&["a", "b"]), CfgScope::Spec).unwrap());
        assert!(!attrs_enabled(&attrs, &feats(&["a"]), CfgScope::Spec).unwrap());
        assert!(attrs_enabled(&attrs, &feats(&[]), CfgScope::Spec).unwrap());
        // and its predicate is spec-scoped wherever it stands
        let plat = syn::Attribute::parse_outer.parse_str(r#"#[cfg_attr(unix, ensures(r > 0))]"#).unwrap();
        assert!(attrs_enabled(&plat, &feats(&[]), CfgScope::Item).is_err());
        assert!(expand_cfg_attrs(&plat, &feats(&[])).is_err());
    }

    fn untested_features_select_no_profile() {
        let mut t: BTreeMap<String, Vec<String>> = BTreeMap::new();
        t.insert("default".into(), vec!["std".into()]);
        t.insert("std".into(), vec![]);
        t.insert("capi".into(), vec![]);
        t.insert("fast".into(), vec![]);
        let def = resolve_features(&t, false, &[]);
        let tested: BTreeSet<String> = ["fast".to_string()].into_iter().collect();
        // `capi` on top of the default: the default profile
        assert_eq!(profile_subdir(&profile_features(&t, &def, resolve_features(&t, false, &["capi".into()]), &tested), &def), None);
        // a tested feature still names its profile
        assert_eq!(profile_subdir(&profile_features(&t, &def, resolve_features(&t, false, &["fast".into(), "capi".into()]), &tested), &def).as_deref(), Some("profiles/fast+std"));
    }

    #[test]
    #[test]
    fn resolve_and_profile_subdir() {
        let mut tbl = BTreeMap::new();
        tbl.insert("default".into(), vec!["cnsa1".into()]);
        tbl.insert("cnsa1".into(), vec!["dep:other".into()]);
        tbl.insert("extra".into(), vec!["cnsa1".into()]);

        let def = resolve_features(&tbl, false, &[]);
        assert_eq!(def, feats(&["cnsa1"]));
        assert_eq!(profile_subdir(&def, &def), None);

        let same_as_def = resolve_features(&tbl, true, &["cnsa1".into()]);
        assert_eq!(same_as_def, def);
        assert_eq!(profile_subdir(&same_as_def, &def), None);

        let none = resolve_features(&tbl, true, &[]);
        assert!(none.is_empty());
        assert_eq!(profile_subdir(&none, &def).as_deref(), Some("profiles/no-default-features"));

        let extra = resolve_features(&tbl, true, &["extra".into()]);
        assert_eq!(extra, feats(&["cnsa1", "extra"]));
        assert_eq!(profile_subdir(&extra, &def).as_deref(), Some("profiles/cnsa1+extra"));

        // a dependency's feature is Cargo's business, not a profile of ours
        let dep = resolve_features(&tbl, false, &["serde/std,dep:serde".into()]);
        assert_eq!(dep, def);
        assert_eq!(profile_subdir(&dep, &def), None);
        assert!(undeclared_features(&tbl, &["serde/std".into()]).is_empty());
        assert_eq!(undeclared_features(&tbl, &["extra typo".into()]), vec!["typo".to_string()]);
    }

    #[test]
    fn feature_table_adds_implicit_optional_dependencies() {
        let manifest: toml::Value = toml::from_str(
            r#"
[features]
default = ["serde"]
json = ["dep:serde_json"]

[dependencies]
serde = { version = "1", optional = true }
serde_json = { version = "1", optional = true }
log = "0.4"

[build-dependencies]
cc = { version = "1", optional = true }

[target.'cfg(unix)'.dependencies]
libc = { version = "0.2", optional = true }
"#,
        )
        .unwrap();
        let tbl = feature_table(&manifest);
        assert_eq!(tbl.keys().cloned().collect::<Vec<_>>(), vec!["cc", "default", "json", "libc", "serde"]);
        assert_eq!(tbl["serde"], vec!["dep:serde".to_string()]);
        // the default build and what `build.rs` reports for it name the same profile
        let def = resolve_features(&tbl, false, &[]);
        assert_eq!(def, feats(&["serde"]));
        std::env::set_var("DJINN_ACTIVE_FEATURES", "serde");
        let from_env = features_from_cargo_env(&tbl.keys().cloned().collect()).unwrap();
        std::env::remove_var("DJINN_ACTIVE_FEATURES");
        assert_eq!(from_env, def);
        assert_eq!(profile_subdir(&from_env, &def), None);
        assert!(features_from_cargo_env(&BTreeSet::new()).is_none());
    }

    #[test]
    fn parse_program_filters_cfg_and_cfg_attr() {
        let src = r#"
use djinn::djinn;

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Suite {
    Cnsa2,
    #[cfg(feature = "cnsa1")]
    Cnsa1,
}

pub const ID2: &[u8] = b"\x01\x02";
#[cfg(feature = "cnsa1")]
pub const ID1: &[u8] = b"\x03\x04";

djinn! {
    #[cfg(feature = "cnsa1")]
    pub rel other(s: Suite) -> t: Suite {
        match s {
            Suite::Cnsa2 => { t == Suite::Cnsa1; }
            Suite::Cnsa1 => { t == Suite::Cnsa2; }
        }
    }

    #[ensures(r == (s == Suite::Cnsa2 && a == ID2 || true))]
    #[cfg_attr(feature = "cnsa1", ensures(a == ID1 => (r == (s == Suite::Cnsa1))))]
    pub fn check(s: Suite, a: &[u8]) -> r: bool {
        match s {
            Suite::Cnsa2 => { r == (a == ID2); }
            #[cfg(feature = "cnsa1")]
            Suite::Cnsa1 => { r == (a == ID1); }
        }
    }
}
"#;
        // Full build (cnsa1 on)
        let full = crate::parse_program_with_features(src, &feats(&["cnsa1"])).unwrap();
        assert_eq!(full.types.enums["Suite"].variants.len(), 2);
        assert!(full.types.consts.contains_key("ID1"));
        assert_eq!(full.decls.len(), 2);
        let check_full = full.decls.iter().find(|d| d.name == "check").unwrap();
        assert_eq!(check_full.ensures.len(), 2);

        // cnsa2-only build (cnsa1 off)
        let cnsa2 = crate::parse_program_with_features(src, &feats(&[])).unwrap();
        assert_eq!(cnsa2.types.enums["Suite"].variants.len(), 1);
        assert_eq!(cnsa2.types.enums["Suite"].variants[0].name, "Cnsa2");
        assert!(!cnsa2.types.consts.contains_key("ID1"));
        assert_eq!(cnsa2.decls.len(), 1);
        // Both feature shapes lower cleanly to Lean.
        let full_lowered = crate::lower_program(&full).unwrap();
        assert_eq!(full_lowered.len(), 2);
        let cnsa2_lowered = crate::lower_program(&cnsa2).unwrap();
        assert_eq!(cnsa2_lowered.len(), 1);
    }

    #[test]
    fn cfg_filters_struct_fields_statements_blocks_and_disabled_signatures() {
        let src = r#"
use djinn::djinn;

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Pair {
    pub a: u32,
    #[cfg(feature = "extra")]
    pub b: u32,
}

#[cfg(feature = "extra")]
pub fn extra_helper(x: u32) -> u32 { x }

djinn! {
    #[cfg(feature = "extra")]
    pub fn only_extra(x: UnsupportedWhenOff) -> r: u32 {
        r == 0;
    }

    #[cfg_attr(feature = "extra", requires(p.b > 0))]
    #[cfg_attr(feature = "extra", cfg_attr(feature = "strict", ensures(r > 0)))]
    pub fn pick(p: Pair) -> r: u32 {
        #[cfg(not(feature = "extra"))]
        r == p.a;
        #[cfg(feature = "extra")]
        r == extra_helper(p.b);
    }
}

#[cfg(feature = "extra")]
djinn! {
    pub fn extra_block_fn(x: u32) -> r: u32 {
        r == x;
    }
}
"#;
        // Without `extra`: `only_extra` (with an unsupported type) and the second
        // `djinn!` block are skipped cleanly; `Pair` has only field `a`.
        let off = crate::parse_program_with_features(src, &feats(&[])).unwrap();
        assert_eq!(off.types.structs["Pair"].fields.len(), 1);
        assert!(!off.types.ambient.contains_key("extra_helper"));
        assert_eq!(off.decls.len(), 1);
        assert_eq!(off.decls[0].name, "pick");
        assert!(off.decls[0].requires.is_empty());
        assert!(off.decls[0].ensures.is_empty());
        assert!(crate::lower_program(&off).is_ok());

        // With `extra` + `strict`: nested `cfg_attr` activates both `requires` and `ensures`.
        let on = crate::parse_program_with_features(src, &feats(&["extra", "strict"])).unwrap();
        assert_eq!(on.types.structs["Pair"].fields.len(), 2);
        assert!(on.types.ambient.contains_key("extra_helper"));
        let pick = on.decls.iter().find(|d| d.name == "pick").unwrap();
        assert_eq!(pick.requires.len(), 1);
        assert_eq!(pick.ensures.len(), 1);
        assert!(on.decls.iter().any(|d| d.name == "extra_block_fn"));
    }

    #[test]
    fn spec_rejects_what_it_cannot_judge() {
        let on = feats(&["x"]);
        let err = |src: &str| crate::parse_program_with_features(src, &on).unwrap_err().msg;
        // a platform condition inside `djinn!`, on a declaration, a statement, an arm
        assert!(err("djinn! { #[cfg(unix)] pub fn f(x: u32) -> r: u32 { r == x; } }").contains("cannot evaluate"));
        assert!(err("djinn! { pub fn f(x: u32) -> r: u32 { #[cfg(unix)] r == x; } }").contains("cannot evaluate"));
        assert!(err("djinn! { pub fn f(x: bool) -> r: u32 { match x { #[cfg(target_os = \"linux\")] true => r == 1, false => r == 0 } } }").contains("cannot evaluate"));
        // ... and in a `cfg_attr`, which would otherwise drop a spec quietly
        assert!(err("djinn! { #[cfg_attr(unix, ensures(r == x))] pub fn f(x: u32) -> r: u32 { r == x; } }").contains("cannot evaluate"));
        // a typo, or any attribute but `cfg`, on a statement or an arm
        assert!(err("djinn! { pub fn f(x: u32) -> r: u32 { #[cgf(feature = \"x\")] r == x; } }").contains("unknown attribute on a statement"));
        assert!(err("djinn! { pub fn f(x: u32) -> r: u32 { #[cfg_attr(feature = \"x\", cfg(feature = \"y\"))] r == x; } }").contains("unknown attribute on a statement"));
        assert!(err("djinn! { pub fn f(x: bool) -> r: u32 { match x { #[allow(unused)] true => r == 1, false => r == 0 } } }").contains("unknown attribute on a `match` arm"));
        // outside the block: a platform `const` is an error, a test-only one is absent
        assert!(err("#[cfg(unix)] pub const K: u32 = 1;\ndjinn! { pub fn f(x: u32) -> r: u32 { r == x; } }").contains("cannot evaluate"));
        let p = crate::parse_program_with_features("#[cfg(test)] pub const K: u32 = 1;\ndjinn! { pub fn f(x: u32) -> r: u32 { r == x; } }", &on).unwrap();
        assert!(!p.types.consts.contains_key("K"));
        // `cfg_attr` yielding a `cfg` on a declaration
        let p = crate::parse_program_with_features("djinn! { #[cfg_attr(feature = \"x\", cfg(feature = \"y\"))] pub fn f(x: u32) -> r: u32 { r == x; } }", &on).unwrap();
        assert!(p.decls.is_empty());
    }
}
