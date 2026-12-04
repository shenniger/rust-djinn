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

/// Evaluate a parsed `#[cfg(...)]` predicate (`feature = "..."`, `not(...)`,
/// `all(...)`, `any(...)`). Non-feature predicates (e.g. `test`, `kani`,
/// `target_os = ...`) evaluate to `false` so specification parsing skips
/// test/Kani/platform-only items. Malformed `feature`/`not`/`all`/`any`
/// predicates return a parse error.
pub fn eval_cfg_meta(meta: &syn::Meta, features: &Features) -> Result<bool> {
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
                    if !eval_cfg_meta(m, features)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            } else if ml.path.is_ident("any") {
                for m in &metas {
                    if eval_cfg_meta(m, features)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            } else {
                if metas.len() != 1 {
                    return Err(Error::new(ml.span(), "`not(...)` in `#[cfg(..)]` expects exactly one predicate"));
                }
                Ok(!eval_cfg_meta(&metas[0], features)?)
            }
        }
        syn::Meta::Path(_) | syn::Meta::NameValue(_) | syn::Meta::List(_) => Ok(false),
    }
}

/// Evaluate `#[cfg(<tokens>)]`.
pub fn eval_cfg_tokens(tokens: TokenStream, _span: Span, features: &Features) -> Result<bool> {
    let meta: syn::Meta = syn::parse2(tokens).map_err(|e| Error::new(e.span(), format!("invalid `#[cfg(..)]`: {e}")))?;
    eval_cfg_meta(&meta, features)
}

/// Are all `#[cfg(...)]` attributes in `attrs` satisfied under `features`?
pub fn attrs_enabled(attrs: &[syn::Attribute], features: &Features) -> Result<bool> {
    for attr in attrs {
        if attr.path().is_ident("cfg") {
            let syn::Meta::List(ml) = &attr.meta else {
                return Err(Error::new(attr.span(), "expected `#[cfg(..)]`"));
            };
            if !eval_cfg_tokens(ml.tokens.clone(), attr.span(), features)? {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

/// Expand `#[cfg_attr(pred, a1, a2, ...)]` under `features` and drop `#[cfg(..)]`
/// attributes, leaving all remaining attributes in order.
pub fn expand_cfg_attrs(attrs: &[syn::Attribute], features: &Features) -> Result<Vec<syn::Attribute>> {
    let mut out = Vec::new();
    for attr in attrs {
        if attr.path().is_ident("cfg") {
            continue;
        }
        if attr.path().is_ident("cfg_attr") {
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
            if eval_cfg_meta(&pred, features)? {
                let mut inner_attrs = Vec::new();
                for m in it {
                    let sp = m.span();
                    let ts = quote_spanned! { sp => #[#m] };
                    let parsed = syn::Attribute::parse_outer
                        .parse2(ts)
                        .map_err(|e| Error::new(e.span(), format!("invalid attribute inside `#[cfg_attr]`: {e}")))?;
                    inner_attrs.extend(parsed);
                }
                out.extend(expand_cfg_attrs(&inner_attrs, features)?);
            }
            continue;
        }
        out.push(attr.clone());
    }
    Ok(out)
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

/// Resolve active Cargo features from a crate's `[features]` table, matching
/// Cargo's `--no-default-features` and `--features` semantics for intra-crate
/// features.
pub fn resolve_features(table: &BTreeMap<String, Vec<String>>, no_default: bool, extra: &[String]) -> Features {
    let mut active = Features::new();
    let mut queue: Vec<String> = Vec::new();
    if !no_default && table.contains_key("default") {
        queue.push("default".to_string());
    }
    for f in extra {
        for part in f.split([',', ' ']) {
            let p = part.trim();
            if !p.is_empty() {
                queue.push(p.to_string());
            }
        }
    }
    while let Some(f) = queue.pop() {
        if !active.insert(f.clone()) {
            continue;
        }
        if let Some(deps) = table.get(&f) {
            for d in deps {
                // Only intra-crate features (skip `dep:foo`, `crate/feat`, `crate?/feat`).
                if !d.contains(':') && !d.contains('/') && table.contains_key(d) {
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

/// Read the active Cargo features of the crate currently being compiled.
/// Prefers `DJINN_ACTIVE_FEATURES` (forwarded from `build.rs` via
/// `cargo:rustc-env`, since Cargo sets `CARGO_FEATURE_*` for build scripts
/// rather than proc macros), falling back to `CARGO_FEATURE_*` directly.
pub fn features_from_cargo_env(declared: &BTreeSet<String>) -> Features {
    let mut norm_to_name: BTreeMap<String, String> = BTreeMap::new();
    for name in declared {
        let norm = name.to_ascii_lowercase().replace('-', "_");
        norm_to_name.insert(norm, name.clone());
    }
    let mut active = Features::new();
    if let Ok(val) = std::env::var("DJINN_ACTIVE_FEATURES") {
        for part in val.split(',') {
            let p = part.trim();
            if p.is_empty() || p == "default" {
                continue;
            }
            let norm = p.to_ascii_lowercase().replace('-', "_");
            if let Some(orig) = norm_to_name.get(&norm) {
                active.insert(orig.clone());
            } else {
                active.insert(p.to_string());
            }
        }
        active.remove("default");
        return active;
    }
    for (k, v) in std::env::vars() {
        if let Some(suffix) = k.strip_prefix("CARGO_FEATURE_") {
            if v.is_empty() || v == "0" || suffix == "DEFAULT" {
                continue;
            }
            let norm = suffix.to_ascii_lowercase();
            if let Some(orig) = norm_to_name.get(&norm) {
                active.insert(orig.clone());
            } else {
                active.insert(norm);
            }
        }
    }
    active.remove("default");
    active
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
    fn eval_feature_predicates() {
        let on = feats(&["cnsa1", "extra"]);
        let off = feats(&[]);
        let eval = |s: &str, f: &Features| eval_cfg_tokens(s.parse().unwrap(), Span::call_site(), f).unwrap();
        assert!(eval(r#"feature = "cnsa1""#, &on));
        assert!(!eval(r#"feature = "cnsa1""#, &off));
        assert!(eval(r#"not(feature = "cnsa1")"#, &off));
        assert!(!eval(r#"not(feature = "cnsa1")"#, &on));
        assert!(eval(r#"all(feature = "cnsa1", feature = "extra")"#, &on));
        assert!(!eval(r#"all(feature = "cnsa1", feature = "missing")"#, &on));
        assert!(eval(r#"all()"#, &off));
        assert!(!eval(r#"any()"#, &on));
        assert!(eval(r#"any(feature = "missing", feature = "cnsa1")"#, &on));
        assert!(!eval(r#"test"#, &on));
        assert!(!eval(r#"target_os = "linux""#, &on));
        // Malformed predicates are rejected rather than silently treated as false.
        assert!(eval_cfg_tokens(r#"feature = 123"#.parse().unwrap(), Span::call_site(), &on).is_err());
        assert!(eval_cfg_tokens(r#"not(feature = "a", feature = "b")"#.parse().unwrap(), Span::call_site(), &on).is_err());
        assert!(eval_cfg_tokens(r#"not()"#.parse().unwrap(), Span::call_site(), &on).is_err());
    }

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
}
