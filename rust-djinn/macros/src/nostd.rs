//! `no_std` (core + alloc) builds of the verified files, without touching them.
//!
//! A crate opts in by declaring a cargo feature `std` (on by default) and writing
//! `#![cfg_attr(not(feature = "std"), no_std)]` + `extern crate alloc;` in its root. The
//! specification and solution files name `Vec`, `vec!`, `String`, `format!`, `Box`, … through the
//! std prelude, which a `no_std` crate does not have. With `std` on (the default, and every build
//! `cargo djinn` verifies or Charon translates) nothing here runs: the files compile in place,
//! exactly as before. `std` names no feature profile (`djinn_syntax::cfg::verified_features`): the
//! build without it reads the verified profile's files. With `std` off, `djinn::solution!()` and `djinn::no_std_mod!(..)` include
//! the same files as inline modules instead, read and re-emitted token for token, with only:
//! - `use alloc::{vec, vec::Vec, string::{String, ToString}, format, boxed::Box, borrow::ToOwned};`
//!   (minus any name the module already declares or imports) at the top of every module, inline
//!   ones included (`mod zfold { .. }`), since a parent's `use` does not reach a child module;
//! - `std::` paths spelled `alloc::` (vec, string, boxed, borrow, rc, collections, fmt, slice, str,
//!   format) or `core::` (everything else), outside `djinn! { .. }` blocks;
//! - `const _: &[u8] = include_bytes!("<file>");` per file read, so cargo rebuilds when one changes.
//!
//! Nothing is written to disk and the original files stay the ones the evidence gate fingerprints.

use proc_macro2::{Group, Ident, TokenStream, TokenTree};
use quote::quote;
use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};

/// The std-prelude names a verified file may use that live in `alloc`, with their import paths.
const PRELUDE: &[(&str, &str)] = &[
    ("vec", "alloc::vec"),
    ("Vec", "alloc::vec::Vec"),
    ("String", "alloc::string::String"),
    ("ToString", "alloc::string::ToString"),
    ("format", "alloc::format"),
    ("Box", "alloc::boxed::Box"),
    ("ToOwned", "alloc::borrow::ToOwned"),
];

/// `std::<m>` modules that `alloc` provides (re-exporting `core`'s part where there is one).
const ALLOC_MODULES: &[&str] = &["vec", "string", "boxed", "borrow", "rc", "collections", "fmt", "slice", "str", "format"];

/// Whether the crate opts in to `no_std` builds (`djinn_syntax::cfg::no_std_opt_in`: its
/// `Cargo.toml` declares a cargo feature `std`, on by default).
pub(crate) fn declares_std(manifest_dir: &Path) -> bool {
    let Ok(text) = fs::read_to_string(manifest_dir.join("Cargo.toml")) else { return false };
    let Ok(toml) = toml::from_str::<toml::Value>(&text) else { return false };
    djinn_syntax::cfg::no_std_opt_in(&djinn_syntax::cfg::feature_table(&toml))
}

/// The directory of the crate root (`[lib] path`, default `src/lib.rs`).
pub(crate) fn lib_dir(manifest_dir: &Path) -> PathBuf {
    let path = fs::read_to_string(manifest_dir.join("Cargo.toml"))
        .ok()
        .and_then(|t| toml::from_str::<toml::Value>(&t).ok())
        .and_then(|t| t.get("lib").and_then(|l| l.get("path")).and_then(|p| p.as_str()).map(|s| s.to_string()))
        .unwrap_or_else(|| "src/lib.rs".into());
    manifest_dir.join(path).parent().map(|p| p.to_path_buf()).unwrap_or_else(|| manifest_dir.join("src"))
}

/// `attrs vis mod name { <file and its out-of-line children, inlined, with the alloc prelude> }`.
/// `file` is the module's root file; `mod_rs` whether its children live beside it (`mod.rs`, or a
/// file named by `#[path]`) rather than in a directory named after it.
pub(crate) fn inline_module(attrs: TokenStream, vis: TokenStream, name: &Ident, file: &Path, mod_rs: bool) -> TokenStream {
    let mut files = Vec::new();
    let body = match load_file(file, mod_rs, &mut files) {
        Ok(b) => b,
        Err(e) => {
            let msg = format!("djinn (no_std build): {e}");
            return quote! { compile_error!(#msg); };
        }
    };
    let track: Vec<TokenStream> = files
        .iter()
        .map(|f| {
            let p = f.to_string_lossy().into_owned();
            quote! { const _: &[u8] = include_bytes!(#p); }
        })
        .collect();
    let (inner, items) = body;
    let out = quote! {
        #attrs
        #vis mod #name {
            #(#inner)*
            #(#items)*
            #(#track)*
        }
    };
    rename_std(out)
}

type Body = (Vec<syn::Attribute>, Vec<syn::Item>);

/// A file's inner attributes and items: out-of-line child modules inlined, the prelude added.
fn load_file(file: &Path, mod_rs: bool, files: &mut Vec<PathBuf>) -> Result<Body, String> {
    let text = fs::read_to_string(file).map_err(|e| format!("{}: {e}", file.display()))?;
    let parsed = syn::parse_file(&text).map_err(|e| format!("{}: {e}", file.display()))?;
    files.push(file.to_path_buf());
    let file_dir = file.parent().map(|p| p.to_path_buf()).unwrap_or_default();
    let mod_dir = if mod_rs {
        file_dir.clone()
    } else {
        file_dir.join(file.file_stem().map(|s| s.to_string_lossy().into_owned()).unwrap_or_default())
    };
    let mut items = parsed.items;
    process_items(&mut items, &file_dir, &mod_dir, files)?;
    Ok((parsed.attrs, items))
}

/// Inline every out-of-line `mod x;` of `items` (resolved from `mod_dir`, or from `path_base` for
/// `#[path]`), recurse into inline modules, and put the prelude in front.
fn process_items(items: &mut Vec<syn::Item>, path_base: &Path, mod_dir: &Path, files: &mut Vec<PathBuf>) -> Result<(), String> {
    for it in items.iter_mut() {
        let syn::Item::Mod(m) = it else { continue };
        let name = m.ident.to_string();
        let path_attr = m.attrs.iter().find_map(|a| match &a.meta {
            syn::Meta::NameValue(nv) if nv.path.is_ident("path") => match &nv.value {
                syn::Expr::Lit(syn::ExprLit { lit: syn::Lit::Str(s), .. }) => Some(s.value()),
                _ => None,
            },
            _ => None,
        });
        match &mut m.content {
            Some((_, sub)) => {
                // an inline module: its children live in `<mod_dir>/<name>/`, its `#[path]`s too
                let dir = match &path_attr {
                    Some(p) => mod_dir.join(p),
                    None => mod_dir.join(&name),
                };
                process_items(sub, &dir, &dir, files)?;
            }
            None => {
                let (file, mod_rs) = match &path_attr {
                    Some(p) => (path_base.join(p), true),
                    None => {
                        let a = mod_dir.join(format!("{name}.rs"));
                        let b = mod_dir.join(&name).join("mod.rs");
                        if a.is_file() {
                            (a, false)
                        } else if b.is_file() {
                            (b, true)
                        } else {
                            // not there (a cfg'd-out module, say): left as it is
                            continue;
                        }
                    }
                };
                let (inner, sub) = load_file(&file, mod_rs, files)?;
                m.attrs.retain(|a| !a.path().is_ident("path"));
                for mut a in inner {
                    a.style = syn::AttrStyle::Inner(Default::default());
                    m.attrs.push(a);
                }
                m.content = Some((Default::default(), sub));
                m.semi = None;
            }
        }
    }
    let declared = declared_names(items);
    let mut prelude: Vec<syn::Item> = PRELUDE
        .iter()
        .filter(|(n, _)| !declared.contains(*n))
        .map(|(_, p)| {
            let path: syn::Path = syn::parse_str(p).expect("prelude path");
            syn::parse_quote! { #[allow(unused_imports)] use #path; }
        })
        .collect();
    prelude.append(items);
    *items = prelude;
    Ok(())
}

/// The names a module's items declare or import (whose prelude import would clash).
fn declared_names(items: &[syn::Item]) -> BTreeSet<String> {
    fn leaves(t: &syn::UseTree, last: Option<&Ident>, out: &mut BTreeSet<String>) {
        match t {
            syn::UseTree::Path(p) => leaves(&p.tree, Some(&p.ident), out),
            syn::UseTree::Name(n) if n.ident == "self" => {
                if let Some(l) = last {
                    out.insert(l.to_string());
                }
            }
            syn::UseTree::Name(n) => {
                out.insert(n.ident.to_string());
            }
            syn::UseTree::Rename(r) => {
                out.insert(r.rename.to_string());
            }
            syn::UseTree::Glob(_) => {}
            syn::UseTree::Group(g) => g.items.iter().for_each(|x| leaves(x, last, out)),
        }
    }
    let mut out = BTreeSet::new();
    for it in items {
        let id = match it {
            syn::Item::Use(u) => {
                leaves(&u.tree, None, &mut out);
                None
            }
            syn::Item::Fn(f) => Some(&f.sig.ident),
            syn::Item::Struct(s) => Some(&s.ident),
            syn::Item::Enum(e) => Some(&e.ident),
            syn::Item::Union(u) => Some(&u.ident),
            syn::Item::Type(t) => Some(&t.ident),
            syn::Item::Trait(t) => Some(&t.ident),
            syn::Item::TraitAlias(t) => Some(&t.ident),
            syn::Item::Const(c) => Some(&c.ident),
            syn::Item::Static(s) => Some(&s.ident),
            syn::Item::Mod(m) => Some(&m.ident),
            syn::Item::Macro(m) => m.ident.as_ref(),
            syn::Item::ExternCrate(e) => Some(e.rename.as_ref().map(|(_, r)| r).unwrap_or(&e.ident)),
            _ => None,
        };
        if let Some(i) = id {
            out.insert(i.to_string());
        }
    }
    out
}

/// `std :: m` → `alloc :: m` / `core :: m`, everywhere but inside `djinn! { .. }` (whose tokens
/// the build gate compares with the verified ones).
fn rename_std(ts: TokenStream) -> TokenStream {
    let toks: Vec<TokenTree> = ts.into_iter().collect();
    let mut out = Vec::with_capacity(toks.len());
    let colons = |i: usize| matches!((toks.get(i), toks.get(i + 1)), (Some(TokenTree::Punct(a)), Some(TokenTree::Punct(b))) if a.as_char() == ':' && b.as_char() == ':');
    // `m::std::x` goes through a module named `std` and stays; `::std::x` is the crate, a global
    // path: nothing, a punctuation or a keyword (`use ::std::..`, `impl ::std::..`) before its `::`
    let global = |i: usize| match i.checked_sub(1).map(|j| &toks[j]) {
        None | Some(TokenTree::Punct(_)) => true,
        Some(TokenTree::Ident(w)) => matches!(w.to_string().as_str(), "use" | "impl" | "as" | "dyn" | "in" | "for" | "where" | "mut" | "ref" | "return" | "else" | "move" | "let" | "box" | "pub"),
        Some(_) => false,
    };
    for i in 0..toks.len() {
        match &toks[i] {
            TokenTree::Ident(id) if id == "std" && colons(i + 1) && !(i >= 2 && colons(i - 2) && !global(i - 2)) => {
                let next = match toks.get(i + 3) {
                    Some(TokenTree::Ident(n)) => n.to_string(),
                    _ => String::new(),
                };
                let to = if ALLOC_MODULES.contains(&next.as_str()) { "alloc" } else { "core" };
                out.push(TokenTree::Ident(Ident::new(to, id.span())));
            }
            TokenTree::Group(g) => {
                let in_djinn = i >= 2
                    && matches!(&toks[i - 1], TokenTree::Punct(p) if p.as_char() == '!')
                    && matches!(&toks[i - 2], TokenTree::Ident(d) if d == "djinn");
                let inner = if in_djinn { g.stream() } else { rename_std(g.stream()) };
                let mut ng = Group::new(g.delimiter(), inner);
                ng.set_span(g.span());
                out.push(TokenTree::Group(ng));
            }
            t => out.push(t.clone()),
        }
    }
    out.into_iter().collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn renamed(src: &str) -> String {
        rename_std(src.parse::<TokenStream>().unwrap()).to_string().split_whitespace().collect()
    }

    #[test]
    fn std_paths_are_renamed_global_ones_too() {
        assert_eq!(renamed("std::vec::Vec<u8>"), "alloc::vec::Vec<u8>");
        assert_eq!(renamed("let v: ::std::vec::Vec<u8> = ::std::vec::Vec::new();"), "letv:::alloc::vec::Vec<u8>=::alloc::vec::Vec::new();");
        assert_eq!(renamed("use ::std::cmp::max;"), "use::core::cmp::max;");
        assert_eq!(renamed("impl ::std::fmt::Display for T {}"), "impl::alloc::fmt::DisplayforT{}");
        assert_eq!(renamed("fn f() -> ::std::string::String { x }"), "fnf()->::alloc::string::String{x}");
        // a path through a module named `std`, and a `djinn!` block, stay
        assert_eq!(renamed("my::std::thing()"), "my::std::thing()");
        assert_eq!(renamed("djinn! { std::cmp::max(a, b) }"), "djinn!{std::cmp::max(a,b)}");
    }
}
