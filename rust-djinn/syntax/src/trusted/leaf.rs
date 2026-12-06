//! Leaves: one constraint of a specification as a Rust function.
//!
//! TRUSTED. A leaf is a `pub fn` the `djinn!` macro emits next to the block,
//! over the variables in scope at the constraint, returning the constraint's
//! `bool` (or a value, for the expressions the structural lowering binds:
//! loop bounds, `match` scrutinees, `decreases` measures). Charon and Aeneas
//! translate it, and `Spec.lean` states `leaf … = ok true`. So the meaning of
//! an expression is Rust's, as Aeneas models it, with two amendments the
//! printer makes through the *ghost* module it also emits:
//!
//! - integers are mathematical: every arithmetic operand is converted to the
//!   ghost `Int` (`of_u32`, ..), whose operations never overflow; `/` and `%`
//!   are the Euclidean operations `Spec.lean` always used, and fail on zero;
//!   a cast between integer types is the identity on the value; comparisons
//!   are on the values;
//! - partial operations fail where today's `wf` guards them: an index out of
//!   range, a slice out of bounds, a negative exponent, `unwrap` of `None`,
//!   `first`/`last` of an empty sequence, a value that does not fit the
//!   machine type it is converted to. A failed leaf admits no output.
//!
//! Calls of other declarations go through a *dictionary*: one trait per
//! callee (`DjinnRel_<block>_<g>`), a parameter of the leaf; `Spec.lean`
//! instantiates it with a selection function of the callee's relation
//! (`spec`). Ambient functions are called directly: their Aeneas model is
//! their meaning, as before. Quantifiers (`for`, `some`, `.iter().all(..)`,
//! `x in domain(f)`, ..) are never inside a leaf: `spec` binds their values as
//! extra parameters (`atoms`).
//!
//! The ghost items are opaque to Charon (`--opaque`); `ghost_models` gives
//! each its one-line Lean meaning.

use crate::ast::*;
use crate::types::rust_type;
use proc_macro2::{Ident, Literal, Span, TokenStream};
use quote::{format_ident, quote};
use std::collections::HashMap;

/// A parameter of a leaf: a specification variable in scope, with its
/// specification type. Printed as `name: <rust_param_ty>`.
#[derive(Clone, Debug)]
pub struct LeafParam {
    pub name: String,
    pub ty: RType,
}

/// What a leaf returns.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LeafRet {
    Bool,
    Value(RType),
}

/// One leaf, as both the macro (Rust) and `spec` (Lean) see it.
#[derive(Clone, Debug)]
pub struct Leaf {
    /// `djinn_leaf_<decl>_<k>`
    pub name: String,
    /// The block the leaf belongs to (ghost module and traits).
    pub block: String,
    /// The callees the body calls through dictionaries, in order: dictionary
    /// parameter `k` is `__d<k>: &R<k>` with `R<k>: DjinnRel_<block>_<callee>`.
    pub dicts: Vec<String>,
    pub params: Vec<LeafParam>,
    pub body: Expr,
    pub ret: LeafRet,
}

/// The signature of a callee a leaf may call through a dictionary.
#[derive(Clone, Debug)]
pub struct CalleeSig {
    pub inputs: Vec<(String, RType)>,
    pub output: RType,
}

/// A declaration's name as part of a Rust identifier: a Djinn dependency's
/// `dep::f` is `dep__f`.
fn ident_part(n: &str) -> String {
    n.replace("::", "__")
}

pub fn ghost_mod_name(block: &str) -> String {
    format!("djinn_ghost_{}", ident_part(block))
}

pub fn trait_name(block: &str, callee: &str) -> String {
    format!("DjinnRel_{}_{}", ident_part(block), ident_part(callee))
}

pub fn leaf_name(decl: &str, k: usize) -> String {
    format!("djinn_leaf_{}_{k}", ident_part(decl))
}

fn ident(s: &str) -> Ident {
    Ident::new(s, Span::call_site())
}

fn int_suffix(signed: bool, bits: u32) -> String {
    format!("{}{}", if signed { "i" } else { "u" }, if bits == 0 { "size".to_string() } else { bits.to_string() })
}

/// The Rust type of a leaf parameter of specification type `t`: scalars by
/// value, sequences as `&[T]`, everything else by shared reference, `int` as
/// the ghost `Int`.
pub fn rust_param_ty(t: &RType, ghost: &TokenStream) -> TokenStream {
    match t {
        RType::MathInt => quote! { #ghost::Z },
        RType::Int { .. } | RType::Bool | RType::Char | RType::Unit => owned_ty(t, ghost),
        RType::Seq(_, SeqKind::Str) => quote! { &'a str },
        RType::Seq(_, SeqKind::String) => quote! { &'a String },
        RType::Seq(e, _) => {
            let et = owned_ty(e, ghost);
            quote! { &'a [#et] }
        }
        _ => {
            let o = owned_ty(t, ghost);
            quote! { &'a #o }
        }
    }
}

/// The Rust type of an owned value of specification type `t` (a trait's
/// output, a leaf's value): `Vec<T>` for every sequence but `&str`.
pub fn owned_ty(t: &RType, ghost: &TokenStream) -> TokenStream {
    match t {
        RType::MathInt => quote! { #ghost::Z },
        RType::Seq(_, SeqKind::Str) => quote! { &'a str },
        RType::Seq(e, SeqKind::Slice) => {
            let et = owned_ty(e, ghost);
            quote! { Vec<#et> }
        }
        RType::Seq(e, SeqKind::Array(_)) => {
            let et = owned_ty(e, ghost);
            quote! { Vec<#et> }
        }
        RType::Option(e) => {
            let et = owned_ty(e, ghost);
            quote! { Option<#et> }
        }
        RType::Result(a, b) => {
            let (at, bt) = (owned_ty(a, ghost), owned_ty(b, ghost));
            quote! { Result<#at, #bt> }
        }
        RType::Map(k, v) => {
            let (kt, vt) = (owned_ty(k, ghost), owned_ty(v, ghost));
            quote! { HashMap<#kt, #vt> }
        }
        _ => {
            let s = rust_type(t);
            s.parse().unwrap_or_else(|_| quote! { () })
        }
    }
}

/// Does a value of this type live behind a reference in a leaf?
fn by_ref(t: &RType) -> bool {
    !matches!(t, RType::MathInt | RType::Int { .. } | RType::Bool | RType::Char | RType::Unit)
}

/// Element type of a sequence (bytes for strings).
fn elem_of(t: &RType) -> Option<RType> {
    match t {
        RType::Seq(_, SeqKind::Str | SeqKind::String) => Some(RType::Int { signed: false, bits: 8 }),
        RType::Seq(e, _) => Some((**e).clone()),
        _ => None,
    }
}

/// The printer of one leaf's body.
pub struct Printer<'a> {
    pub prog: &'a Program,
    pub callees: &'a HashMap<String, CalleeSig>,
    pub leaf: &'a Leaf,
    ghost: TokenStream,
}

type R<T> = Result<T>;

fn err<T>(span: Span, msg: impl Into<String>) -> R<T> {
    Err(Error::new(span, msg))
}

impl<'a> Printer<'a> {
    pub fn new(prog: &'a Program, callees: &'a HashMap<String, CalleeSig>, leaf: &'a Leaf) -> Self {
        let g = ident(&ghost_mod_name(&leaf.block));
        Printer { prog, callees, leaf, ghost: quote! { #g } }
    }

    fn var_ty(&self, v: &str) -> Option<RType> {
        if let Some(p) = self.leaf.params.iter().find(|p| p.name == v) {
            return Some(p.ty.clone());
        }
        self.prog.types.consts.get(v).map(|c| c.ty.clone())
    }

    /// The specification type of an expression.
    pub fn ty_of(&self, e: &Expr) -> R<RType> {
        use ExprKind as K;
        let num = RType::MathInt;
        Ok(match &e.kind {
            K::Int(_) => num,
            K::Bool(_) => RType::Bool,
            K::Char(_) => RType::Char,
            K::Str(_) => RType::Seq(Box::new(RType::Int { signed: false, bits: 8 }), SeqKind::Slice),
            K::Var(v) => self.var_ty(v).ok_or_else(|| Error::new(e.span, format!("unknown variable `{v}` in a constraint")))?,
            K::Old(v) => self.var_ty(&format!("{v}_old")).ok_or_else(|| Error::new(e.span, format!("`old({v})`: `{v}` is not a `&mut` parameter")))?,
            K::Bin(op, l, r) => {
                if op.is_cmp() || matches!(op, BinOp::And | BinOp::Or) {
                    RType::Bool
                } else {
                    let _ = (self.ty_of(l)?, self.ty_of(r)?);
                    num
                }
            }
            K::Not(_) => RType::Bool,
            K::Neg(_) => num,
            K::Cast(_, t) => match t {
                RType::Int { .. } | RType::MathInt => num,
                t => t.clone(),
            },
            K::Call(f, _) => {
                if let Some(sig) = self.callees.get(f) {
                    sig.output.clone()
                } else if let Some(a) = self.prog.types.ambient.get(f) {
                    a.ret.clone()
                } else {
                    return err(e.span, crate::lowered::undeclared_call(f, self.prog.types.ambient_errors.get(f).map(|s| s.as_str())));
                }
            }
            K::Ctor(c, args) => match (c.as_str(), args.len()) {
                ("None", 0) => RType::Option(Box::new(RType::Named("_".into()))),
                ("Some", 1) => RType::Option(Box::new(self.ty_of(&args[0])?)),
                ("Ok", 1) => RType::Result(Box::new(self.ty_of(&args[0])?), Box::new(RType::Named("_".into()))),
                ("Err", 1) => RType::Result(Box::new(RType::Named("_".into())), Box::new(self.ty_of(&args[0])?)),
                _ => return err(e.span, format!("unsupported constructor `{c}`")),
            },
            K::Variant { enum_name, .. } => RType::Named(enum_name.clone()),
            K::Field(x, f) => {
                let t = self.ty_of(x)?;
                match &t {
                    RType::Named(n) => {
                        let sd = self.prog.types.structs.get(n).ok_or_else(|| Error::new(e.span, format!("`{n}` is not a struct of the specification file")))?;
                        sd.fields.iter().find(|(fname, _)| fname == f).map(|(_, t)| t.clone()).ok_or_else(|| Error::new(e.span, format!("`{n}` has no field `{f}`")))?
                    }
                    _ => return err(e.span, format!("`.{f}` on a value that is not a struct")),
                }
            }
            K::In(..) | K::InRange(..) | K::InDomain(..) => RType::Bool,
            K::Index(s, _) => {
                let t = self.ty_of(s)?;
                elem_of(&t).ok_or_else(|| Error::new(e.span, "indexing needs a sequence"))?
            }
            K::Slice(s, _, _) => {
                let t = self.ty_of(s)?;
                let el = elem_of(&t).ok_or_else(|| Error::new(e.span, "slicing needs a sequence"))?;
                RType::Seq(Box::new(el), SeqKind::Slice)
            }
            K::IfVal(_, a, b) => {
                let (ta, tb) = (self.ty_of(a)?, self.ty_of(b)?);
                if ta.is_numeric() && tb.is_numeric() {
                    num
                } else if matches!(ta, RType::Option(_)) && matches!(tb, RType::Option(_)) {
                    if matches!(&ta, RType::Option(i) if **i == RType::Named("_".into())) { tb } else { ta }
                } else {
                    ta
                }
            }
            K::Method(m) => match &**m {
                Method::Len(_) | Method::Count { .. } | Method::Sum(_) | Method::FilterSum { .. } | Method::MapSum { .. } | Method::RangeSum { .. } | Method::Abs(_) | Method::Min(..) | Method::Max(..) | Method::Pow(..) | Method::BitCount(..) | Method::SizeBound { .. } | Method::SizeBits => num,
                Method::IsEmpty(_) | Method::Contains(..) | Method::All { .. } | Method::Any { .. } | Method::Windows2All { .. } | Method::IsSome(_) | Method::IsNone(_) | Method::ContainsKey(..) => RType::Bool,
                Method::First(s) | Method::Last(s) => {
                    let t = self.ty_of(s)?;
                    elem_of(&t).ok_or_else(|| Error::new(e.span, "`first`/`last` need a sequence"))?
                }
                Method::Unwrap(o) => match self.ty_of(o)? {
                    RType::Option(i) => *i,
                    RType::Result(a, _) => *a,
                    _ => return err(e.span, "`unwrap` needs an `Option` or a `Result`"),
                },
                Method::AsBytes(_) => RType::Seq(Box::new(RType::Int { signed: false, bits: 8 }), SeqKind::Slice),
                Method::MapGet(m, _) => match self.ty_of(m)? {
                    RType::Map(_, v) => RType::Option(v),
                    _ => return err(e.span, "`get` needs a map"),
                },
                Method::Rotate(_, a, _) | Method::Wrapping(_, a, _) => self.ty_of(a)?,
            },
        })
    }

    // ------------------------------------------------------------ printing

    fn ghost(&self) -> &TokenStream {
        &self.ghost
    }

    fn var(&self, v: &str) -> Ident {
        ident(v)
    }

    /// An `Int`-valued expression.
    pub fn int(&self, e: &Expr) -> R<TokenStream> {
        use ExprKind as K;
        let g = self.ghost();
        Ok(match &e.kind {
            K::Int(n) => {
                let lit: Literal = format!("{n}i128").parse().map_err(|_| Error::new(e.span, format!("literal `{n}` is beyond i128")))?;
                quote! { #g::Z::lit(#lit) }
            }
            K::Neg(x) => {
                let x = self.int(x)?;
                quote! { #x.neg() }
            }
            K::Bin(op, l, r) if op.is_arith() => {
                let (a, b) = (self.int(l)?, self.int(r)?);
                let m = match op {
                    BinOp::Add => "add",
                    BinOp::Sub => "sub",
                    BinOp::Mul => "mul",
                    BinOp::Div => "div",
                    BinOp::Rem => "rem",
                    BinOp::BitAnd => "band",
                    BinOp::BitOr => "bor",
                    BinOp::BitXor => "bxor",
                    BinOp::Shl => "shl",
                    BinOp::Shr => "shr",
                    _ => unreachable!(),
                };
                let m = ident(m);
                quote! { #a.#m(#b) }
            }
            K::Cast(x, RType::Int { .. } | RType::MathInt) => self.int(x)?,
            K::Cast(x, RType::Char) => {
                let c = self.chr(&Expr::new(e.span, K::Cast(x.clone(), RType::Char)))?;
                quote! { #g::Z::of_char(#c) }
            }
            K::IfVal(c, a, b) => {
                let (c, a, b) = (self.boolean(c)?, self.int(a)?, self.int(b)?);
                quote! { (if #c { #a } else { #b }) }
            }
            K::Method(m) => match &**m {
                Method::Len(s) => {
                    let t = self.ty_of(s)?;
                    if matches!(t, RType::Seq(_, SeqKind::String)) {
                        let s = self.refv(s)?;
                        quote! { #g::str_len(#s) }
                    } else if matches!(t, RType::Seq(_, SeqKind::Str)) {
                        let s = self.refv(s)?;
                        quote! { #g::str_slice_len(#s) }
                    } else {
                        let s = self.seq(s)?;
                        quote! { #g::len(#s) }
                    }
                }
                Method::Abs(x) => {
                    let x = self.int(x)?;
                    quote! { #x.abs() }
                }
                Method::Min(a, b) | Method::Max(a, b) | Method::Pow(a, b) => {
                    let (a, b) = (self.int(a)?, self.int(b)?);
                    let mname = ident(match &**m {
                        Method::Min(..) => "min",
                        Method::Max(..) => "max",
                        _ => "pow",
                    });
                    quote! { #a.#mname(#b) }
                }
                Method::BitCount(bc, x) => {
                    let (xt, s, b) = self.machine_operand(x, e.span)?;
                    let name = ident(match bc {
                        BitCount::CountOnes => "count_ones",
                        BitCount::CountZeros => "count_zeros",
                        BitCount::LeadingZeros => "leading_zeros",
                        BitCount::LeadingOnes => "leading_ones",
                        BitCount::TrailingZeros => "trailing_zeros",
                        BitCount::TrailingOnes => "trailing_ones",
                    });
                    let _ = (s, b);
                    quote! { #g::Z::of_u32(#xt.#name()) }
                }
                Method::SizeBound { signed, max } => match (signed, max) {
                    (false, true) => quote! { #g::usize_max() },
                    (false, false) => quote! { #g::Z::lit(0i128) },
                    (true, true) => quote! { #g::isize_max() },
                    (true, false) => quote! { #g::isize_min() },
                },
                Method::SizeBits => quote! { #g::usize_bits() },
                _ => self.from_machine(e)?,
            },
            _ => self.from_machine(e)?,
        })
    }

    /// An `Int` from an expression of a machine integer type (or a sequence
    /// element, a field, a call, ..): `Int::of_<t>(<machine value>)`.
    fn from_machine(&self, e: &Expr) -> R<TokenStream> {
        let t = self.ty_of(e)?;
        match t {
            RType::MathInt => {
                // an `int`-typed place: a variable, a call, a field of type int, ..
                self.place_int(e)
            }
            RType::Int { signed, bits } => {
                let g = self.ghost();
                let of = ident(&format!("of_{}", int_suffix(signed, bits)));
                let m = self.mach(e, signed, bits)?;
                Ok(quote! { #g::Z::#of(#m) })
            }
            RType::Char => {
                let g = self.ghost();
                let c = self.chr(e)?;
                Ok(quote! { #g::Z::of_char(#c) })
            }
            _ => err(e.span, format!("expected a number, found a value of type `{}`", rust_type(&t))),
        }
    }

    /// An expression of type `int` that is not an operation: a variable, a
    /// call, an element, a field.
    fn place_int(&self, e: &Expr) -> R<TokenStream> {
        use ExprKind as K;
        let g = self.ghost();
        Ok(match &e.kind {
            K::Var(v) => {
                let id = self.var(v);
                quote! { #id }
            }
            K::Old(v) => {
                let id = ident(&format!("{v}_old"));
                quote! { #id }
            }
            K::Call(f, args) => self.call(f, args, e.span)?,
            K::Index(s, i) => {
                let (s, i) = (self.seq(s)?, self.int(i)?);
                quote! { #g::at(#s, #i) }
            }
            K::Field(x, f) => {
                let x = self.refv(x)?;
                let f = ident(f);
                quote! { #x.#f }
            }
            K::Method(m) => match &**m {
                Method::Unwrap(o) => self.unwrap_expr(o)?,
                Method::First(s) => {
                    let s = self.seq(s)?;
                    quote! { #g::first(#s) }
                }
                Method::Last(s) => {
                    let s = self.seq(s)?;
                    quote! { #g::last(#s) }
                }
                _ => return err(e.span, "unsupported expression in a constraint"),
            },
            _ => return err(e.span, "unsupported expression in a constraint"),
        })
    }

    /// A machine-integer operand of a bit method: the expression as the
    /// machine value, with its signedness and width.
    fn machine_operand(&self, x: &Expr, span: Span) -> R<(TokenStream, bool, u32)> {
        match self.ty_of(x)? {
            RType::Int { signed, bits } => Ok((self.mach(x, signed, bits)?, signed, bits)),
            RType::MathInt => match &x.kind {
                ExprKind::Cast(inner, RType::Int { signed, bits }) => {
                    let i = self.int(inner)?;
                    let _g = self.ghost();
                    let to = ident(&format!("to_{}", int_suffix(*signed, *bits)));
                    Ok((quote! { #i.#to() }, *signed, *bits))
                }
                _ => err(span, "a bit method needs a machine integer (or `e as u32`)"),
            },
            _ => err(span, "a bit method needs a machine integer"),
        }
    }

    /// A value of the machine type `(signed, bits)`.
    pub fn mach(&self, e: &Expr, signed: bool, bits: u32) -> R<TokenStream> {
        use ExprKind as K;
        let g = self.ghost();
        let want = RType::Int { signed, bits };
        let t = self.ty_of(e)?;
        if t != want {
            // an `int` (or another width): converted, failing out of range
            let i = self.int(e)?;
            let to = ident(&format!("to_{}", int_suffix(signed, bits)));
            return Ok(quote! { #i.#to() });
        }
        Ok(match &e.kind {
            K::Int(n) => {
                let lit: Literal = format!("{n}{}", int_suffix(signed, bits)).parse().map_err(|_| Error::new(e.span, format!("bad literal `{n}`")))?;
                quote! { #lit }
            }
            K::Var(v) => {
                let id = self.var(v);
                quote! { #id }
            }
            K::Old(v) => {
                let id = ident(&format!("{v}_old"));
                quote! { #id }
            }
            K::Call(f, args) => self.call(f, args, e.span)?,
            K::Index(s, i) => {
                let (s, i) = (self.seq(s)?, self.int(i)?);
                quote! { #g::at(#s, #i) }
            }
            K::Field(x, f) => {
                let x = self.refv(x)?;
                let f = ident(f);
                quote! { #x.#f }
            }
            K::IfVal(c, a, b) => {
                let (c, a, b) = (self.boolean(c)?, self.mach(a, signed, bits)?, self.mach(b, signed, bits)?);
                quote! { (if #c { #a } else { #b }) }
            }
            K::Method(m) => match &**m {
                Method::Unwrap(o) => self.unwrap_expr(o)?,
                Method::First(s) => {
                    let s = self.seq(s)?;
                    quote! { #g::first(#s) }
                }
                Method::Last(s) => {
                    let s = self.seq(s)?;
                    quote! { #g::last(#s) }
                }
                Method::Rotate(left, a, n) => {
                    let a = self.mach(a, signed, bits)?;
                    let n = self.mach(n, false, 32)?;
                    let name = ident(if *left { "rotate_left" } else { "rotate_right" });
                    quote! { #a.#name(#n) }
                }
                Method::Wrapping(op, a, b) => {
                    let (a, b) = (self.mach(a, signed, bits)?, self.mach(b, signed, bits)?);
                    let name = ident(match op {
                        BinOp::Add => "wrapping_add",
                        BinOp::Sub => "wrapping_sub",
                        BinOp::Mul => "wrapping_mul",
                        _ => return err(e.span, "unsupported wrapping operation"),
                    });
                    quote! { #a.#name(#b) }
                }
                _ => return err(e.span, "unsupported expression in a constraint"),
            },
            _ => return err(e.span, "unsupported expression in a constraint"),
        })
    }

    /// A `char`.
    fn chr(&self, e: &Expr) -> R<TokenStream> {
        use ExprKind as K;
        let g = self.ghost();
        Ok(match &e.kind {
            K::Char(c) => {
                let l = Literal::character(*c);
                quote! { #l }
            }
            K::Var(v) => {
                let id = self.var(v);
                quote! { #id }
            }
            K::Cast(x, RType::Char) => {
                let i = self.int(x)?;
                quote! { #g::Z::to_char(#i) }
            }
            K::Field(x, f) => {
                let x = self.refv(x)?;
                let f = ident(f);
                quote! { #x.#f }
            }
            K::Index(s, i) => {
                let (s, i) = (self.seq(s)?, self.int(i)?);
                quote! { #g::at(#s, #i) }
            }
            _ => return err(e.span, "unsupported `char` expression in a constraint"),
        })
    }

    /// A `bool`.
    pub fn boolean(&self, e: &Expr) -> R<TokenStream> {
        use ExprKind as K;
        let g = self.ghost();
        Ok(match &e.kind {
            K::Bool(b) => quote! { #b },
            K::Not(x) => {
                let x = self.boolean(x)?;
                quote! { !(#x) }
            }
            K::Bin(BinOp::And, l, r) => {
                let (a, b) = (self.boolean(l)?, self.boolean(r)?);
                quote! { (#a && #b) }
            }
            K::Bin(BinOp::Or, l, r) => {
                let (a, b) = (self.boolean(l)?, self.boolean(r)?);
                quote! { (#a || #b) }
            }
            K::Bin(op @ (BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge), l, r) => {
                let (a, b) = (self.int(l)?, self.int(r)?);
                let m = ident(match op {
                    BinOp::Lt => "lt",
                    BinOp::Le => "le",
                    BinOp::Gt => "gt",
                    _ => "ge",
                });
                quote! { #a.#m(#b) }
            }
            K::Bin(op @ (BinOp::Eq | BinOp::Ne), l, r) => {
                let eq = self.eqv(l, r, e.span)?;
                if *op == BinOp::Eq {
                    eq
                } else {
                    quote! { !(#eq) }
                }
            }
            K::In(x, s) => self.contains(s, x)?,
            K::InRange(..) | K::InDomain(..) => return err(e.span, "internal: a quantifier atom reached the leaf printer"),
            K::IfVal(c, a, b) => {
                let (c, a, b) = (self.boolean(c)?, self.boolean(a)?, self.boolean(b)?);
                quote! { (if #c { #a } else { #b }) }
            }
            K::Var(v) => {
                let id = self.var(v);
                quote! { #id }
            }
            K::Old(v) => {
                let id = ident(&format!("{v}_old"));
                quote! { #id }
            }
            K::Call(f, args) => self.call(f, args, e.span)?,
            K::Index(s, i) => {
                let (s, i) = (self.seq(s)?, self.int(i)?);
                quote! { #g::at(#s, #i) }
            }
            K::Field(x, f) => {
                let x = self.refv(x)?;
                let f = ident(f);
                quote! { #x.#f }
            }
            K::Method(m) => match &**m {
                Method::IsEmpty(s) => {
                    let n = self.int(&Expr::new(e.span, K::Method(Box::new(Method::Len((*s).clone())))))?;
                    quote! { #n.eq(#g::Z::lit(0i128)) }
                }
                Method::Contains(s, x) => self.contains(s, x)?,
                Method::IsSome(o) => {
                    let o = self.refv(o)?;
                    quote! { #g::is_some(#o) }
                }
                Method::IsNone(o) => {
                    let o = self.refv(o)?;
                    quote! { #g::is_none(#o) }
                }
                Method::ContainsKey(mp, k) => {
                    let (mp, kt) = (self.refv(mp)?, self.map_key_ty(mp)?);
                    let k = self.val_ref(k, &kt)?;
                    quote! { #g::map_contains_key(#mp, #k) }
                }
                Method::Unwrap(o) => self.unwrap_expr(o)?,
                Method::First(s) => {
                    let s = self.seq(s)?;
                    quote! { #g::first(#s) }
                }
                Method::Last(s) => {
                    let s = self.seq(s)?;
                    quote! { #g::last(#s) }
                }
                Method::All { .. } | Method::Any { .. } | Method::Windows2All { .. } => return err(e.span, "internal: a quantifier atom reached the leaf printer"),
                _ => return err(e.span, "unsupported boolean expression in a constraint"),
            },
            _ => return err(e.span, "unsupported boolean expression in a constraint"),
        })
    }

    /// `o.unwrap()`: of an `Option` or of a `Result` (its `Ok`).
    fn unwrap_expr(&self, o: &Expr) -> R<TokenStream> {
        let g = self.ghost();
        let r = self.refv(o)?;
        Ok(match self.ty_of(o)? {
            RType::Result(..) => quote! { #g::unwrap_ok(#r) },
            _ => quote! { #g::unwrap(#r) },
        })
    }

    fn map_key_ty(&self, m: &Expr) -> R<RType> {
        match self.ty_of(m)? {
            RType::Map(k, _) => Ok(*k),
            _ => err(m.span, "a map was expected"),
        }
    }

    /// `x in s` / `s.contains(&x)`.
    fn contains(&self, s: &Expr, x: &Expr) -> R<TokenStream> {
        let g = self.ghost();
        let st = self.ty_of(s)?;
        let el = elem_of(&st).ok_or_else(|| Error::new(s.span, "`in` needs a sequence on the right"))?;
        let sq = self.seq(s)?;
        let xv = self.val_ref(x, &el)?;
        Ok(quote! { #g::contains(#sq, #xv) })
    }

    /// A `&T` to a value of type `t` (`&(scalar)` for scalars).
    fn val_ref(&self, e: &Expr, t: &RType) -> R<TokenStream> {
        if by_ref(t) {
            self.refv_as(e, t)
        } else {
            let v = self.val(e, t)?;
            Ok(quote! { &(#v) })
        }
    }

    /// Equality of two values, by their type.
    fn eqv(&self, l: &Expr, r: &Expr, span: Span) -> R<TokenStream> {
        use ExprKind as K;
        let g = self.ghost();
        let (tl, tr) = (self.ty_of(l)?, self.ty_of(r)?);
        if tl.is_numeric() || tr.is_numeric() {
            let (a, b) = (self.int(l)?, self.int(r)?);
            return Ok(quote! { #a.eq(#b) });
        }
        if tl == RType::Bool || tr == RType::Bool {
            let (a, b) = (self.boolean(l)?, self.boolean(r)?);
            return Ok(quote! { (#a == #b) });
        }
        if tl == RType::Char || tr == RType::Char {
            let (a, b) = (self.chr(l)?, self.chr(r)?);
            return Ok(quote! { (#a == #b) });
        }
        if tl.is_seq() || tr.is_seq() {
            let t = if tl.is_seq() { &tl } else { &tr };
            if matches!(t, RType::Seq(_, SeqKind::String | SeqKind::Str)) {
                let (a, b) = (self.refv(l)?, self.refv(r)?);
                return Ok(quote! { #g::eq(#a, #b) });
            }
            let (a, b) = (self.seq(l)?, self.seq(r)?);
            return Ok(quote! { #g::seq_eq(#a, #b) });
        }
        // `o == None`, `o == Some(x)`, `r == Ok(x)`, `r == Err(x)`: the
        // constructor on either side
        let ctor = |e: &Expr| matches!(&e.kind, K::Ctor(..));
        let (o, c) = if ctor(r) { (l, r) } else if ctor(l) { (r, l) } else { (l, r) };
        if let K::Ctor(name, args) = &c.kind {
            let ov = self.refv(o)?;
            let ot = self.ty_of(o)?;
            return Ok(match (name.as_str(), &ot) {
                ("None", _) => quote! { #g::is_none(#ov) },
                ("Some", RType::Option(inner)) => {
                    let inner_eq = self.eq_inner(quote! { #g::unwrap(#ov) }, inner, &args[0])?;
                    quote! { (#g::is_some(#ov) && #inner_eq) }
                }
                ("Ok", RType::Result(a, _)) => {
                    let inner_eq = self.eq_inner(quote! { #g::unwrap_ok(#ov) }, a, &args[0])?;
                    quote! { (#g::is_ok(#ov) && #inner_eq) }
                }
                ("Err", RType::Result(_, b)) => {
                    let inner_eq = self.eq_inner(quote! { #g::unwrap_err(#ov) }, b, &args[0])?;
                    quote! { (#g::is_err(#ov) && #inner_eq) }
                }
                _ => return err(span, format!("`{name}` compared with a value that is not an `Option`/`Result`")),
            });
        }
        let (a, b) = (self.refv(l)?, self.refv(r)?);
        Ok(quote! { #g::eq(#a, #b) })
    }

    /// `<owned inner value> == x`, by the inner type.
    fn eq_inner(&self, owned: TokenStream, t: &RType, x: &Expr) -> R<TokenStream> {
        let g = self.ghost();
        Ok(match t {
            RType::MathInt | RType::Int { .. } => {
                let xv = self.int(x)?;
                let conv = self.to_int_of(t, owned);
                quote! { #conv.eq(#xv) }
            }
            RType::Bool => {
                let xv = self.boolean(x)?;
                quote! { (#owned == #xv) }
            }
            RType::Char => {
                let xv = self.chr(x)?;
                quote! { (#owned == #xv) }
            }
            RType::Seq(_, SeqKind::String | SeqKind::Str) => {
                let xv = self.refv(x)?;
                quote! { #g::eq(&(#owned), #xv) }
            }
            RType::Seq(..) => {
                let xv = self.seq(x)?;
                quote! { #g::seq_eq(#g::as_slice(&(#owned)), #xv) }
            }
            _ => {
                let xv = self.refv_as(x, t)?;
                quote! { #g::eq(&(#owned), #xv) }
            }
        })
    }

    /// `Int::of_<t>(v)` for a machine value, `v` for an `Int`.
    fn to_int_of(&self, t: &RType, v: TokenStream) -> TokenStream {
        let g = self.ghost();
        match t {
            RType::Int { signed, bits } => {
                let of = ident(&format!("of_{}", int_suffix(*signed, *bits)));
                quote! { #g::Z::#of(#v) }
            }
            _ => v,
        }
    }

    /// A `&[T]`.
    pub fn seq(&self, e: &Expr) -> R<TokenStream> {
        use ExprKind as K;
        let g = self.ghost();
        // a string where its bytes are meant (`s[i]`, `s[a..b]`, `x in s`)
        match self.ty_of(e)? {
            RType::Seq(_, SeqKind::Str) => {
                let r = self.refv_as(e, &RType::Seq(Box::new(RType::Int { signed: false, bits: 8 }), SeqKind::Str))?;
                return Ok(quote! { #g::str_slice_bytes(#r) });
            }
            RType::Seq(_, SeqKind::String) => {
                let r = self.refv_as(e, &RType::Seq(Box::new(RType::Int { signed: false, bits: 8 }), SeqKind::String))?;
                return Ok(quote! { #g::str_bytes(#r) });
            }
            _ => {}
        }
        Ok(match &e.kind {
            K::Var(v) => {
                let id = self.var(v);
                quote! { #id }
            }
            K::Old(v) => {
                let id = ident(&format!("{v}_old"));
                quote! { #id }
            }
            K::Str(bytes) => {
                let lits: Vec<Literal> = bytes.iter().map(|b| Literal::u8_suffixed(*b)).collect();
                quote! { &[#(#lits),*] }
            }
            K::Slice(s, a, b) => {
                let (s, a, b) = (self.seq(s)?, self.int(a)?, self.int(b)?);
                quote! { #g::slice(#s, #a, #b) }
            }
            K::Call(f, args) => {
                let c = self.call(f, args, e.span)?;
                quote! { #g::as_slice(&#c) }
            }
            K::Index(s, i) => {
                let (s, i) = (self.seq(s)?, self.int(i)?);
                quote! { #g::as_slice(&#g::at(#s, #i)) }
            }
            K::Field(x, f) => {
                let x = self.refv(x)?;
                let f = ident(f);
                quote! { #g::as_slice(&#x.#f) }
            }
            K::IfVal(c, a, b) => {
                let (c, a, b) = (self.boolean(c)?, self.seq(a)?, self.seq(b)?);
                quote! { (if #c { #a } else { #b }) }
            }
            K::Method(m) => match &**m {
                Method::AsBytes(s) => {
                    let t = self.ty_of(s)?;
                    let s = self.refv(s)?;
                    if matches!(t, RType::Seq(_, SeqKind::Str)) { quote! { #g::str_slice_bytes(#s) } } else { quote! { #g::str_bytes(#s) } }
                }
                Method::Unwrap(o) => {
                    let u = self.unwrap_expr(o)?;
                    quote! { #g::as_slice(&#u) }
                }
                Method::First(s) | Method::Last(s) => {
                    let name = ident(if matches!(&**m, Method::First(_)) { "first" } else { "last" });
                    let s = self.seq(s)?;
                    quote! { #g::as_slice(&#g::#name(#s)) }
                }
                _ => return err(e.span, "unsupported sequence expression in a constraint"),
            },
            _ => return err(e.span, "unsupported sequence expression in a constraint"),
        })
    }

    /// A `&T` for a value that lives behind a reference (user types,
    /// options, results, strings, maps).
    fn refv(&self, e: &Expr) -> R<TokenStream> {
        let t = self.ty_of(e)?;
        self.refv_as(e, &t)
    }

    fn refv_as(&self, e: &Expr, t: &RType) -> R<TokenStream> {
        use ExprKind as K;
        let g = self.ghost();
        if let RType::Seq(_, k) = t {
            if !matches!(k, SeqKind::String | SeqKind::Str) {
                return self.seq(e);
            }
        }
        Ok(match &e.kind {
            K::Var(v) => {
                let id = self.var(v);
                quote! { #id }
            }
            K::Old(v) => {
                let id = ident(&format!("{v}_old"));
                quote! { #id }
            }
            K::Call(f, args) => {
                let c = self.call(f, args, e.span)?;
                quote! { &#c }
            }
            K::Index(s, i) => {
                let (s, i) = (self.seq(s)?, self.int(i)?);
                quote! { &#g::at(#s, #i) }
            }
            K::Field(x, f) => {
                let x = self.refv(x)?;
                let f = ident(f);
                quote! { &#x.#f }
            }
            K::Ctor(..) | K::Variant { .. } => {
                let v = self.owned(e, t)?;
                quote! { &(#v) }
            }
            K::IfVal(c, a, b) => {
                let (c, a, b) = (self.boolean(c)?, self.refv_as(a, t)?, self.refv_as(b, t)?);
                quote! { (if #c { #a } else { #b }) }
            }
            K::Method(m) => match &**m {
                Method::Unwrap(o) => {
                    let u = self.unwrap_expr(o)?;
                    quote! { &#u }
                }
                Method::First(s) | Method::Last(s) => {
                    let name = ident(if matches!(&**m, Method::First(_)) { "first" } else { "last" });
                    let s = self.seq(s)?;
                    quote! { &#g::#name(#s) }
                }
                Method::MapGet(mp, k) => {
                    let (mpv, kt) = (self.refv(mp)?, self.map_key_ty(mp)?);
                    let k = self.val_ref(k, &kt)?;
                    quote! { &#g::map_get(#mpv, #k) }
                }
                _ => return err(e.span, "unsupported expression in a constraint"),
            },
            _ => return err(e.span, "unsupported expression in a constraint"),
        })
    }

    /// An owned value of type `t` (a constructor's field, a trait's return).
    pub fn owned(&self, e: &Expr, t: &RType) -> R<TokenStream> {
        use ExprKind as K;
        let g = self.ghost();
        match t {
            RType::MathInt => return self.int(e),
            RType::Int { signed, bits } => return self.mach(e, *signed, *bits),
            RType::Bool => return self.boolean(e),
            RType::Char => return self.chr(e),
            RType::Seq(_, SeqKind::String | SeqKind::Str) => {}
            RType::Seq(..) => {
                let s = self.seq(e)?;
                return Ok(quote! { #g::to_vec(#s) });
            }
            _ => {}
        }
        Ok(match &e.kind {
            K::Ctor(name, args) => match (name.as_str(), t) {
                ("None", _) => quote! { None },
                ("Some", RType::Option(inner)) => {
                    let v = self.owned(&args[0], inner)?;
                    quote! { Some(#v) }
                }
                ("Ok", RType::Result(a, _)) => {
                    let v = self.owned(&args[0], a)?;
                    quote! { Ok(#v) }
                }
                ("Err", RType::Result(_, b)) => {
                    let v = self.owned(&args[0], b)?;
                    quote! { Err(#v) }
                }
                _ => return err(e.span, format!("`{name}` where a value of type `{}` is expected", rust_type(t))),
            },
            K::Variant { enum_name, variant, fields } => {
                let en = ident(enum_name);
                let vn = ident(variant);
                let def = self.prog.types.enums.get(enum_name).ok_or_else(|| Error::new(e.span, format!("`{enum_name}` is not an enum of the specification file")))?;
                let vdef = def.variants.iter().find(|v| &v.name == variant).ok_or_else(|| Error::new(e.span, format!("`{enum_name}` has no variant `{variant}`")))?;
                if fields.iter().all(|(n, _)| n.is_none()) {
                    let mut vals = Vec::new();
                    for ((_, fe), (_, ft)) in fields.iter().zip(&vdef.fields) {
                        vals.push(self.owned(fe, ft)?);
                    }
                    if vals.is_empty() { quote! { #en::#vn } } else { quote! { #en::#vn(#(#vals),*) } }
                } else {
                    let mut inits = Vec::new();
                    for (n, fe) in fields {
                        let n = n.as_ref().ok_or_else(|| Error::new(e.span, "mixed positional and named fields"))?;
                        let ft = vdef.fields.iter().find(|(fname, _)| fname.as_deref() == Some(n.as_str())).map(|(_, t)| t.clone()).ok_or_else(|| Error::new(e.span, format!("`{enum_name}::{variant}` has no field `{n}`")))?;
                        let v = self.owned(fe, &ft)?;
                        let ni = ident(n);
                        inits.push(quote! { #ni: #v });
                    }
                    quote! { #en::#vn { #(#inits),* } }
                }
            }
            _ => {
                let r = self.refv_as(e, t)?;
                quote! { #g::own(#r) }
            }
        })
    }

    /// A value of type `t` as a leaf passes it on: by value for scalars, as a
    /// reference otherwise.
    pub fn val(&self, e: &Expr, t: &RType) -> R<TokenStream> {
        match t {
            RType::MathInt => self.int(e),
            RType::Int { signed, bits } => self.mach(e, *signed, *bits),
            RType::Bool => self.boolean(e),
            RType::Char => self.chr(e),
            RType::Seq(_, SeqKind::String | SeqKind::Str) => self.refv_as(e, t),
            RType::Seq(..) => self.seq(e),
            _ => self.refv_as(e, t),
        }
    }

    /// A call: through the dictionary for a declaration, directly for an
    /// ambient function.
    fn call(&self, f: &str, args: &[Expr], span: Span) -> R<TokenStream> {
        if let Some(sig) = self.callees.get(f) {
            let k = self.leaf.dicts.iter().position(|d| d == f).ok_or_else(|| Error::new(span, format!("internal: no dictionary for `{f}`")))?;
            if args.len() != sig.inputs.len() {
                return err(span, format!("`{f}` takes {} arguments, {} given", sig.inputs.len(), args.len()));
            }
            let d = format_ident!("__d{k}");
            let mut vals = Vec::new();
            for (a, (_, t)) in args.iter().zip(&sig.inputs) {
                vals.push(self.val(a, t)?);
            }
            return Ok(quote! { #d.call(#(#vals),*) });
        }
        if let Some(a) = self.prog.types.ambient.get(f) {
            if args.len() != a.params.len() {
                return err(span, format!("`{f}` takes {} arguments, {} given", a.params.len(), args.len()));
            }
            let fi = ident(f);
            let mut vals = Vec::new();
            for (x, (_, t)) in args.iter().zip(&a.params) {
                vals.push(self.val(x, t)?);
            }
            return Ok(quote! { #fi(#(#vals),*) });
        }
        err(span, crate::lowered::undeclared_call(f, self.prog.types.ambient_errors.get(f).map(|s| s.as_str())))
    }

    /// The body of the leaf, by its return kind.
    pub fn body(&self) -> R<TokenStream> {
        let e = &self.leaf.body;
        match &self.leaf.ret {
            LeafRet::Bool => self.boolean(e),
            LeafRet::Value(t) => match t {
                RType::Seq(_, SeqKind::String | SeqKind::Str) => {
                    let g = self.ghost();
                    let r = self.refv_as(e, t)?;
                    Ok(quote! { #g::own(#r) })
                }
                _ => self.owned(e, t),
            },
        }
    }
}

/// The Rust item of a leaf.
pub fn leaf_fn(prog: &Program, callees: &HashMap<String, CalleeSig>, leaf: &Leaf) -> R<TokenStream> {
    let p = Printer::new(prog, callees, leaf);
    let body = p.body()?;
    let g = &p.ghost;
    let name = ident(&leaf.name);
    let mut generics = Vec::new();
    let mut dparams = Vec::new();
    for (k, c) in leaf.dicts.iter().enumerate() {
        let r = format_ident!("R{k}");
        let d = format_ident!("__d{k}");
        let tr = ident(&trait_name(&leaf.block, c));
        generics.push(quote! { #r: #tr });
        dparams.push(quote! { #d: &'a #r });
    }
    let params: Vec<TokenStream> = leaf
        .params
        .iter()
        .map(|p| {
            let n = ident(&p.name);
            let t = rust_param_ty(&p.ty, g);
            quote! { #n: #t }
        })
        .collect();
    let ret = match &leaf.ret {
        LeafRet::Bool => quote! { bool },
        LeafRet::Value(t) => match t {
            RType::Seq(_, SeqKind::String | SeqKind::Str) => quote! { String },
            t => owned_ty(t, g),
        },
    };
    let doc = format!("A constraint of `{}`, as Rust: its Aeneas model is its meaning (see `Spec.lean`). Never called.", leaf.name.trim_start_matches("djinn_leaf_"));
    Ok(quote! {
        #[doc = #doc]
        #[doc(hidden)]
        #[allow(non_snake_case, unused_variables, dead_code, unused_parens, clippy::all)]
        pub fn #name<'a, #(#generics),*>(#(#dparams,)* #(#params),*) -> #ret {
            #body
        }
    })
}

/// The dictionary trait of a callee, for a block.
pub fn rel_trait(block: &str, callee: &str, sig: &CalleeSig) -> TokenStream {
    let g = ident(&ghost_mod_name(block));
    let g = quote! { #g };
    let name = ident(&trait_name(block, callee));
    let params: Vec<TokenStream> = sig
        .inputs
        .iter()
        .map(|(n, t)| {
            let n = ident(n);
            let t = rust_param_ty(t, &g);
            quote! { #n: #t }
        })
        .collect();
    let ret = match &sig.output {
        RType::Seq(_, SeqKind::String | SeqKind::Str) => quote! { String },
        t => owned_ty(t, &g),
    };
    let doc = format!("The dictionary of `{callee}` for the leaves of this block: `Spec.lean` instantiates it with a selection function of `{callee}`'s relation.");
    quote! {
        #[doc = #doc]
        #[doc(hidden)]
        #[allow(non_camel_case_types, dead_code)]
        pub trait #name {
            fn call<'a>(&'a self, #(#params),*) -> #ret;
        }
    }
}

/// The names of the ghost items, as the Rust module declares them: the Lean
/// models (`ghost_models`) cover exactly these.
pub const GHOST_INT_OF: &[&str] = &["u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize"];

/// The ghost module of a block: opaque to Charon, modeled by `ghost_models`.
/// `with_maps`: the `HashMap` items too (they need `std`).
pub fn ghost_module(block: &str, with_maps: bool) -> TokenStream {
    let name = ident(&ghost_mod_name(block));
    let mut of = Vec::new();
    let mut to = Vec::new();
    for t in GHOST_INT_OF {
        let ty = ident(t);
        let ofn = format_ident!("of_{t}");
        let ton = format_ident!("to_{t}");
        of.push(quote! { pub fn #ofn(x: #ty) -> Z { unreachable!() } });
        to.push(quote! { pub fn #ton(self) -> #ty { unreachable!() } });
    }
    let maps = if with_maps {
        quote! {
            pub fn map_get<K, V, S>(m: &HashMap<K, V, S>, k: &K) -> Option<V> { unreachable!() }
            pub fn map_contains_key<K, V, S>(m: &HashMap<K, V, S>, k: &K) -> bool { unreachable!() }
        }
    } else {
        quote! {}
    };
    quote! {
        /// The ghost vocabulary of this block's leaves: mathematical integers and
        /// the partial operations of the specification language. Opaque to
        /// Charon; each item's Lean meaning is one line of the trusted model
        /// library (`djinn_syntax::ghost_models`). Never executed.
        #[doc(hidden)]
        #[allow(dead_code, unused_variables, non_snake_case, clippy::all)]
        pub mod #name {
            use super::*;
            /// A mathematical integer (`Z`: its Lean name must not shadow `Int`).
            pub struct Z { _p: () }
            impl Clone for Z { fn clone(&self) -> Z { unreachable!() } }
            impl Copy for Z {}
            impl Z {
                pub fn lit(x: i128) -> Z { unreachable!() }
                pub fn of_char(x: char) -> Z { unreachable!() }
                pub fn to_char(self) -> char { unreachable!() }
                #(#of)*
                #(#to)*
                pub fn add(self, o: Z) -> Z { unreachable!() }
                pub fn sub(self, o: Z) -> Z { unreachable!() }
                pub fn mul(self, o: Z) -> Z { unreachable!() }
                pub fn div(self, o: Z) -> Z { unreachable!() }
                pub fn rem(self, o: Z) -> Z { unreachable!() }
                pub fn pow(self, e: Z) -> Z { unreachable!() }
                pub fn neg(self) -> Z { unreachable!() }
                pub fn abs(self) -> Z { unreachable!() }
                pub fn min(self, o: Z) -> Z { unreachable!() }
                pub fn max(self, o: Z) -> Z { unreachable!() }
                pub fn band(self, o: Z) -> Z { unreachable!() }
                pub fn bor(self, o: Z) -> Z { unreachable!() }
                pub fn bxor(self, o: Z) -> Z { unreachable!() }
                pub fn shl(self, o: Z) -> Z { unreachable!() }
                pub fn shr(self, o: Z) -> Z { unreachable!() }
                pub fn lt(self, o: Z) -> bool { unreachable!() }
                pub fn le(self, o: Z) -> bool { unreachable!() }
                pub fn gt(self, o: Z) -> bool { unreachable!() }
                pub fn ge(self, o: Z) -> bool { unreachable!() }
                pub fn eq(self, o: Z) -> bool { unreachable!() }
                pub fn ne(self, o: Z) -> bool { unreachable!() }
            }
            pub fn usize_max() -> Z { unreachable!() }
            pub fn usize_bits() -> Z { unreachable!() }
            pub fn isize_max() -> Z { unreachable!() }
            pub fn isize_min() -> Z { unreachable!() }
            pub fn len<T>(s: &[T]) -> Z { unreachable!() }
            pub fn at<T>(s: &[T], i: Z) -> T { unreachable!() }
            pub fn slice<'a, T>(s: &'a [T], lo: Z, hi: Z) -> &'a [T] { unreachable!() }
            pub fn contains<T>(s: &[T], x: &T) -> bool { unreachable!() }
            pub fn seq_eq<T>(a: &[T], b: &[T]) -> bool { unreachable!() }
            pub fn first<T>(s: &[T]) -> T { unreachable!() }
            pub fn last<T>(s: &[T]) -> T { unreachable!() }
            pub fn as_slice<T>(v: &Vec<T>) -> &[T] { unreachable!() }
            pub fn to_vec<T>(s: &[T]) -> Vec<T> { unreachable!() }
            pub fn str_len(s: &String) -> Z { unreachable!() }
            pub fn str_bytes(s: &String) -> &[u8] { unreachable!() }
            pub fn str_slice_len(s: &str) -> Z { unreachable!() }
            pub fn str_slice_bytes(s: &str) -> &[u8] { unreachable!() }
            pub fn eq<T>(a: &T, b: &T) -> bool { unreachable!() }
            pub fn own<T>(x: &T) -> T { unreachable!() }
            pub fn is_some<T>(o: &Option<T>) -> bool { unreachable!() }
            pub fn is_none<T>(o: &Option<T>) -> bool { unreachable!() }
            pub fn unwrap<T>(o: &Option<T>) -> T { unreachable!() }
            pub fn is_ok<T, E>(r: &Result<T, E>) -> bool { unreachable!() }
            pub fn is_err<T, E>(r: &Result<T, E>) -> bool { unreachable!() }
            pub fn unwrap_ok<T, E>(r: &Result<T, E>) -> T { unreachable!() }
            pub fn unwrap_err<T, E>(r: &Result<T, E>) -> E { unreachable!() }
            #maps
        }
    }
}
