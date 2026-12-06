//! The Lean meaning of each ghost item (`leaf::ghost_module`): the trusted
//! model library of the leaves. One definition per item, written into
//! `Code/FunsExternal.lean` / `Code/TypesExternal.lean` by `cargo djinn`
//! against the signature Aeneas printed for it (`*External_Template.lean`).
//!
//! TRUSTED: these lines are the semantics of the specification language's
//! operators. Mathematical integers are Lean's `ℤ`; `/` and `%` are Lean's
//! (`Int.ediv`/`Int.emod`, as `Spec.lean` always used); every partial
//! operation fails exactly where the old lowering guarded it.

/// The model of the ghost item whose Rust path ends in `item` (`Z::add`,
/// `at`, `Int` ..): a lambda over its explicit arguments (or a value, for an
/// item without arguments), to be appended after ` := ` to the signature
/// Aeneas printed. `None` for an unknown item.
pub fn model(item: &str) -> Option<String> {
    let of = |_t: &str| "fun x => ok x.val".to_string();
    let to_u = |t: &str| format!("fun i => if 0 ≤ i then Aeneas.Std.UScalar.tryMk .{} i.toNat else fail .panic", scalar_ty(t));
    let to_i = |t: &str| format!("fun i => Aeneas.Std.IScalar.tryMk .{} i", scalar_ty(t));
    let cmp = |op: &str| format!("fun a b => ok (decide (a {op} b))");
    Some(match item {
        "Z" => "_root_.Int".to_string(),
        "Z::lit" => "fun x => ok x.val".into(),
        "Z::of_char" => "fun c => ok (c.toNat : Int)".into(),
        "Z::to_char" => "fun i => if 0 ≤ i then ok (Char.ofNat i.toNat) else fail .panic".into(),
        "Z::add" => "fun a b => ok (a + b)".into(),
        "Z::sub" => "fun a b => ok (a - b)".into(),
        "Z::mul" => "fun a b => ok (a * b)".into(),
        "Z::div" => "fun a b => if b = 0 then fail .panic else ok (a / b)".into(),
        "Z::rem" => "fun a b => if b = 0 then fail .panic else ok (a % b)".into(),
        "Z::pow" => "fun a e => if e < 0 then fail .panic else ok (a ^ e.toNat)".into(),
        "Z::neg" => "fun a => ok (-a)".into(),
        "Z::abs" => "fun a => ok (if a < 0 then -a else a)".into(),
        "Z::min" => "fun a b => ok (min a b)".into(),
        "Z::max" => "fun a b => ok (max a b)".into(),
        "Z::band" => "fun a b => if 0 ≤ a ∧ 0 ≤ b then ok ((a.toNat &&& b.toNat : Nat) : Int) else fail .panic".into(),
        "Z::bor" => "fun a b => if 0 ≤ a ∧ 0 ≤ b then ok ((a.toNat ||| b.toNat : Nat) : Int) else fail .panic".into(),
        "Z::bxor" => "fun a b => if 0 ≤ a ∧ 0 ≤ b then ok ((a.toNat ^^^ b.toNat : Nat) : Int) else fail .panic".into(),
        "Z::shl" => "fun a n => if 0 ≤ n then ok (a * 2 ^ n.toNat) else fail .panic".into(),
        "Z::shr" => "fun a n => if 0 ≤ n then ok (a / 2 ^ n.toNat) else fail .panic".into(),
        "Z::lt" => cmp("<"),
        "Z::le" => cmp("≤"),
        "Z::gt" => cmp(">"),
        "Z::ge" => cmp("≥"),
        "Z::eq" => cmp("="),
        "Z::ne" => cmp("≠"),
        "usize_max" => "ok (Aeneas.Std.Usize.max : Int)".into(),
        "usize_bits" => "ok (Aeneas.Std.UScalarTy.Usize.numBits : Int)".into(),
        "isize_max" => "ok Aeneas.Std.Isize.max".into(),
        "isize_min" => "ok Aeneas.Std.Isize.min".into(),
        "len" => "fun s => ok (s.val.length : Int)".into(),
        "at" => "fun s i => if h : 0 ≤ i ∧ i.toNat < s.val.length then ok (s.val[i.toNat]'h.2) else fail .panic".into(),
        "slice" => "fun s lo hi => if 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ (s.val.length : Int) then ok (Aeneas.Std.Slice.from ((s.val.drop lo.toNat).take (hi - lo).toNat) (by have := s.property; simp only [List.length_take, List.length_drop]; omega)) else fail .panic".into(),
        "contains" => "fun s x => ok (decide (x ∈ s.val))".into(),
        "seq_eq" => "fun a b => ok (decide (a.val = b.val))".into(),
        "first" => "fun s => match s.val with | x :: _ => ok x | [] => fail .panic".into(),
        "last" => "fun s => match s.val.getLast? with | some x => ok x | none => fail .panic".into(),
        "as_slice" => "fun v => ok (alloc.vec.Vec.deref v)".into(),
        "to_vec" => "fun s => ok ⟨s⟩".into(),
        "str_len" => "fun s => ok ((Djinn.Vocab.bytes s).length : Int)".into(),
        "str_slice_len" => "fun s => ok (s.val.length : Int)".into(),
        "str_slice_bytes" => "fun s => ok s".into(),
        "str_bytes" => "fun s => if h : (Djinn.Vocab.bytes s).length ≤ Aeneas.Std.Usize.max then ok (Aeneas.Std.Slice.from (Djinn.Vocab.bytes s) h) else fail .panic".into(),
        "eq" => "fun a b => ok (decide (a = b))".into(),
        "own" => "fun x => ok x".into(),
        "is_some" => "fun o => ok o.isSome".into(),
        "is_none" => "fun o => ok o.isNone".into(),
        "unwrap" => "fun o => match o with | some v => ok v | none => fail .panic".into(),
        "is_ok" => "fun r => ok (match r with | .Ok _ => true | .Err _ => false)".into(),
        "is_err" => "fun r => ok (match r with | .Ok _ => false | .Err _ => true)".into(),
        "unwrap_ok" => "fun r => match r with | .Ok v => ok v | .Err _ => fail .panic".into(),
        "unwrap_err" => "fun r => match r with | .Ok _ => fail .panic | .Err e => ok e".into(),
        "map_get" => "fun m k => ok (Djinn.Vocab.mapGet m.entries k)".into(),
        "map_contains_key" => "fun m k => ok (Djinn.Vocab.mapGet m.entries k).isSome".into(),
        _ => {
            if let Some(t) = item.strip_prefix("Z::of_") {
                if crate::leaf::GHOST_INT_OF.contains(&t) {
                    return Some(of(t));
                }
            }
            if let Some(t) = item.strip_prefix("Z::to_") {
                if crate::leaf::GHOST_INT_OF.contains(&t) {
                    return Some(if t.starts_with('u') { to_u(t) } else { to_i(t) });
                }
            }
            return None;
        }
    })
}

/// `U32`, `Isize`, ..: the Aeneas scalar type constructor of a Rust integer type.
fn scalar_ty(t: &str) -> String {
    let (p, rest) = t.split_at(1);
    format!("{}{}", p.to_ascii_uppercase(), rest)
}

/// The ghost item a name pattern refers to, if it is one: the path after the
/// ghost module (`Z::add`, `at`), with Aeneas's `{…}` impl segments
/// reduced to the type's name.
pub fn ghost_item(pattern: &str) -> Option<String> {
    let i = pattern.find("djinn_ghost_")?;
    let rest = &pattern[i..];
    let rest = rest.split_once("::")?.1;
    // `{crate::m::djinn_ghost_b::Int}::add` → `Z::add`
    let mut out = String::new();
    let mut depth = 0;
    let mut seg = String::new();
    for c in rest.chars() {
        match c {
            '{' => depth += 1,
            '}' => {
                depth -= 1;
                // the type inside: its last path segment
                let last = seg.rsplit("::").next().unwrap_or("").to_string();
                out.push_str(&last);
                seg.clear();
            }
            _ if depth > 0 => seg.push(c),
            _ => out.push(c),
        }
    }
    Some(out)
}

#[cfg(test)]
mod tests {
    #[test]
    fn patterns_name_their_item() {
        assert_eq!(super::ghost_item("leaves::spec::djinn_ghost_f::{leaves::spec::djinn_ghost_f::Z}::add").as_deref(), Some("Z::add"));
        assert_eq!(super::ghost_item("leaves::spec::djinn_ghost_f::at").as_deref(), Some("at"));
        assert_eq!(super::ghost_item("leaves::spec::djinn_ghost_f::Z").as_deref(), Some("Z"));
        assert!(super::ghost_item("core::num::{u64}::count_ones").is_none());
        assert!(super::model("Z::of_u8").is_some() && super::model("Z::to_i32").is_some() && super::model("nope").is_none());
    }
}
