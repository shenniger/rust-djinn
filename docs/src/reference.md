# Language reference

Syntax:
- Every line in a body is a **fact**, and ends with `;`. All facts must hold
  at once. There are no assignments, no `let`, no `return`. Loops are universal
  quantifiers.
- **Integers in facts are math integers.** `a + b` never overflows, and
  `x as u8` never truncates. Only inputs and outputs have Rust types.
- `/` and `%` round down (toward minus infinity), unlike Rust's `/` on
  negative numbers. For non-negative numbers they agree.

| Form | What it means | Good to know |
|---|---|---|
| **Declarations** | | |
| `pub fn f(x: T) -> r: U { … }` | A function: implemented by the agent, callable from Rust. | Must allow exactly one answer per input. |
| `-> U` (no name) | The output is called `result`. | |
| `pub fn f(v: &mut Vec<T>) { … }` | A `&mut` parameter is an output, too. | Say what *every* element ends up as, including the unchanged ones. |
| `pub rel f(x: T) -> r: U { … }` | A relation: named, reusable facts. Never implemented. | May allow many answers, or none. May use `int`. |
| `pub rel p(x: T) { … }` | A yes/no relation (a *predicate*): no output. | Use as a fact: `p(x);`, `!p(x)`, or as a `bool`: `b == p(x)`. |
| `lemma name { … }` | A fact about your whole specification, which the agent must prove. | No parameters, no `pub`. Changes the meaning of nothing. |
| `lemma name: fact;` | One-line lemma. | |
| `use dep::{a, b};` | Use declarations from another djinn crate (one of your Cargo dependencies). | Or write `dep::a(…)` directly. |
| **Attributes** | | |
| `#[requires(cond)]` | Precondition: callers must make sure `cond` holds. | Ordinary Rust callers are trusted to check it; `f_checked(…)` checks at runtime. |
| `#[ensures(cond)]` | A consequence callers can rely on. The agent must prove it from the body. | Can't fill in a fact missing from the body. |
| `#[decreases(e)]` | What gets smaller in each recursive call. | Required on anything recursive. `#[decreases(a, b)]` compares `a` first, then `b`. |
| `#[total]` | On a `rel`: every valid input has at least one answer. The agent proves it. | |
| `#[weakly_specified]` | Required on a `fn` that uses `any`, or calls one that does. | Review these by hand. |
| `#[override_smoke_test]` | Skip the smoke-test for this declaration. | For when it can't cope, e.g. huge tables. |
| `#[cfg(feature = "x")]` | Conditional compilation, as in Rust. | Works on declarations, facts, `match` arms, fields and variants. |
| **Types** | | |
| `i8` … `i128`, `u8` … `u128`, `isize`, `usize` | Rust's integers. | Proofs may assume a 64-bit `usize`, so verified crates only build for 64-bit targets. |
| `bool`, `char` | As in Rust. | |
| `int` | A math integer, unbounded. | Only in `rel` signatures and helper values, not in a `fn` signature. |
| `&[T]`, `Vec<T>`, `[T; N]` | Sequences. | An array's length is part of its type. |
| `&str`, `String` | Strings, seen as their UTF-8 **bytes**. | `s.len()` counts bytes, `s[i]` is a byte. |
| `Option<T>`, `Result<T, E>` | As in Rust. | |
| `HashMap<K, V>` | A map. | `m.get(&k)`, `m.contains_key(&k)`, `m.len()`. Keys must be integers. |
| `struct S { a: T, … }`, `enum E { … }` | Your own types, declared next to the `djinn!` block. | Named fields only; no generics. |
| *not supported* | Floats, tuples, `Box`, `Rc`, `HashSet`, `BTreeMap`, generic types. (We're working on those.) | Use a struct instead of a tuple. |
| **Facts** | | |
| `a == b;`  `a != b;` | Equality. | `=` alone is an error. |
| `a < b;`  `lo <= x < hi;` | Comparisons, including chains. | Chains work for `<`, `<=`, `>`, `>=`. |
| `p && q`  `p \|\| q`  `!p` | And, or, not. | The right side only needs to make sense when it matters: `i < v.len() && v[i] > 0` is fine. |
| `cond => fact;` | If `cond` holds, so does `fact`. | One fact on the right; for several, use `if`. |
| `if cond { … } else { … }` | Facts that depend on a condition. | `else` is optional. The condition may not mention the result. |
| `cases { f1; f2; … }` | At least one of these facts holds. | |
| `match e { E::A(x) => { … } _ => { … } }` | Facts per variant of an enum, `Option` or `Result`. | Patterns: `E::V`, `E::V(a, _)`, `E::V { f, .. }`, `Some(x)`, `None`, `Ok(x)`, `Err(e)`, `_`. No nesting, no guards. Must cover every case. |
| `f(x) == r;` | `x` and `r` are related by `f` (a `fn` or `rel`). | Doesn't "call" anything. Works for any expression: `f(x) + 1 == r`. |
| `p(x);` | `p` holds for `x` (a `bool` relation). | |
| **Quantifiers** | | |
| `for x in v { … }` | Holds for every element of `v`. | True for an empty `v`. |
| `for i in a..b { … }`  `for i in a..=b { … }` | Holds for every index from `a` up to (not including / including) `b`. | `i` is a math integer. |
| `for x in v: fact;` | One-line form. | |
| `for x: T { … }`  `for a: T, b: U { … }` | Holds for every value of the type. | Mostly useful in lemmas. |
| `exists x in v { … }`  `exists i in a..b: fact;` | Holds for some element or index. | |
| `exists x: T { … }` | There is some `x` of type `T` for which the facts hold. | Handy for naming a helper value. |
| `r == for x in v: x > 0;` | A quantifier as a `bool` value. | Runs to the end of the expression; use parentheses to stop it earlier. |
| `any x: T where cond;` | A value the agent may choose freely, as long as `cond` holds. | Needs `#[weakly_specified]`. Use sparingly; see [Any](intermediate/any.md). |
| **Sequences** | | |
| `v.len()`  `v.is_empty()` | Length. | Also works on strings and maps. |
| `v[i]` | Element `i`. | `i` must be in range wherever this is used. If it might not be, guard it: `i < v.len() => v[i] == 0;`. |
| `v[a..b]`  `v[..b]`  `v[a..]` | A slice. | No `..=` here. |
| `x in v`  `x not in v`  `v.contains(&x)` | Membership. | |
| `v.first()`  `v.last()` | First and last element, as an `Option`. | |
| `v.iter().all(\|x\| p)`  `v.iter().any(\|x\| p)` | Every / some element satisfies `p`. | |
| `v.iter().filter(\|x\| p).count()` | How many elements satisfy `p`. | Great for "is a permutation of". |
| `v.iter().sum()`  `v.iter().filter(\|x\| p).sum()`  `v.iter().map(\|x\| e).sum()` | Sums. | |
| `(a..b).map(\|i\| e).sum()` | Sum over an index range. | Also with `.filter(…)` before `.map`. |
| `v.windows(2).all(\|w\| w[0] <= w[1])` | Every pair of neighbors satisfies the condition. | Only `windows(2)`. |
| `"text"`  `b"text"`  `s.as_bytes()` | Strings and byte strings, as bytes. | |
| **Numbers** | | |
| `+ - * / %` and unary `-` | Math on unbounded integers. | `/` and `%` round down; the divisor must not be zero. |
| `x.abs()`  `a.min(b)`  `a.max(b)`  `x.pow(n)` | As you'd expect. | |
| `x as T` | The same number, seen as type `T`. | Never truncates: `300 as u8` is `300`, and `(-1) as u8` is `-1`. `c as u32` is a `char`'s code point; `n as char` gives `'\0'` for numbers that aren't a `char`, so guard it. |
| `u32::MAX`  `i8::MIN`  `u16::BITS` | Integer limits. | |
| `a & b`  `a \| b`  `a ^ b` | Bitwise and, or, xor. | On non-negative numbers. |
| `a << n`  `a >> n` | `a * 2^n` and `a / 2^n` (rounded down). | No bits fall off: for a 32-bit result, write `(a << n) % 2.pow(32)`. |
| `x.count_ones()`  `x.leading_zeros()`  `x.trailing_zeros()` | Bit counts, as in Rust. | Also `count_zeros`, `leading_ones`, `trailing_ones`. Need a machine integer. |
| `x.rotate_left(n)`  `x.rotate_right(n)` | Bit rotation at `x`'s width. | |
| `x.wrapping_add(y)`  `x.wrapping_sub(y)`  `x.wrapping_mul(y)` | Wrap around at `x`'s width, as Rust does. | |
| **Other values** | | |
| `if c { a } else { b }` | A value chosen by a condition. | `else` is required here. |
| `Some(x)`  `None`  `Ok(x)`  `Err(e)` | As in Rust. | |
| `o.is_some()`  `o.is_none()`  `o.unwrap()` | `Option` helpers. | `unwrap` only where it's `Some`. Use `match` for `Result`. |
| `s.field` | A struct's field. | |
| `S { a: x, b: y }`  `S { a: x, ..s }` | A struct value; the second copies the other fields from `s`. | |
| `E::V`  `E::V(a)`  `E::V { f: a }` | An enum value. | |
| `old(v)` | The value of `&mut` parameter `v` when the function was called. | Not allowed in `requires`, where `v` already means that. |
| `x in range(f)` | `x` is a possible output of `f`. | |
| `x in domain(f)` | `f` has an answer for input `x`. | `f` must take one parameter. |
| **For semantics** | | |
| `#[inductive]` `#[open]` `#[assume]` `#[djinn::ghost]` `Stream<T>` `TotalMap<K, V>` | Specification-only tools for describing things like the semantics of a programming language: inference rules, ghost state, relations left open. | Lean and Rocq backends. See the [notes on these extensions](https://github.com/shenniger/rust-djinn/blob/master/docs/implementation-notes/SPEC_EXTENSIONS.md). |
| **Using Rust** | | |
| `helper(x)` | Call an ordinary Rust function from the same file. | Simple values only: integers, `bool`, `char`, your own types. No sequences. |
| `const K: u32 = 5;` | A constant, declared outside the block. | Literal values only. |
| `const T: &[u32] = &[…];` | A lookup table, declared outside the block. | Use as `T[i]`, `T.len()`. |
| `my_macro!(…)` | Your own macros can produce facts or whole declarations. | Needs the `djinn-expand` helper; see [Macros](intermediate/macros.md). |

## What djinn generates for each `fn`

Besides the function itself, which you call like any Rust function:

| Generated | What it is |
|---|---|
| `f_pre(args) -> bool` | Checks `f`'s preconditions at runtime. |
| `f_checked(args) -> Result<R, djinn::PreconditionFailed>` | Calls `f` if the preconditions hold, returns an error otherwise. For calling djinn from untrusted input. |

## What gets proven

| Obligation | Meaning |
|---|---|
| `f.unambiguous` | At most one answer per input. |
| `f.exists` | At least one answer per valid input. |
| `f.impl_correct` | The code returns that answer, finishes, and never panics. |
| `f.wf` | The specification only indexes in range, divides by non-zero numbers, and meets callees' preconditions. |
| `f.ens_0`, `f.ens_1`, … | Each `#[ensures]` follows from the body. |
| `lemma.holds` | The lemma is true. |
