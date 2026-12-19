# Rules, restrictions and traps

Precise rules of the specification language (Lean backend), including the
ones the book simplifies away. Each was checked against the implementation.

## Declarations

- `pub fn f(args) -> r: T { facts }` is implemented and must have exactly one
  answer per valid input. `-> T` without a name names the output `result`.
  A `fn` needs an output: a return value, a `&mut` parameter, or both.
- `pub rel f(args) -> r: T { … }` is never implemented and may have any
  number of answers, including none. A rel without an output
  (`pub rel p(x: T) { … }`) is a predicate: use it as `p(x);`, `!p(x)`,
  `b == p(x)`.
- `int` (unbounded) is allowed in rel signatures and in binders
  (`exists k: int`), never in a `fn` signature.
- `lemma name { … }` / `lemma name: fact;` has no parameters and no `pub`,
  takes only `#[cfg]` and `#[override_smoke_test]`, and cannot be called.
- Types used by declarations (structs with named fields, enums) are declared
  as ordinary Rust items in a file with a `djinn!` block. No generics, no
  tuples, no tuple structs, no `self` parameters, no floats, no `HashSet` or
  `BTreeMap`, no `Box`/`Rc` (except in `#[djinn::ghost]` types). `HashMap`
  keys must be integers. Strings are their UTF-8 bytes.
- Names form one namespace across all specification files of a crate.

## Facts

- Every fact ends with `;`. No `let`, `return`, `=`, `+=`, loops or `?`.
- `cond => fact;` takes exactly one fact on the right. For several, use
  `if cond { … }`.
- **A statement `if` may not mention the return output in its condition.**
  Write `r > 0 => …;`, `match`, or `cases { … }` instead. (`&mut` outputs and
  value-level `if c { a } else { b }` are not affected.)
- No shadowing: a binder (`for x`, `exists x`, pattern variable) may not
  reuse a name already in scope.
- `match` works on user enums, `Option` and `Result`, never on integers or
  `bool`. Patterns: `E::V`, `E::V(a, _)`, `E::V { f, .. }`, `Some(x)`, `None`,
  `Ok(x)`, `Err(e)`, `_`. No nested patterns, guards, literals or `|`. It must
  be exhaustive, and an arm that says nothing is written `{ true; }`.
- `for x: T { … }` and `exists x: T { … }` (quantifying over a type) need a
  block; the colon form is for sequences and ranges only.
- A colon-form quantifier as a value runs to the end of the expression, and
  in the condition of an `if` (or a `match` scrutinee) it ends at the `{`:
  `if exists y in v: exists z in v: y != z { … }` works. Elsewhere, use
  parentheses to end it early.
- `match` on the output is allowed (`match r { Some(k) => { … } None => { … } }`),
  but the smoke-test can't check `match` on `Option` or `Result` at all.
- `i in a..b` is not a membership test; ranges only appear after `for`,
  `exists`, in slices `s[a..b]` (no `..=` there) and before `.map(…).sum()`.

## Numbers

- Arithmetic is on mathematical integers: it never overflows. Only inputs and
  outputs have machine types, so the output type must hold the answer.
- `/` and `%` round toward minus infinity (Euclidean), unlike Rust's `/` on
  negative numbers, and need a non-zero divisor.
- `x as T` keeps the value: `300 as u8` is 300, `(-1) as u8` is -1. Only as
  the receiver of a bit method (`(e as u32).count_ones()`) does it mean the
  low bits. `n as char` gives `'\0'` for values that aren't a `char`.
- Shifts are math: `a << n` is `a * 2^n`, `a >> n` is `a / 2^n`. Wrapping must
  be explicit: `% 2.pow(32)`, or `(x as u32).wrapping_mul(y)`.
- `usize` is 64 bits: verified crates only build for 64-bit targets.

## Calls and relations

- `f(x) == r;` relates `x` and `r`; nothing is "called". A call nested in a
  larger expression means "*some* answer of `f`".
- **Trap:** for a rel with several answers, `perm(v) != r` means "some
  rearrangement differs from `r`" (almost always true), not "`r` is not a
  rearrangement". Write `!(perm(v) == r)`, or name the answer in a hypothesis:
  `for t: Vec<i32> { perm(v) == t => … }`. `fn` callees have one answer, so
  the trap only applies to rels.
- `x in domain(f)`: `f` has an answer for `x` (`f` takes one parameter).
  `x in range(f)`: `x` is an answer of `f` for some input (`f` has one
  output). The smoke-test supports `range` only for scalar-input `f`, and
  `domain` not at all.
- Ordinary Rust functions of the specification file can be called from facts
  if their signatures only use integers, `bool`, `char`, user types, `Option`
  and `Result` of those. Their code becomes part of the specification.

## Partial operations

- `v[i]`, `a / b`, `o.unwrap()`, slices and callees' preconditions must be
  defined wherever they're used (the `wf` obligation).
- **Blind spot:** an undefined operation evaluates to `0` in Lean, and if that
  makes another fact false, `wf` holds vacuously and misses it. Guard the
  operation in the fact itself (`i < v.len() => v[i] == 0;`) or require what
  makes it defined.
- `&&` and `||` short-circuit for definedness: `i < v.len() && v[i] > 0` is
  fine.

## Recursion

- Every self-recursive `fn` or `rel` needs `#[decreases(e)]` (lexicographic:
  `#[decreases(a, b)]`). Mutual recursion needs `#[inductive]` rels.
- Termination is proved automatically (by `omega`), and **only sees facts that
  are local to the recursive call**: arithmetic on the parameters, the
  precondition's plain inequalities, and `=>` premises in front of the call. It does not see facts inside quantifiers or other rels, and it
  can't reason about `a % b < b` with a variable `b`.
  Fix: restate the needed fact as a premise right before the call. Example
  (tree in a flat list, children at earlier positions):
  `da < i && db < i => v == value(nodes, i - 1 - da) + value(nodes, i - 1 - db);`
  With the well-formedness precondition the premise is always true, so the
  meaning is unchanged.
- The smoke-test unfolds recursion at most 6 times and reports `unsupported`
  beyond that.

## `any` (implementer's choice)

- `any x: T where c;` lets the implementation pick any `x` satisfying `c`.
  The `fn` and every `fn` calling it need `#[weakly_specified]`. Every
  `#[ensures]` must hold for every possible choice. Only use it when the user
  explicitly wants a free choice, usually for `optimize`.

## Macros

- Need the `djinn-expand` driver (`DJINN_EXPAND`). Use `tt` matchers, not
  `expr`. Expand to `djinn! { … }` (declarations), `djinn::stmts! { … }`
  (facts) or `djinn::expr! { … }` (a value).
- Known bugs: binder names passed in by the caller (`for $i in …`) get renamed
  inside function bodies but not where they're used ("unknown variable");
  a declaration generated by a macro can't use an enum written by hand in the
  same file (declare the enum inside the macro instead).
