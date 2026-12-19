# Patterns

Each pattern below has been through `cargo djinn smoke-test` (where the
smoke-test supports it) and `cargo djinn translate` plus a Lean build of the
generated statements. Adapt them; don't reinvent them.

## Recognize the answer (no algorithm)

```rust
#[requires(for i in 1..v.len(): v[i - 1] <= v[i])]
pub fn lower_bound(v: &[i32], x: i32) -> r: usize {
    r <= v.len();
    for i in 0..r { v[i] < x; }
    for i in r..v.len() { x <= v[i]; }
}
```

## Output type big enough

`abs(x: i32) -> r: i32` has no output for `i32::MIN`. Use `-> r: i64`:

```rust
pub fn abs(x: i32) -> r: i64 { r >= 0; r == x || r == -x; }
```

## Multisets: count, and name the idea

```rust
#[total]
pub rel perm(v: &[i32]) -> t: Vec<i32> {
    t.len() == v.len();
    for x in v { t.iter().filter(|y| y == x).count() == v.iter().filter(|y| y == x).count(); }
}
pub fn sort(v: &[i32]) -> r: Vec<i32> {
    perm(v) == r;
    for i in 1..r.len() { r[i - 1] <= r[i]; }
}
```

Membership (`x in r` both ways) is ambiguous: `[0, 1, 0]` admits `[0, 1, 1]`.

## In-place update: pin down everything

```rust
pub fn reverse(v: &mut Vec<i32>) {
    v.len() == old(v).len();                       // don't forget the length
    for i in 0..v.len() { v[i] == old(v)[v.len() - 1 - i]; }
}
```

## Tie-breaking ("the first match")

```rust
pub fn first_index(v: &[i32], x: i32) -> r: Option<usize> {
    if x in v {
        exists i: usize { r == Some(i); i < v.len(); v[i] == x; for j in 0..i { v[j] != x; } }
    } else {
        r == None;
    }
}
```

## Distinct values, in order of first occurrence

```rust
pub fn dedup(v: &[i32]) -> r: Vec<i32> {
    for x in v: x in r;
    for x in r: x in v;
    for i in 0..r.len() { for j in 0..i: r[j] != r[i]; }
    // r[i - 1] occurs in v before r[i] first does
    for i in 1..r.len() {
        exists p in 0..v.len() { v[p] == r[i - 1]; for q in 0..p: v[q] != r[i]; }
    }
}
```

No length fact is needed: distinct elements plus membership both ways fix it.

## The best answer: "this good, and nothing better"

```rust
#[requires(adj.len() == n * n && a < n && b < n)]
pub rel walk(adj: &[bool], n: usize, a: usize, b: usize) -> p: Vec<usize> {
    p.len() >= 1; p[0] == a; p[p.len() - 1] == b;
    for i in 0..p.len() { p[i] < n; }
    for i in 1..p.len() { adj[p[i - 1] * n + p[i]]; }
}
#[requires(adj.len() == n * n && a < n && b < n)]
pub fn distance(adj: &[bool], n: usize, a: usize, b: usize) -> d: Option<usize> {
    match d {
        Some(k) => {
            exists p: Vec<usize> { walk(adj, n, a, b) == p; p.len() == k + 1; }
            for q: Vec<usize> { walk(adj, n, a, b) == q => q.len() >= k + 1; }
        }
        None => { for q: Vec<usize> { walk(adj, n, a, b) == q => false; } }
    }
}
```

"There is none" is `for q: T { rel(…) == q => false; }`. (The smoke-test
can't check this one at all: quantifiers over lists, `match` on `Option`.) A yes/no question
about a rel uses `c => exists …;` and `!c => for … => false;`.

## Inverse functions: write one direction

```rust
pub fn print_digit(d: u8) -> s: Vec<u8> { s.len() == 1; s[0] == 48 + d % 10; }

#[requires(s in range(print_digit))]
pub fn parse_digit(s: &[u8]) -> d: u8 { d < 10; print_digit(d) == s; }
```

Without `d < 10` it's ambiguous (`0` and `10` both print as `"0"`): the
parser's uniqueness checks that the printer is injective.

## Canonical encodings

The decoder defines the format; the encoder is "decodes back, and looks like
this":

```rust
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Run { pub byte: u8, pub count: u8 }

#[decreases(runs.len())]
pub rel decode(runs: &[Run]) -> s: Vec<u8> {
    if runs.is_empty() { s.is_empty(); } else {
        exists p: Vec<u8> {
            decode(runs[..runs.len() - 1]) == p;
            s.len() == p.len() + runs[runs.len() - 1].count;
            s[..p.len()] == p;
            for k in p.len()..s.len() { s[k] == runs[runs.len() - 1].byte; }
        }
    }
}
pub fn rle_encode(s: &[u8]) -> runs: Vec<Run> {
    decode(runs) == s;
    for i in 0..runs.len() { runs[i].count >= 1; }
    for i in 1..runs.len() { runs[i - 1].byte != runs[i].byte || runs[i - 1].count == 255; }
}
```

## Several results from one relation

```rust
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PathParts { pub dir: Vec<u8>, pub name: Vec<u8> }

#[requires(b'/' in path)]
pub rel split(path: &[u8]) -> parts: PathParts {
    path.len() == parts.dir.len() + 1 + parts.name.len();
    path[..parts.dir.len()] == parts.dir;
    path[parts.dir.len()] == b'/';
    path[parts.dir.len() + 1..] == parts.name;
    b'/' not in parts.name;
}
#[requires(b'/' in path)]
pub fn basename(path: &[u8]) -> n: Vec<u8> {
    exists p: PathParts { split(path) == p; n == p.name; }
}
```

## Preconditions or errors

```rust
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DivError { ByZero }

#[requires(b != 0)]
pub fn divide(a: u32, b: u32) -> r: u32 { r == a / b; }

pub fn checked_divide(a: u32, b: u32) -> r: Result<u32, DivError> {
    if b == 0 { r == Err(DivError::ByZero); } else { exists q: u32 { q == a / b; r == Ok(q); } }
}
```

Use a precondition when callers already know the input is fine (other djinn
functions must prove it; Rust callers can use `divide_checked`), an error for
outside input.

## Text

```rust
pub fn word_count(s: &str) -> n: usize {
    n == (0..s.len()).filter(|i| s[i] != b' ' && (i == 0 || s[i - 1] == b' ')).map(|i| 1).sum();
}
pub fn shout(s: &str) -> r: String {
    r.len() == s.len();
    for i in 0..s.len() {
        if b'a' <= s[i] && s[i] <= b'z' { r[i] == s[i] - 32; } else { r[i] == s[i]; }
    }
}
```

## Bits and wrapping

```rust
pub fn reverse_bits(x: u8) -> r: u8 {
    for i in 0..8 { (r >> i) % 2 == (x >> (7 - i)) % 2; }
}
pub fn fnv_step(h: u32, b: u8) -> r: u32 {
    r == ((h ^ b) * 16777619) % 2.pow(32);   // without % 2.pow(32): no output
}
```

## Recursion with unbounded integers

```rust
#[requires(0 <= n <= v.len())]
#[decreases(n)]
pub rel prefix_sum(v: &[i32], n: int) -> s: int {
    if n == 0 { s == 0; } else { s == prefix_sum(v, n - 1) + v[n - 1]; }
}
#[requires(v.len() <= 1000000)]          // so that the sum fits into an i64
pub fn total(v: &[i32]) -> r: i64 { r == prefix_sum(v, v.len()); }
```

## Trees as flat lists

No `Box`: store nodes in a list, children by backward offset, and restate the
termination fact before the recursive calls (see rules.md, Recursion).

```rust
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Node { Num(i32), Add(u32, u32), Mul(u32, u32) }

#[requires(0 <= i < nodes.len())]
pub rel children_ok(nodes: &[Node], i: int) -> ok: bool {
    match nodes[i] {
        Node::Num(_) => { ok == true; }
        Node::Add(da, db) => { ok == (da < i && db < i); }
        Node::Mul(da, db) => { ok == (da < i && db < i); }
    }
}
pub rel well_formed(nodes: &[Node]) -> ok: bool {
    ok == (for i in 0..nodes.len(): children_ok(nodes, i));
}
#[requires(0 <= i < nodes.len() && well_formed(nodes))]
#[decreases(i)]
pub rel value(nodes: &[Node], i: int) -> v: int {
    match nodes[i] {
        Node::Num(x) => { v == x; }
        Node::Add(da, db) => { da < i && db < i => v == value(nodes, i - 1 - da) + value(nodes, i - 1 - db); }
        Node::Mul(da, db) => { da < i && db < i => v == value(nodes, i - 1 - da) * value(nodes, i - 1 - db); }
    }
}
```

## Does a solution exist? (`domain`)

```rust
pub rel square_root(n: u32) -> r: u32 { r * r == n; }

pub fn exact_sqrt(n: u32) -> r: Option<u32> {
    if n in domain(square_root) {
        exists s: u32 { square_root(n) == s; r == Some(s); }
    } else {
        r == None;
    }
}
```

## State and invariants

```rust
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Transfer { pub from: usize, pub to: usize, pub amount: u64 }

pub rel allowed(b: &[u64], t: Transfer) -> ok: bool {
    ok == (t.from < b.len() && t.to < b.len() && t.from != t.to
           && t.amount <= b[t.from] && b[t.to] + t.amount <= u64::MAX);
}
pub rel apply(b: &[u64], t: Transfer) -> after: Vec<u64> {
    after.len() == b.len();
    if allowed(b, t) {
        for i in 0..b.len() {
            i == t.from => after[i] == b[i] - t.amount;
            i == t.to => after[i] == b[i] + t.amount;
            i != t.from && i != t.to => after[i] == b[i];
        }
    } else {
        for i in 0..b.len() { after[i] == b[i]; }
    }
}
pub fn transfer(b: &mut Vec<u64>, t: Transfer) -> done: bool {
    done == allowed(old(b), t);
    apply(old(b), t) == b;
}
lemma money_is_conserved {
    for b: Vec<u64>, t: Transfer, after: Vec<u64> {
        apply(b, t) == after => after.iter().sum() == b.iter().sum();
    }
}
```

## Promises to callers

`#[ensures(cond)]` states a consequence that callers may use; it must follow
from the body and can't fix an ambiguous body:

```rust
#[ensures(r <= a && r <= b && r <= c)]
pub fn min3(a: i32, b: i32, c: i32) -> r: i32 { r == min(min(a, b), c); }
```
