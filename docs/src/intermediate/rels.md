# Rels

A `fn` is a promise: for every input, exactly one answer, and some code that
computes it. A `rel` makes no such promise. It's a named set of facts that
relates inputs to outputs, nothing more. It's never implemented, never turned
into code, and it costs nothing at runtime. It exists so that your `fn`s can
talk about things.

| | `fn` | `rel` |
|---|---|---|
| Becomes Rust code | yes | no |
| Must have exactly one answer | yes | no: one, many or none are all fine |
| Can be called from ordinary Rust | yes | no |
| May use `int` (unbounded integers) | no | yes |

You met one rel in [Djinn by Example](../by-example.md#3-sorting-and-why-counting-matters):
`perm`, which relates a list to all of its rearrangements. Here are a few
more things rels can do.

## Rels can have many answers, or none

This rel relates a number to its square root:

```rust
djinn! {
    pub rel square_root(n: u32) -> r: u32 {
        r * r == n;
    }
}
```

For `9` there's exactly one answer, `3`. For `10` there's none at all. As a
`fn`, that would be an error ("no output for some input"). As a `rel`, it's
perfectly fine: it just describes which pairs belong together.

## Asking whether there is an answer: `domain`

That "none at all" turns out to be useful. `n in domain(square_root)` asks:
does `square_root` have an answer for `n`? In other words, is `n` a perfect
square?

```rust
djinn! {
    pub fn is_square(n: u32) -> b: bool {
        b == (n in domain(square_root));
    }

    pub fn exact_sqrt(n: u32) -> r: Option<u32> {
        if n in domain(square_root) {
            exists s: u32 { square_root(n) == s; r == Some(s); }
        } else {
            r == None;
        }
    }
}
```

Notice that we never said how to *find* a square root, or how to check that
there isn't one. We described what a square root is, and asked whether one
exists. The agent has to work out the rest, and prove it.

This scales up remarkably well. The sudoku example in the checkout defines a
rel `completion(g)`, relating a puzzle to every valid filled-in grid. Then the
solver is specified like this:

```rust
#[ensures(a.is_some() == (g in domain(completion)))]
pub fn solve(g: &[u8]) -> a: Option<Vec<u8>> {
    if g in domain(completion) {
        a.is_some();
        completion(g) == a.unwrap();
        // ... and among all completions, the lexicographically first one
    } else {
        a == None;
    }
}
```

"Return a solution if there is one, and `None` if there isn't." The second
half is the hard part of any solver, and in djinn, it's one line.

`range` is the mirror image: `x in range(f)` asks whether `x` is an answer of
`f` for *some* input. You've seen it in [Effective
Djinn](../by-example.md#6-a-parser-for-free),
where a parser is defined as "whatever the printer can print".

## Unbounded integers

A `rel` may take and return `int`, a math integer with no size limit. This is
handy for counts, indices and intermediate values, where you don't want to
think about which machine type is big enough:

```rust
djinn! {
    #[requires(0 <= n <= v.len())]
    #[decreases(n)]
    pub rel prefix_sum(v: &[i32], n: int) -> s: int {
        if n == 0 { s == 0; } else { s == prefix_sum(v, n - 1) + v[n - 1]; }
    }
}
```

The sum of a million `i32`s doesn't fit into an `i32`, but it fits into an
`int` without anyone having to think about it. (This one is recursive; see
[Recursion](recursion.md).)

## Yes/no rels

A rel can also just answer yes or no. Give it a `bool` output:

```rust
djinn! {
    pub rel sorted(v: &[i32]) -> b: bool {
        b == (for i in 1..v.len(): v[i - 1] <= v[i]);
    }
}
```

Then use it as a fact (`sorted(v);`), negated (`!sorted(v)`), or in a
precondition (`#[requires(sorted(v))]`). This is one of the simplest ways to
make a specification read like prose.

## `#[total]`: promising at least one answer

Because a rel may have no answers at all, it's easy to define one that's
accidentally empty, say with two contradicting facts. Everything that uses
it then quietly means nothing. If you know your rel should have an answer for
every input, say so:

```rust
djinn! {
    #[total]
    pub rel perm(v: &[i32]) -> t: Vec<i32> { /* … */ }
}
```

`#[total]` asks the agent to prove that every valid input has at least one
answer.

## When to write a rel

Write a rel when a concept comes up more than once, when it has a name in
your head ("is a permutation of", "is a valid move"), or when the natural
description allows several answers and a `fn` then picks one. Your
specification will get shorter, and each piece easier to check.
