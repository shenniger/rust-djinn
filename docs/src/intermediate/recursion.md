# Recursion

Some things are easiest to define in terms of themselves. The sum of a list
is its last element plus the sum of the rest. A decoded file is the last
block decoded, appended to everything before it. djinn lets `rel`s and `fn`s
refer to themselves, as long as you show that the recursion ends.

## A first recursive rel

```rust
djinn! {
    #[requires(0 <= n <= v.len())]
    #[decreases(n)]
    pub rel prefix_sum(v: &[i32], n: int) -> s: int {
        if n == 0 { s == 0; } else { s == prefix_sum(v, n - 1) + v[n - 1]; }
    }

    #[requires(v.len() <= 1000000)]   // so that the sum fits into an i64
    pub fn total(v: &[i32]) -> r: i64 {
        r == prefix_sum(v, v.len());
    }
}
```

`prefix_sum(v, n)` is the sum of the first `n` elements. The interesting line
is `#[decreases(n)]`. It names a quantity that gets smaller with every
recursive call (here, `n` becomes `n - 1`) and can't go below zero (the
precondition). That's enough to know the recursion ends, and djinn checks it
automatically.

Without the ending, a "definition" like `s == f(n) + 1` could be satisfied by
nothing or by anything, and you'd never notice. That's why every recursive
declaration needs a `#[decreases]`.

## Recursion in the specification isn't recursion in the code

`total` is defined through a recursive rel, but that says nothing about how
it's implemented. The agent is free to write a plain loop, or to sum in
chunks, or to use SIMD. The recursion is only there to *define* what the sum
is.

This is worth remembering when you choose how to write something: pick the
definition that's clearest, not the one that would run fastest. With
specifications, those are independent questions.

## Tips

**Recurse on something that obviously shrinks.** The examples in the
checkout recurse on a length (`n - 1`), or on a prefix of a list
(`ts[..ts.len() - 1]`, with `#[decreases(ts.len())]`). djinn's automatic
termination check handles simple arithmetic like this well. Something like
Euclid's algorithm, which recurses from `(a, b)` to `(b, a % b)`, is correct
but beyond what the automatic check can see. If that happens, look for a
different way to state the same thing.

**Count from the end.** If a natural definition walks a list from the
front, try counting the remaining elements instead of the current position:
then the number shrinks with every step, and `#[decreases(remaining)]` just
works. The LZ77 example in the checkout is written this way.

**Several measures.** `#[decreases(a, b)]` means: `a` gets smaller, or `a`
stays the same and `b` gets smaller. That covers nested recursions.

**The smoke-test gives up early.** It only unfolds a recursive definition a
few times, so for recursive rels it often reports `unsupported`. That's not
a problem with your specification, just a limit of the quick check.
