# Lemmas and ensures

A specification says what a function computes. Sometimes you also want to say
what *follows* from that: a property you're confident of, that you want
checked, and that others can rely on. djinn has two tools for this.

## `#[ensures]`: a promise to callers

Here's a three-way minimum, built from a two-way one:

```rust
djinn! {
    pub fn min(a: i32, b: i32) -> r: i32 { r <= a; r <= b; r == a || r == b; }

    #[ensures(r <= a && r <= b && r <= c)]
    pub fn min3(a: i32, b: i32, c: i32) -> r: i32 {
        r == min(min(a, b), c);
    }
}
```

The body defines `min3` through `min`. The `#[ensures]` states a consequence:
the result is no bigger than any of the three. It doesn't change what `min3`
means. Instead, it's an extra claim the agent has to prove, from the body.

Why bother? Two reasons. First, it's a check on yourself: if the property
doesn't actually follow, you'll hear about it (the smoke-test tries it too).
Second, other djinn functions that call `min3` can use the property directly,
without having to work it out from the body again. For a function with a
complicated definition, a few well-chosen `ensures` make it much easier to
use.

One thing an `ensures` can't do is *fix* a specification. If your body is
ambiguous, adding `#[ensures]` won't make it less so: the missing fact has to
go in the body.

## Lemmas: facts about the whole specification

Sometimes the property you care about isn't about one function. "`min`
doesn't care about the order of its arguments" talks about two calls. A
`lemma` states it:

```rust
djinn! {
    lemma min_commutes {
        for a: i32, b: i32, m: i32, n: i32 {
            min(a, b) == m && min(b, a) == n => m == n;
        }
    }
}
```

Read it as: "for all `a` and `b`, if `min(a, b)` is `m` and `min(b, a)` is
`n`, then `m` and `n` are the same." The agent has to prove it from the
definitions alone, and the smoke-test looks for counterexamples while you
type.

A lemma changes nothing about what your functions mean, and nothing can call
it. It's purely a statement that something is true, checked by the proof
assistant. That makes lemmas the right place for the handful of properties
that a reader of your specification should be able to find in one place:
"the parser and the printer are inverses", "encoding never makes the data
longer than this", "these two definitions agree".

## Use them sparingly

Each `ensures` and each lemma is another proof the agent has to write, and
another statement you have to read. Write the ones that check something you
actually worry about, or that callers actually need, and skip the rest.
