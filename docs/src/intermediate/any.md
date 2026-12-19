# Any

Everything so far has followed one rule: you decide *what* is computed, and
the agent only decides *how*. `any` is the one exception. It lets you hand a
decision to the agent on purpose.

## What it looks like

Here's a search that may return *any* position of `x`, not necessarily the
first one:

```rust
djinn! {
    // Some position of x in v. Which one, if there are several, is up to the implementation.
    #[weakly_specified]
    #[requires(x in v)]
    #[ensures(v[i] == x)]
    pub fn find(v: &[i32], x: i32) -> i: usize {
        any j: usize where j < v.len() && v[j] == x;
        i == j;
    }
}
```

`any j: usize where …;` introduces a value the agent chooses, limited only by
the `where` clause. Now the agent is free to search from the front, from the
back, in chunks, or with clever bit tricks, and to return whichever match
that strategy happens to find.

Compare this with `exists`, which looks similar but means something very
different. `exists j { … }` says "there is such a `j`", and the function
still has to have exactly one answer. `any j where …` says "pick one, I don't
mind which", and lifts that requirement.

## The rules

Leaving a choice open has consequences, and djinn makes you spell them out:

- **The `where` clause is your entire guarantee.** Whatever it allows, the
  agent may pick. Forget `v[j] == x` above, and any index at all would be a
  legal answer.
- **You have to mark the function.** Every `fn` with an `any` needs
  `#[weakly_specified]`. So does every `fn` that *calls* one, because the
  choice leaks into its result too.
- **Promises must hold for every choice.** An `#[ensures]` has to be true
  whichever value the agent picks, not just the one it happens to pick today.
  That's what makes `ensures(v[i] == x)` above useful to callers.
- **Choices can differ by position.** An `any` inside a `for` loop is a
  separate choice for every position:

  ```rust
  djinn! {
      // every element replaced by something no bigger
      #[weakly_specified]
      pub fn shrink(v: &[u8]) -> out: Vec<u8> {
          out.len() == v.len();
          for i in 0..v.len() {
              any w: u8 where w <= v[i];
              out[i] == w;
          }
      }
  }
  ```

- **A human should read the result.** `cargo djinn status` marks every
  weakly specified function with "review the choices". The proofs show the
  choice is *allowed*; only you can say whether it's *good*.

## When to use it

Use `any` when two things are true: you genuinely don't care which of several
answers you get, **and** something pushes the choice in a good direction.

That something is almost always `cargo djinn optimize`. The best example is
compression. djinn's gzip example says, in essence, that compressed output
may be *any* byte sequence that decompresses back to the input (the real
version also takes a compression level and writes a header):

```rust
djinn! {
    #[weakly_specified]
    pub fn compress(data: &[u8]) -> out: Vec<u8> {
        any o: Vec<u8> where decompress(o) == Some(data);
        out == o;
    }
}
```

Which encoding to produce, how hard to search for matches, how to split the
data into blocks: all of that is left to the agent. And `optimize`, with a
benchmark that measures both speed and output size, pushes those choices
towards good trade-offs.

## When not to use it

Don't use `any` just because spelling something out is tedious. Error
messages are the classic temptation:

```rust
djinn! {
    #[weakly_specified]
    pub fn checked_div(a: u32, b: u32) -> out: Result<u32, String> {
        if b == 0 {
            any msg: String where msg.len() >= 10;    // some message, I don't care which
            out == Err(msg);
        } else {
            exists q: u32 { q == a / b; out == Ok(q); }
        }
    }
}
```

This works, but nothing pushes the agent towards a *good* message, and the
next implementation (or the next optimization round) may pick a different
one. Every caller now needs `#[weakly_specified]`, and every one of them
needs a human to look at it. Writing the message out, or using an error enum,
is less work in the end. If typing out the details is what's bothering you,
ask an agent to help you write the specification instead.

A good rule of thumb: if you can't name the benchmark that will make the
choice better, you probably want a fully specified function.
