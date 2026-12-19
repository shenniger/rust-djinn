# Optimization

Here's a nice consequence of letting djinn write your code: you can let it
make your code faster, too, without any risk of breaking it.

`cargo djinn optimize` runs a loop:

1. **Propose.** An agent writes a faster version of your implementation.
2. **Prove.** The new version has to pass the full verification, just like
   the first one did.
3. **Time.** djinn measures it on a benchmark you wrote.
4. **Keep it if it's faster.** If it's proven *and* faster, it becomes the
   new version. Otherwise it's thrown away.

Since every accepted version is proven against the same specification, the
agent can try wild things (new algorithms, lookup tables, clever bit tricks)
and you never have to wonder whether it broke something.

How well does this work? djinn's gzip example went from a straightforward
first implementation to a decompressor that, in our measurements, beats
libdeflate and zlib-ng. It took about a hundred rounds.

## The quick version

You need two things: a verified crate (see [First steps](../first-steps.md))
and a **benchmark**, a function that exercises your code. For `count_negative`
in `example/clamp`, it could look like this, in `src/bench.rs`:

```rust
pub fn workload() {
    let v: Vec<i32> = (0..10_000).map(|i| (i * 7919) % 10_007).collect();
    std::hint::black_box(crate::count_negative(&v));
}
```

Add `pub mod bench;` to `src/lib.rs`, and tell djinn about it in
`Cargo.toml`:

```toml
[package.metadata.djinn]
namespace = "MyCrate"
bench = "bench::workload"
```

Now time it:

```sh
cargo djinn bench
```

```
== bench: 5.72 µs per iteration (median of 5 batches × 39320 iterations; spread 2.3%)
```

And have it optimized:

```sh
cargo djinn optimize --cycles 3 --limit 10
```

That runs at most three rounds and stops at about ten dollars. Each round
takes a few minutes to an hour, depending on the agent and how hard the code
is. Run `cargo djinn status` afterwards to see how much faster it got.

A few useful things to know:

- **Ctrl-C is safe.** It stops the agent and puts back the last good
  version.
- **Restarting continues where you left off.** `--cycles` and `--limit` count
  over the whole history, so you can't overspend by restarting.
- **Pick the agent with `--agent`.** Codex rounds tend to be quick and cheap.
  Claude rounds take longer and cost more, but sometimes find bigger wins.
  Alternating between them works well.

## The rest of this section

- [Setting up djinn-benchyard](benchyard.md): when your laptop's timings
  aren't good enough anymore, run the measurements on a fleet of quiet
  machines.
- [Writing good benchmarks](benchmarks.md): the benchmark *is* your
  definition of "faster", so it's worth getting right.
- [Things to keep in mind](considerations.md): noise, cost, and how not to
  fool yourself.
- [An end-to-end example](example.md): a sorting function, from
  insertion sort to 64 times faster.

> [!NOTE]
> The full reference for `optimize` (every option, the statistics behind the
> accept/reject decision, and how to drive it from your own scripts) is in
> the [implementation
> notes](https://github.com/shenniger/rust-djinn/blob/master/docs/implementation-notes/OPTIMIZE.md).
