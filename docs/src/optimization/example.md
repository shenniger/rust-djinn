# An end-to-end example

Let's walk through optimizing a sorting function, from specification to a
version 64 times faster than the first. This is the `example/sort` crate from
the checkout, so you can follow along, and the numbers are from a real run.

## 1. The specification

```rust
use djinn::djinn;

djinn! {
    // `perm` relates a list to each of its permutations.
    #[total]
    pub rel perm(list: &[i32]) -> t: Vec<i32> {
        t.len() == list.len();
        for x in list {
            t.iter().filter(|y| y == x).count() == list.iter().filter(|y| y == x).count();
        }
    }

    // Sort in place: v ends up as the sorted permutation of what it was.
    pub fn sort(v: &mut Vec<i32>) {
        perm(old(v)) == v;
        for i in 0..v.len() - 1 { v[i] <= v[i + 1]; }
    }
}
```

Notice there's no hint of an algorithm. As far as the specification is
concerned, insertion sort and quicksort are the same thing.

(Wondering about `v.len() - 1` when `v` is empty? Arithmetic in
specifications uses math integers, so that's `-1`, the range `0..-1` is
empty, and the line says nothing. No underflow.)

## 2. A first implementation

Run `cargo djinn implement` and let an agent write a first version. Agents
tend to start with something simple that's easy to prove: in our case, an
insertion sort.

```sh
cargo djinn implement
cargo djinn status       # → ok
```

## 3. A benchmark

What should "faster" mean? Let's say: sorting a few thousand random
numbers. In `src/bench.rs`:

```rust
pub fn workload() {
    let mut x: u32 = 0x1234_5678;
    let mut v: Vec<i32> = Vec::with_capacity(8192);
    for _ in 0..8192 {
        x ^= x << 13;
        x ^= x >> 17;
        x ^= x << 5;
        v.push((x as i32) >> 8);
    }
    crate::sort(&mut v);
    std::hint::black_box(&v);
}
```

The input is pseudo-random but the same every time, so every round is
measured on the same data. Register it in `Cargo.toml`:

```toml
[package.metadata.djinn]
namespace = "SortProg"
bench = "bench::workload"
```

and add `pub mod bench;` to `src/lib.rs`.

## 4. Measure

```sh
cargo djinn bench
```

```
== bench: 4.677 ms per iteration (…)
```

Insertion sort on 8192 numbers is slow: almost five milliseconds. Plenty of
room.

## 5. Optimize

```sh
cargo djinn optimize --cycles 2 --limit 40 --agent claude
```

Here's what happened in our run:

| Round | What the agent did | Time | Speedup | Cost | Took |
|---|---|---|---|---|---|
| start | insertion sort | 4.677 ms | 1× | | |
| 1 | Shell sort | 230.68 µs | 20× | $2.68 | 8 min |
| 2 | quicksort down to runs of 16, then one insertion pass | 73.00 µs | 64× | $5.75 | 14 min |

Each round, the agent had to rewrite not just the code but the proofs too.
The recursive quicksort is quite a bit harder to prove correct than
insertion sort. You didn't have to look at any of it.

`cargo djinn status` now shows a summary line with the speedup, and the full
history is in `.djinnscratch/optimize.json`.

## 6. Check that it's real

Two quick sanity checks before trusting a big speedup:

- **Is it faster on other data, too?** Add a held-out benchmark with, say,
  mostly sorted input and a few duplicates, and run
  `cargo djinn bench --heldout`. (A quicksort that picks bad pivots can be
  very slow on sorted input. The held-out benchmark is how you'd find out.)
- **Is it faster on other machines?** If you have
  [benchyard](benchyard.md) running, measure the result against an older
  version, on every machine type:

  ```sh
  cargo djinn bench --paired --against checkpoint \
      --bench-wrapper "djinn-benchyard paired-wrapper --tier accept"
  ```

## 7. Keep going

Two rounds took us from 4.7 ms to 73 µs. From here on, improvements get
smaller and noise starts to matter more. This is a good time to:

- make the benchmark more varied (several sizes, sorted and reverse-sorted
  input), using [`bench_points`](benchmarks.md#several-points-bench_points);
- move the measurements to [benchyard](benchyard.md) and switch to
  `--paired --judge weighted`;
- let it run for a while longer, alternating between Codex and Claude.

## Try it yourself

```sh
# in the checkout:
cd example/sort
cargo djinn clean                     # set the current solution aside (it's backed up)
cargo djinn implement                 # get a fresh first version
cargo djinn bench
cargo djinn optimize --cycles 2 --limit 10
```

Your agent will probably take a different path than ours did. That's fine:
whatever it ends up with is proven correct.

When you're done, `cargo djinn clean --list` shows the backups, and
`cargo djinn clean --restore ID` brings back the version that shipped with the
example. (Or just `git checkout .` in the checkout.)
