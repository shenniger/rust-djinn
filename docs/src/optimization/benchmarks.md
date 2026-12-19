# Writing good benchmarks

LLMs are really good at "make number go up"-style tasks. So let's give them
a number!

## Basic example

A benchmark is a public function in your crate, usually in `src/bench.rs`,
that you point to from `Cargo.toml`:

```toml
[package.metadata.djinn]
bench = "bench::workload"
```

```rust
pub fn workload() {
    // a deterministic pseudo-random input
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

djinn calls `workload()` over and over, in a release build, and reports the
time per call.

## Do

**Use realistic inputs.** If your real data is mostly sorted, benchmark on
mostly sorted data. If it's text, use text. An optimizer tuned on random
numbers may do strange things on real data. (While optimizing gzip, one
change looked great on our synthetic text and made real binary files 2–3%
worse.)

**Mix several kinds of input.** Short and long, easy and hard. One kind of
input invites tricks that only help that kind.

**Make it deterministic.** Use a fixed seed, as above, so that every round
sees the same input. Otherwise you're measuring luck.

**Use `std::hint::black_box`** on results. Otherwise the compiler may notice
you never use them and skip the work entirely.

**Aim for at least a few microseconds per call.** Very short calls are hard
to time precisely.

## Don't

**Don't spend most of the time building inputs.** In the example above,
generating 8192 numbers is cheap next to sorting them. If it weren't, the
optimizer couldn't make much of a difference. For big inputs, build them
once, for example in a `std::sync::OnceLock`, or read them from files (see
below).

**Don't measure things the agent can't change.** Printing, allocating huge
buffers you don't need, reading files on every call: all of that is noise
from the optimizer's point of view.

## Several points: `bench_points`

Often you care about more than one situation: small and large inputs,
different file types, or the levels of a compressor. Give each one a
number, and djinn measures them separately:

```toml
[package.metadata.djinn]
bench = "bench::workload"
bench_points = [1, 2, 3, 4]
```

```rust
pub fn workload(point: usize) -> usize {
    let input = match point {
        1 => small_input(),
        2 => large_input(),
        3 => mostly_sorted_input(),
        _ => text_input(),
    };
    let out = crate::compress(input);
    out.len()      // a size, or 0 if you don't have one
}
```

With points, the workload returns a number: a **size** that should be as
small as possible (the compressed length, say), or `0` if size doesn't
matter. If you return sizes, djinn accepts a new version when it improves the
trade-off between time and size without making anything worse.

`cargo djinn bench` then prints a table with one line per point, and
`cargo djinn bench --points 2,3` measures just those.

## Data files

Put larger inputs in a `bench-data/` directory in your crate. djinn makes it
available to the agent's sandbox without copying it, and you can find it at
`concat!(env!("CARGO_MANIFEST_DIR"), "/bench-data")`.

## A held-out set

To check that the optimizer isn't overfitting to your benchmark, keep a
second benchmark that it never sees:

```toml
[package.metadata.djinn]
bench = "bench::workload"
bench_heldout = "bench::workload_heldout"
```

Give it different inputs of the same kind. Now and then, run
`cargo djinn bench --heldout`. If the main benchmark keeps getting faster but
the held-out one doesn't, the agent is tuning for your specific inputs, and
it's time to make the benchmark more varied.

A held-out set only works if the agent can't peek at it. Put its code and
data outside `src/`, and list them in `heldout_paths`, so they're left out of
the agent's sandbox:

```toml
[package.metadata.djinn]
bench_heldout = "bench::workload_heldout"
heldout_paths = ["heldout", "bench-data/heldout"]
```

```rust
// src/bench.rs
#[cfg(djinn_heldout)]                 // only compiled by `bench --heldout`
#[path = "../heldout/workload.rs"]
mod heldout;
#[cfg(djinn_heldout)]
pub use heldout::workload_heldout;
```

## Release settings

The benchmark is built with your crate's `[profile.release]`, so set it up the
way you'll actually ship:

```toml
[profile.release]
opt-level = 3
lto = "thin"
codegen-units = 1
panic = "abort"    # verified code never panics, so this costs you nothing
```

## Extras for later

- **Output hashes.** Define `pub fn output_hash(id: usize) -> u64` next to a
  workload with points, and djinn reports a hash of each point's output. That
  makes it easy to spot a benchmark whose output changes from run to run.
- **Quality.** For lossy formats (images, audio), define
  `pub fn quality(id: usize) -> f64` (higher is better), and djinn reports it
  next to each measurement, so you can keep an eye on it.
- **Weights.** If some points matter more than others, a `bench-weights.tsv`
  file in your crate groups and weights them. The weighted statistics decide
  under `optimize --judge weighted`.

The details of all three are in the [optimize
reference](https://github.com/shenniger/rust-djinn/blob/master/docs/implementation-notes/OPTIMIZE.md).
