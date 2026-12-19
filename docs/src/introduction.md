<div class="djinn-hero">
  <img src="images/lamp.svg" alt="">
  <p class="tagline">Shorter, faster, safer? Pick three.</p>
</div>

# Introduction

**djinn!** lets you write Rust functions by saying *what* they compute
instead of *how*. You describe the answer; an LLM writes the code that finds
it, and has to hand over a machine-checked proof that the code is right.

Here is a complete djinn function:

```rust
use djinn::djinn;

djinn! {
    pub fn sort(v: &[i32]) -> r: Vec<i32> {
        // the same length...
        r.len() == v.len();
        // ...the same elements, each as often as in v...
        for x in v {
            r.iter().filter(|y| y == x).count() == v.iter().filter(|y| y == x).count();
        }
        // ...and in ascending order
        for i in 1..r.len() { r[i - 1] <= r[i]; }
    }
}
```

There is no sorting algorithm in it, just a description of what a sorted
list looks like. Together, the three facts pin the result `r` down exactly.
The rest of your crate calls `sort(&numbers)` like any other Rust function.

## How it feels to use

1. You write a specification inside a `djinn! { … }` block, in a normal Rust
   crate.
2. Your editor checks it as you type. Forgot a case? You get a
   counterexample right away.
3. You run `cargo djinn implement`. A coding agent (Claude Code or Codex)
   writes plain Rust and proves it correct.
4. `cargo build` works as usual. You never need to read the generated code or
   the proofs: a proof checker has already done that for you.
5. If you want it faster, `cargo djinn optimize` asks the agent for faster
   versions and keeps only the ones that are both proven correct and actually
   faster.

You can mix djinn functions and ordinary Rust freely. Use djinn where it
helps, and write the rest as you always have.

## Quick start

On macOS (Apple silicon) or Linux (x86-64), with
[rustup](https://rustup.rs) and a coding agent installed:

```sh
git clone https://github.com/shenniger/rust-djinn && cd rust-djinn
cargo install --path rust-djinn/cargo-djinn
scripts/install-prebuilt-aeneas.sh
```

This downloads a prebuilt tarball of the proof tools.
If you want to build them yourself, read the detailed
[install guide](install/index.md). There, you'll also
find detailed information on setting up coding agents
and IDE plugins.

Once you're done installing, do `cd example/sort` and run
`cargo djinn verify`: it should end with `PASS`.

If you use Claude Code, [install the djinn skill](install/step3-agent.md#optional-help-with-writing-specifications) to get help writing specifications.

## Unambiguity

Every djinn function has to be **unambiguous**: for each input, your
specification must allow exactly one answer. If it allows two, that's an
error, and djinn shows you the input where it happens.

This rule is what makes djinn a programming language rather than a wish list.
Since you decided what every output is, the LLM has no say in what your
program *means*. It only decides *how* to compute it. So its code can be
thrown away and regenerated at any time, like the output of any other
compiler.

It is also a surprisingly good bug-catcher. Forget what goes in the first
cell of an array, and there are two possible outputs, so you hear about it.
Contradict yourself, and no output exists at all, so you hear about that too.

## Why?

- **Shorter code that says what you mean.** No index bookkeeping, no early
  returns, no helper that exists only because the loop needed one.
- **Fewer bugs.** Many mistakes show up as contradictions or ambiguities
  before any code exists.
- **Optimization without regrets.** Every faster version is proven to mean
  the same thing, so you can let an LLM go wild on performance. A djinn
  gzip decompressor, optimized this way, beats libdeflate and zlib-ng.

## Where to go next

- **[Install djinn](install/index.md).** Or use the quickstart instructions above.
- **[First steps](first-steps.md).** Write and verify your first function.
- **[Djinn by Example](by-example.md).** Tricks for writing good
  specifications.
- **[Language reference](reference.md).** Everything you can write, in one
  table.

If you'd like the longer story, read the
[blog post](https://henniger.dev/post/djinn) or the paper:

> Simon Henniger, Stephen Chong, Nada Amin. *Djinnlang: Higher-Level
> Programming by Unambiguous Specification with an LLM in the Compiler.*
> 2026. [arXiv:2609.23954](https://arxiv.org/abs/2609.23954)

> [!WARNING]
> djinn is research code. It is not production-ready until it has been professionally
> audited. Use it at your own risk.
