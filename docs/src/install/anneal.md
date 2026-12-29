# Step 2d: Anneal

> [!NOTE]
> The Anneal backend is experimental, and Anneal itself is alpha-quality. If
> you're not sure which backend to use, [Aeneas and Lean](lean.md) is the safer
> choice.

This backend works like the Lean one, but the proofs are about the code the
Rust compiler actually works with (its *MIR*), using the semantics from
[Anneal](https://github.com/google/anneal). A `PASS` then
also says that your function has no undefined behavior and doesn't write to
memory it wasn't given. The price is harder proofs and a smaller language.

## Install the Lean backend first

You need everything from [the Aeneas and Lean page](lean.md). Anneal has to use
the same Lean version as your Aeneas; djinn tells you if they differ.

## Anneal and its compiler

Put an Anneal checkout at `tools/anneal`, then build its capture tool. It
needs one particular Rust nightly:

```sh
rustup toolchain install nightly-2026-05-31 --component rustc-dev llvm-tools rust-src

# in the checkout:
cd tools/anneal
cargo +nightly-2026-05-31 build --locked -p anneal-rustc-capture
```

Put `target/debug/anneal-rustc-capture` on your `PATH`, or tell djinn where it is
with `DJINN_ANNEAL_CAPTURE`.

## Check that it works

```sh
# in the checkout:
cd example/clamp
cargo djinn verify --backend anneal
```

The first run also builds the part of Anneal's Lean library that djinn uses, which
takes a few minutes. The output ends with `PASS`.

To use it in your own crate, add this next to the Lean backend's settings:

```toml
[package.metadata.djinn]
backend = "anneal"                              # or pass --backend anneal
anneal = "/path/to/rust-djinn/tools/anneal"     # or set DJINN_ANNEAL
```

## What's different from Lean

- **A smaller language**: no strings, no `HashMap`, no I/O of any
  kind, and no code that depends on `cfg` or `debug_assert!`.
- **Harder proofs**: there is less automation, so expect the LLM to need longer.

The details, including what a `PASS` rests on, are in the [Anneal implementation
notes](https://github.com/shenniger/rust-djinn/blob/master/docs/implementation-notes/ANNEAL.md).

Everything working? Go back to [step 3 of the install
guide](step3-agent.md).
