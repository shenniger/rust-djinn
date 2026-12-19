# Step 1: Build djinn

Clone the repository and build it:

```sh
git clone https://github.com/shenniger/rust-djinn
cd rust-djinn/rust-djinn
cargo build --workspace
```

From now on, **the checkout** means the outer `rust-djinn` directory that
`git clone` created. It holds `docs/`, `example/`, `editors/`, and the tool
sources in `rust-djinn/`.

The build produces two programs. Put them on your `PATH` with symlinks, so
that later rebuilds are picked up automatically:

```sh
# still in rust-djinn/rust-djinn:
ln -sf "$PWD/target/debug/cargo-djinn" ~/.cargo/bin/cargo-djinn
ln -sf "$PWD/target/debug/rust-djinn-lsp" ~/.cargo/bin/rust-djinn-lsp
cargo djinn --help
```

If `cargo djinn --help` prints a list of commands, step 1 is done. On to
[step 2](step2-backend.md).

(Planning to use macros in your specifications? They need one more small
tool; the [Macros](../intermediate/macros.md#setting-up) page says how to build it. You
can do that later.)

