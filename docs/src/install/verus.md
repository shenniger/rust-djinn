# Step 2b: Verus

> [!NOTE]
> The Verus backend is experimental. If you're not sure which backend to
> use, [Aeneas and Lean](lean.md) is the safer choice.

[Verus](https://github.com/verus-lang/verus) proves things about Rust code
directly, with the help of an SMT solver. There's no translation step, so
there's no Charon, Aeneas, or Lean to install. Here the LLM writes its code
inside `verus! { … }` blocks, with the proofs right next to it. The `verus!`
macro removes the proofs when you compile, so you get ordinary Rust.

## Install Verus

Download a release zip for your platform (`x86-linux`, `arm64-macos`, …) from
<https://github.com/verus-lang/verus/releases> and unpack it into
`tools/verus/` in the checkout, so that the `verus` binary ends up at
`tools/verus/verus`:

```sh
# in the checkout:
tools/verus/verus --version
```

The first time it runs, Verus installs the Rust toolchain it needs through
rustup. **Leave that toolchain installed**, even though rustup doesn't show
it as in use: Verus stops working without it.

> [!TIP]
> On older Linux systems (RHEL 8 and similar), the Verus binaries may refuse
> to start because the system's glibc is too old. The [Verus implementation
> notes](https://github.com/shenniger/rust-djinn/blob/master/docs/implementation-notes/VERUS.md)
> describe a workaround.

You'll also want **Z3** for djinn's smoke-test (the quick check that runs
while you type):

```sh
brew install z3            # macOS
sudo apt install z3        # Debian and Ubuntu
```

## What a Verus crate needs

A crate that uses the Verus backend depends on `vstd`, Verus's standard
library. The `vstd` version has to match your Verus release exactly. Verus
releases and `vstd` versions are both named by date; for example, release
`0.2026.10.26.d17fbd0` goes with `vstd = "=0.0.0-2026-10-25-0158"`.

```toml
[dependencies]
djinn = { path = "/path/to/rust-djinn/rust-djinn" }
vstd = "=0.0.0-2026-10-25-0158"   # matches your Verus release

[package.metadata.djinn]
namespace = "MyCrate"
backend = "verus"
verus = "/path/to/rust-djinn/tools/verus/verus"   # or set DJINN_VERUS, or put verus on PATH
```

If the versions don't match, Verus fails with a clear library-version error.
It never gives you a wrong verdict.

## Check that it works

```sh
# in the checkout:
cd example/clamp-verus
cargo djinn verify
```

The output ends with `verus: 18 verified, 0 errors` and `PASS`.

You can also try the Verus backend on any crate that has the `vstd`
dependency above, by adding `--backend verus` to a command, for example `cargo djinn verify --backend
verus`.

## What's different from Lean

Day to day, not much: you write the same specifications and run the same
commands. A few things aren't supported yet:

- `HashMap`s whose keys aren't integers or `bool`.
- Ordinary Rust helper functions called from a specification must be simple:
  no loops, no recursion, and nothing that can panic.

Everything else you need to know is in the [Verus implementation
notes](https://github.com/shenniger/rust-djinn/blob/master/docs/implementation-notes/VERUS.md),
but you can safely skip them for now.

Everything working? Go back to [step 3 of the install
guide](step3-agent.md).
