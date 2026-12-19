# Step 2a: Aeneas and Lean

This is the default backend. Here is how it works, roughly:

- **Charon** reads your Rust crate and turns it into a simpler form.
- **Aeneas** turns that into a model of your code in **Lean**, a proof
  assistant.
- **Lean** checks that the LLM's proofs about that model are correct.

You'll install all three, plus **Z3**, which runs the quick smoke-test.

There are two ways to get these tools:

1. **[A prebuilt bundle](#option-1-a-prebuilt-bundle)** (recommended):
   installs the tools in a couple of minutes. Available for macOS on Apple
   silicon and Linux on x86-64.
2. **[Building from source](#option-2-build-from-source)**: works
   everywhere, but takes an afternoon.

## Option 1: A prebuilt bundle

A bundle contains Charon, Aeneas and the compiled Aeneas Lean library, ready
to run. Installing one takes a couple of minutes, most of it downloading
Mathlib.

There are bundles for:

- **macOS** on Apple silicon (`macos-arm64`), macOS 15 or newer;
- **Linux** on x86-64 (`linux-x86_64`), with glibc 2.35 or newer: Ubuntu
  22.04, Debian 12, Fedora 36 and anything more recent.

You need [rustup](https://rustup.rs) and a checkout of rust-djinn (see
[step 1](step1-build.md)). Then run the installer from the checkout:

```sh
# in the checkout:
scripts/install-prebuilt-aeneas.sh
```

It downloads the bundle for your platform from the [releases
page](https://github.com/shenniger/rust-djinn/releases). (If you've
downloaded a bundle yourself, pass its path as an argument instead.)

The script:

1. downloads the bundle and checks it,
2. unpacks Charon, Aeneas and the compiled Aeneas Lean library into
   `tools/aeneas` (where the examples look for them),
3. installs the Rust nightly Charon needs, and elan if you don't have it yet,
4. downloads Mathlib from its cache and sets up djinn's shared Lean cache,
5. writes a small `env.sh` that tells djinn where everything is.

At the end, it asks you to add one line to your shell profile:

```sh
. /path/to/rust-djinn/tools/aeneas/env.sh
```

You still need Z3 for the smoke-test (`brew install z3` or
`sudo apt install z3`); it isn't part of the bundle. Then [check that it
works](#check-that-it-works).

## Option 2: Build from source

This builds Charon, Aeneas and the Aeneas Lean library yourself. All of this goes into a `tools/` directory inside the checkout. The examples
expect it there, so we recommend you use the same location.

### Rust nightly

Nothing to do here, as long as you have rustup. Charon pins its own nightly
compiler and rustup downloads it automatically the first time Charon builds.
Your own crates keep using whatever toolchain they like.

### OCaml

Aeneas and Charon are partly written in OCaml. Install
[opam](https://opam.ocaml.org/doc/Install.html), OCaml's package manager,
then create an OCaml 5 environment with the packages they need:

```sh
opam switch create 5.4.0
eval $(opam env)
opam install dune calendar core_unix domainslib easy_logging logs menhir \
  ocamlformat ocamlgraph odoc ppx_deriving ppx_deriving_yojson progress \
  unionFind visitors yojson zarith
```

### Charon and Aeneas

We currently use a small fork of Aeneas, which fixes a bug that matters for
djinn:

```sh
# in the checkout:
mkdir -p tools && cd tools
git clone https://github.com/shenniger/aeneas/
cd aeneas && git checkout 16f463e6
make setup-charon        # fetches and builds the matching Charon
make                     # builds Aeneas
```

> [!NOTE]
> On macOS, the `make` that comes with the system is too old for Aeneas.
> Install a newer one with `brew install make`, and type `gmake` instead of
> `make` in the commands above.

`make setup-charon` takes a while. When it's done, you have
`tools/aeneas/charon/bin/charon` and `tools/aeneas/bin/aeneas`.

### Lean

Install [elan](https://github.com/leanprover/elan), Lean's version manager.
It picks the right Lean version for each project by itself.

Then build Aeneas's Lean library once. This downloads Mathlib (Lean's big
math library) from a cache, then compiles the Aeneas library itself, which
takes about a quarter of an hour on a laptop:

```sh
# in the checkout:
cd tools/aeneas/backends/lean
lake exe cache get
lake build
```

Every djinn crate gets its own small Lean project. So that each one doesn't
download Mathlib again, create a shared cache that djinn will reuse:

```sh
# still in tools/aeneas/backends/lean:
mkdir -p ~/.cache/djinn
cp -R .lake/packages ~/.cache/djinn/lake-packages
```

### Z3

The smoke-test (the quick check that runs while you type) uses the Z3
solver:

```sh
brew install z3            # macOS
sudo apt install z3        # Debian and Ubuntu
```

### Telling djinn where the tools are

The examples in the checkout already point at `tools/aeneas`, so they work
as they are. For your own crates, the easiest way is to set three environment
variables in your shell profile (`~/.bashrc`, `~/.zshrc`, …), with absolute
paths:

```sh
export DJINN_CHARON=/path/to/rust-djinn/tools/aeneas/charon/bin/charon
export DJINN_AENEAS=/path/to/rust-djinn/tools/aeneas/bin/aeneas
export DJINN_AENEAS_LEAN=/path/to/rust-djinn/tools/aeneas/backends/lean
```

If you'd rather not, you can put the same paths into each crate's
`Cargo.toml` instead; [First steps](../first-steps.md#your-own-crate) shows
where.

## A note on Linux: Landlock

Checking a proof means running Lean, and Lean proofs can run code. So
`cargo djinn verify` runs Lean in a sandbox: it can read only what the build
needs, write only into the proof project, and can't use the network. On
Linux this uses Landlock, which current Ubuntu, Debian and Fedora kernels
have switched on (kernel 5.13 or later). It needs no special privileges and
works inside containers. **Without Landlock, `verify` refuses to run.**

On macOS there's no such sandbox; `verify` runs Lean without it and prints a
warning.

One consequence: Lean can't download anything during `verify`, so its packages have to be
complete beforehand. The bundle installer and the steps above both take care of
that.

## Check that it works

Verify one of the examples:

```sh
# in the checkout:
cd example/sort
cargo djinn verify
```

You'll see a list of stages (`== cargo build`, `== charon`, `== aeneas`,
`== lake build`, and two audit steps that make sure the proofs really cover
your specification), and at the end, `PASS`. The first
verify of a crate takes a minute or two; later runs are much faster.

If it fails:

| What you see | What to check |
|---|---|
| `charon` or `aeneas` missing | The tools aren't in `tools/aeneas`, or the build stopped early. |
| `lake` complains about Mathlib | `lake exe cache get` didn't run, or the shared cache in `~/.cache/djinn` is missing. |
| `verify` complains about Landlock | Your Linux kernel doesn't have Landlock switched on. See [above](#a-note-on-linux-landlock). |
| The machine runs out of memory | The final audit needs about 4.5 GB. Close some things and try again. |

Everything working? Go back to [step 3 of the install
guide](step3-agent.md).

<details>
<summary>Optional: knobs for big crates and small machines</summary>

You won't need these for a while. They're here so you know they exist.

- `DJINN_LAKE_JOBS=N` lets Lean build at most `N` files at once (default:
  one per core). Useful on machines with little memory.
- `DJINN_TOOL_MEM_GB=N` caps the memory Charon and Aeneas may use, on Linux
  (default 40; `0` turns the cap off).
- `DJINN_AUDIT_KERNEL=1` speeds up verifying big crates by skipping one
  build step. It is just as strict; the [implementation
  notes](https://github.com/shenniger/rust-djinn/blob/master/docs/implementation-notes/KERNEL_AUDIT.md)
  explain why.
- `DJINN_REPLAY_SHARDS=N` runs the last audit step on `N` threads. Just as
  strict, and faster on big crates.
- `cargo djinn verify --quick` is a faster, *non-authoritative* check: good
  while you're iterating, but only a full `verify` counts.
- `split_funs = true` in `[package.metadata.djinn]` (or `DJINN_SPLIT_FUNS=1`)
  splits the Aeneas model `Code/Funs.lean` into one Lean module per Rust
  module, under `Code/Funs/`. Proofs that import only the parts they reason
  about are then not rebuilt when other Rust modules change. The text is
  moved, never changed, and `Code/Funs.lean` still imports every part, so the
  obligations are the same. Then `cargo djinn verify --quick --only
  Proofs.X,Proofs.Y` builds only those modules and what they import (a
  *non-authoritative* check of one part of the proofs).

</details>
