# Installing Djinn

Apart from Rust, you need the following four parts:
- the Djinn tools themselves
- the verification toolchain they call: Charon, Aeneas and Lean for the
  default backend, Verus for `--backend verus` (part 2b), or Charon, Aeneas
  and Rocq for `--backend rocq` (part 2c); you need only the one you use
- a coding agent
- the editor plugins

## 1. Compiling Djinn

Clone this repository and build:

```sh
git clone https://github.com/shenniger/rust-djinn
cd rust-djinn/rust-djinn
cargo build --workspace
```

Below, *the checkout* is the directory `git clone` created: the one holding
`docs/`, `example/`, `editors/` and the tool sources in `rust-djinn/`.

The build produces three things under `rust-djinn/target/debug/` in the checkout:

| Binary | Role |
|---|---|
| `cargo-djinn` | the driver: `cargo djinn translate / verify / implement / status / smoke-test / bench / optimize / clean / guide` |
| `rust-djinn-lsp` | the language server for the editor plugins |
| the `djinn` library and its `djinn!` macro | what your crates depend on; built on demand by `cargo` |

Put the two binaries on `PATH`. Symlinks into `~/.cargo/bin` track later
rebuilds, so you only do this once:

```sh
ln -sf "$PWD/target/debug/cargo-djinn" ~/.cargo/bin/cargo-djinn
ln -sf "$PWD/target/debug/rust-djinn-lsp" ~/.cargo/bin/rust-djinn-lsp
cargo djinn --help
```

`cargo install --path cargo-djinn --force` works too, but you would have to repeat it
after every change to the tools.

A crate uses Djinn by loading the library and giving its Lean namespace:

```toml
[dependencies]
djinn = { path = "/path/to/rust-djinn/rust-djinn" }   # the library crate, in the workspace

[package.metadata.charon]
preset = "aeneas"

[package.metadata.djinn]
namespace = "MyCrate"                          # the Lean namespace
```

The specification is every `djinn! { … }` block in the crate's `src/` (the
binaries in `src/bin/` aside), in as many files as you like. To name the
files yourself instead, say `spec = "src/spec.rs"` or
`spec = ["src/spec.rs", "src/lz77.rs"]`.

The examples under `example/` are set up this way and are the quickest check
that part 1 worked: `cd example/clamp && cargo build` compiles, because the
example ships verified and its verification report is in place.

## 2. Aeneas and the other dependencies

### Which backend?

Currently, Aeneas/Lean is the default (and more mature) backend. It uses Aeneas
to translate Rust code to a model and Lean to prove that the code satisfies your
specification. Support for Verus (`--backend verus`, part 2b) is experimental.
It verifies Rust directly with an SMT solver. Support for Rocq (`--backend
rocq`, part 2c) is experimental too: it uses Aeneas like the Lean backend;
`cargo djinn implement` works with it, `optimize` and the smoke-test do not. If you're not sure which one
to use, stick to Lean/Aeneas.

Djinn needs tools to prove things about Rust code: Charon turns the crates
into an intermediate form, Aeneas turns that into Lean, and Lean checks the
proofs against the Mathlib-based Aeneas library. The tools expect all three
under `tools/aeneas`, but any location works if you say where (see the end
of this section).

### Rust nightly

Charon is a rustc plugin and pins its own nightly. Installing rustup is all
you need: Charon's `rust-toolchain` file makes rustup fetch
`nightly-2026-09-17` with the `rustc-dev`, `llvm-tools`, `rust-src` and
`miri` components the first time it builds. Your own crates keep using
whatever toolchain they like; Charon runs them through its pinned one only
during translation.

### OCaml and opam

Aeneas and the Charon library are OCaml. Install
[opam](https://opam.ocaml.org/doc/Install.html), create an OCaml 5 switch,
and install the packages both projects need:

```sh
opam switch create 5.4.0
eval $(opam env)
opam install dune calendar core_unix domainslib easy_logging logs menhir \
  ocamlformat ocamlgraph odoc ppx_deriving ppx_deriving_yojson progress \
  unionFind visitors yojson zarith
```

### Aeneas and Charon
Due to a bug in Aeneas, it is currently recommended to use a fork:

```sh
# in the checkout:
mkdir -p tools && cd tools
git clone https://github.com/shenniger/aeneas/
cd aeneas && git checkout 16f463e6
make setup-charon        # clones Charon at the commit in ./charon-pin and builds it (Rust + OCaml)
make                     # builds ./bin/aeneas
```

`make setup-charon` takes a while: it builds Charon's rustc driver with
the nightly above and runs its tests. When it finishes you have
`tools/aeneas/charon/bin/charon` and `tools/aeneas/bin/aeneas`, which is
where the example crates look.

### Lean and the Aeneas library

Install [elan](https://github.com/leanprover/elan); it picks the Lean version
from each project's `lean-toolchain` file (Aeneas pins `v4.35.0`; the audit
`cargo djinn verify` runs needs 4.35 or later). Then
build the Aeneas Lean backend once. Mathlib comes from its cache; the Aeneas
library itself compiles from source and takes a quarter of an hour on a
laptop.

```sh
# in the checkout:
cd tools/aeneas/backends/lean
lake exe cache get
lake build
```

Every Djinn crate gets its own small Lean project under `djinn/proofs/`,
requiring Aeneas by path. To keep them from each downloading Mathlib again,
`cargo djinn` links each project's package directory to a shared cache if
one exists. Create it from the backend you just built:

```sh
mkdir -p ~/.cache/djinn
cp -R tools/aeneas/backends/lean/.lake/packages ~/.cache/djinn/lake-packages
```

A different location can be given as `lake_packages` in the crate metadata
or as `DJINN_LAKE_PACKAGES`.

`verify` builds the proofs in a sandbox: elaborating Lean runs code (the
proofs' tactics), so `lake` may read only the system's directories, the Lean
toolchain, git's configuration, the proof project, its package cache and the
Aeneas backend; may write only the project's `.lake/build` and `.lake/config`
(the audit only `.lake/config`) and a private temporary directory; may open
no socket but a Unix-domain one (no TCP, UDP or DNS, ICMP, raw or netlink
socket); and leaves no process behind. On Linux this is Landlock and a seccomp
filter (kernel 5.13 or later, with `landlock` in the kernel's `lsm=` list, as
on current Ubuntu, Debian and Fedora kernels; TCP is refused from Landlock ABI
4, kernel 6.7, and by the filter on any kernel; no privileges needed, and it
works inside a container or bubblewrap); without Landlock `verify` fails.
Elsewhere (macOS) the proofs build unconfined, with a warning. The package
cache is only read during `verify`, so it must be complete beforehand (the
`cp` above, or a `lake exe cache get` in the backend).

### Z3

`cargo djinn smoke-test` and the editor's as-you-type lint run bounded checks
of a specification with Z3 before any agent time is spent. They need the
`z3` binary on `PATH`:

```sh
brew install z3            # macOS
sudo apt install z3        # Debian and Ubuntu
```

### djinn-expand (only for specifications that macros produce)

`rust-djinn/expand` is a small rustc driver that reads the specification
from the crate's macro expansion. It is built on Charon's nightly, outside
the stable workspace:

```sh
# in the checkout:
cd rust-djinn/expand && cargo build --release
```

and named with `DJINN_EXPAND=<checkout>/rust-djinn/expand/target/release/djinn-expand`,
`expand = "…"` in `[package.metadata.djinn]`, or put on `PATH` (a symlink
into `~/.cargo/bin` like the ones above works: the toolchain file beside the
binary is found through it). Without it, everything works as before except
specifications that macros produce; see [MACROS.md](MACROS.md).

### Telling the tools where things are

Each crate names its tool paths in `Cargo.toml`, relative to the crate
directory, except for the Lean backend, which is relative to the crate's
Lean project in `djinn/proofs/` because it ends up in that project's
lakefile:

```toml
[package.metadata.djinn]
namespace = "MyCrate"
charon = "../../tools/aeneas/charon/bin/charon"
aeneas = "../../tools/aeneas/bin/aeneas"
aeneas_lean = "../../../../tools/aeneas/backends/lean"
```

Absolute paths are fine, and so are environment variables, which win over
nothing but lose to the metadata: `DJINN_CHARON`, `DJINN_AENEAS`,
`DJINN_AENEAS_LEAN`, `DJINN_LAKE_PACKAGES`. Setting the three tool variables
in your shell profile lets a new crate's metadata hold only `namespace`.

Charon and Aeneas run in a scope capped at `DJINN_TOOL_MEM_GB` gigabytes of real
memory (default 40; `0` turns the cap off) that ends with the `verify` that started
them, so a run that blows up fails on its own. The cap needs a user session bus
(`systemd-run --user`); without one, as inside an agent's sandbox, the tools still
die with their parent but are not capped. Both need Linux: on macOS the tools run
plainly, with no cap and no scope, and `DJINN_TOOL_MEM_GB` is ignored with a warning.

On a big crate, `DJINN_AUDIT_KERNEL=1` shortens every Lean verify: `Obligations.lean`
is no longer built, and the axiom audit checks each proof against the statement
`Statements.lean` elaborates, in the kernel. `DJINN_WF_LINEAR=1` (only together with
it) writes a guard that several well-formedness items share once instead of once per
item. Both are opt-in; [KERNEL_AUDIT.md](KERNEL_AUDIT.md) says what they change and
why a `PASS` means what it meant before.

Lake has no job flag: it runs its jobs on the Lean runtime's task pool, sized by
`LEAN_NUM_THREADS` (default: the core count), which every `lean` it starts inherits.
`DJINN_LAKE_JOBS=N` sets `LEAN_NUM_THREADS=N` for `lake build` (at most N Lean
processes at once), `DJINN_LEAN_THREADS=N` for `lake env lean` (the audit, `status`)
and, when `DJINN_LAKE_JOBS` is unset, for `lake build` too. Both reach the agent's own
`lake` calls and the jail's `./verify` and MCP server. Unset, nothing is set.

`DJINN_REPLAY_SHARDS=N` (N >= 2) runs the axiom audit's kernel replay on N threads of its
one process instead of one: each thread walks every constant the replay walks, in the same
order, and has the kernel check its share (and every inductive type), adding the rest
unchecked, so together they check exactly what the one-thread replay checks
([KERNEL_AUDIT.md](KERNEL_AUDIT.md) §4 says why). Memory grows little (the imports
are shared). Unset or 1: the replay as always.

### Checking the installation

```sh
# in the checkout:
cd example/sort
cargo djinn verify
```

The run prints its stages, `== cargo build`, `== charon`, `== aeneas`,
`== lake build`, `== axiom audit (statements)`, `== axiom audit (replay)`,
and ends with `PASS`. The first verify of any crate compiles the Lean project
and takes a minute or two; later runs take about twenty seconds. The audit
runs as two Lean processes, each importing the Mathlib-based library once
(about 4.5 GB of resident memory at the peak, most of it the mapped `.olean`
files); on a host that caps a user's memory at 8 GB this fits, a single
process importing twice would not. If `charon` or `aeneas` is reported missing, the
paths in the previous step are wrong; if `lake` complains about Mathlib,
the shared cache was not created or `lake exe cache get` did not run.

## 2b. Verus (for `--backend verus`)

The Verus backend needs no Charon, Aeneas or Lean: Verus verifies the Rust
itself ([VERUS.md](VERUS.md) says how). Install a Verus release and tell the
tools where it is.

### The Verus release

Download the `x86-linux` (or `arm64-macos`, …) zip of a release from
<https://github.com/verus-lang/verus/releases>, unpack it, and put the
directory holding the `verus` binary (with `rust_verify`, `z3`,
`libvstd.rlib`, `vstd.vir` beside it) under `tools/verus/` in the checkout:
`tools/verus/verus` is what the examples point at. The release pins a Rust
toolchain (`version.json` names it, e.g. `1.99.1-x86_64-unknown-linux-gnu`);
`verus` installs it through `rustup` on first use, so `rustup` (and so
`~/.cargo/bin`) must be on `PATH`. Leave that toolchain installed afterwards:
`rustup` does not show it as in use, and without it every Verus verify fails.
Check:

```sh
tools/verus/verus --version
```

The binaries of the 2026 releases need glibc 2.34 or newer (`z3` 2.38). On
an older system (RHEL/Rocky 8, say) they do not start; the fix we use is a
private copy of a newer glibc and `libstdc++` under `tools/verus/sysroot/`
and `patchelf --set-interpreter … --set-rpath '$ORIGIN/sysroot/lib'` on
`verus`, `rust_verify`, `cargo-verus`, `verusdoc` and `z3` (plus
`--add-needed libpthread.so.0 --add-needed libdl.so.2 --add-needed librt.so.1`
for `rust_verify` and `verusdoc`). `tools/verus/sysroot/lib/README.txt` in a
patched installation documents the exact steps.

### The crate

A Verus-backend crate depends on `vstd`, Verus's standard library, which
also provides the `verus! { … }` macro the solution is written in (built by
plain `cargo`, the macro erases the ghost code). Pin the `vstd` version
published for the installed release: the crates.io versions are dated
(`vstd = "=0.0.0-2026-10-25-0158"` matches release `0.2026.10.26.d17fbd0`;
`tools/verus/verus --version` prints the release, and the `vstd` directory
beside the binary is the same code). A mismatched `vstd` fails the Verus run
with a library-version error, not a wrong verdict:

```toml
[dependencies]
djinn = { path = "/path/to/rust-djinn/rust-djinn" }
vstd = "=0.0.0-2026-10-25-0158"

[package.metadata.djinn]
namespace = "MyCrate"
backend = "verus"                      # or `--backend verus` / DJINN_BACKEND on every command
verus = "../../tools/verus/verus"      # or DJINN_VERUS, or `verus` on PATH
```

The first `cargo build` compiles `vstd` from crates.io (about half a minute).
Optional `[package.metadata.djinn]` keys: `verus_dir` (where the verification
crate is generated; default `djinn/verus`). The crate's `package.edition` is
passed to Verus as `--edition`.

### Checking the installation

```sh
# in the checkout:
cd example/clamp-verus
cargo djinn verify
```

prints `== cargo build`, `== verus (djinn/verus src/lib.rs)`, `verus: 18
verified, 0 errors`, `PASS`.

## 2c. Rocq (for `--backend rocq`)

The Rocq backend needs Charon and Aeneas, built as in part 2 (Lean and the
Aeneas Lean library are not needed), and Rocq 9. [ROCQ.md](ROCQ.md) explains
how the backend works.

### Charon and Aeneas

Follow "OCaml and opam" and "Aeneas and Charon" above. The backend was
developed and tested against upstream Aeneas `7d2dc399` (December 2026) and
the Charon commit in its `charon-pin`. It has not been tested with the fork's
`16f463e6` that part 2 pins, which is 68 upstream commits older and pins a
different Charon. The fork's fix (escaping string literals in Lean) does not
matter here, because the Rocq backend refuses string literals. To get the
tested commit:

```sh
# in tools/aeneas:
git fetch https://github.com/AeneasVerif/aeneas
git checkout 7d2dc399
make setup-charon && make
```

This Aeneas also needs these opam packages, on top of the list above:

```sh
opam install ppx_deriving_hash re menhirLib
```

djinn ships its own copy of Aeneas's Rocq library (`Primitives.v`), so
nothing from `aeneas/backends/coq` needs to be installed.

### Rocq

Install Rocq 9 (developed with 9.2), with its standard library, in an opam
switch. You can use a separate switch from Aeneas's:

```sh
opam switch create rocq 5.4.0
eval $(opam env --switch=rocq)
opam install rocq-prover        # rocq, rocqchk and the Stdlib
```

Tell djinn where `rocq` is, unless it is on `PATH`: set `rocq =
"/path/to/bin/rocq"` in `[package.metadata.djinn]`, or `DJINN_ROCQ` in the
environment. `rocqchk` is looked up beside `rocq`. Check:

```sh
rocq --version
rocqchk --version
```

### Checking the installation

```sh
# in the checkout:
cd example/clamp-rocq
DJINN_ROCQ=/path/to/bin/rocq cargo djinn verify
```

prints `== cargo build`, `== charon`, `== aeneas`, the Rocq compile steps,
`== axiom audit`, `== rocqchk`, `audit: 12 obligation(s), every one proved` and
`PASS` in under a minute.

## 3. An agent

`cargo djinn implement` and `cargo djinn optimize` hand the specification
to a coding agent, running in a jail with the verifier as its tool. Nothing
else in Djinn needs one: `translate`, `verify`, `status`, `smoke-test` and
`bench` are deterministic and free. Install either or both of:

| Agent | Models | Install |
|---|---|---|
| [Claude Code](https://docs.anthropic.com/en/docs/claude-code) 2.1.259 or later | Claude | `npm install -g @anthropic-ai/claude-code`, or `brew install --cask claude-code` |
| [Codex CLI](https://github.com/openai/codex) | GPT | `npm install -g @openai/codex`, or `brew install codex` |
| [Antigravity CLI](https://antigravity.google/docs/cli/reference) (`agy`) | Gemini, Claude (through a Google plan) | the installer on [antigravity.google/docs/install](https://antigravity.google/docs/install), then `agy login` |

An older Claude Code still works, with a warning: it lacks `--permission-prompts
none`, so a tool call the jail denies may be retried, and a permission host
passed through `--args` would be waited on.

Coding agents are expensive. You have two options:

- **A subscription.** Run `claude` or `codex` once in a terminal and choose
  to log in; the browser flow links the CLI to your Claude or ChatGPT
  account, and usage counts against that plan.
- **An API key.** Set `ANTHROPIC_API_KEY` for Claude Code or `OPENAI_API_KEY`
  for Codex in the environment `cargo djinn` runs in, and usage is billed
  per token to that key.

Djinn can get expensive! If you don't have the more expensive subscriptions,
it will noticably drain your usage. The `--limit` option of `implement` and `optimize`
stops a run at a dollar amount; with a subscription the figure is an
estimate from token counts, with a key it is what you pay.

Check that the agent answers before handing it a crate:

```sh
claude -p 'say ok'
codex exec 'say ok'
agy -p 'say ok'
```

Codex is the default; pick per run with `--agent codex` or `--agent claude`.
`DJINN_NO_LOCAL_RUNS=1` restricts a Claude Code agent to editing, compiling
(`cargo build`, `cargo check`) and verifying: it may not run the crate's code,
its tests or benchmarks, or programs of its own on this machine (for setups that
measure elsewhere; it also overrides `--yolo`). The jail's `CLAUDE.md` says so.
Codex runs are not restricted by it. `--agent agy` gets the same permission
list as Claude Code, the ban included, as Antigravity's own `permissions`
rules (written to the jail's `.agents/djinn-settings.json`).
The editor plugins use the `djinn.agent` setting or the `AGENT` variable at the
top of the Neovim config, both `codex` by default.

> **Note:** Codex is a bit faster than Claude. In our runs its `implement` and
> `optimize` rounds took minutes where Claude's often took the better part of
> an hour, and cost far less; Claude's long rounds sometimes found larger wins.
> Choose Claude explicitly when you want that trade.

## 4. The editor plugins (not required, but highly recommended!)

To comfortably use rust-djinn, set up your code editor for it!

You will see the proof status of every function, the smoke-test as a linter while you type,
the implement / verify / smoke-test commands with their progress, and you can easily jump
to the implementation and proofs.

### VS Code

The extension is in `editors/vscode`. Run it from the checkout:

```sh
cd editors/vscode
npm install
code --extensionDevelopmentPath=$PWD ../../example/clamp
```

Or package it once and install the result like any extension:

```sh
npx @vscode/vsce package --allow-missing-repository     # answers yes to the licence warning if asked
code --install-extension rust-djinn-0.2.0.vsix
```

The server is looked up on `PATH`, then in `~/.cargo/bin`, then as the debug
build inside the checkout, so after part 1 nothing needs configuring.
Settings, all under `djinn.`:

| Setting | Default | Meaning |
|---|---|---|
| `serverPath` | `rust-djinn-lsp` | the server binary, if not found by the lookup |
| `driverPath` | empty | `cargo-djinn`, if not next to the server |
| `agent` | `codex` | the agent for *Djinn: Implement* |
| `status` | `line` | how the status is drawn: `line` after each function, `inlayHint`, or `off` |

The extension also sets `rust-analyzer.cargo.extraEnv` to `DJINN_GATE=off`
by default. The compile-time gate (a `fn` without a current verification is a
compile error) would otherwise make rust-analyzer flag every function you
are still working on; with the gate off for analysis, the Djinn status shows
the verification state instead, and `cargo build` still enforces it.

### Neovim

`editors/nvim/djinn.lua` is a complete, plugin-free configuration for
Neovim 0.10 or later. Try it without touching your own config:

```sh
# in the checkout:
nvim -u editors/nvim/djinn.lua example/clamp/src/spec.rs
```

To add Djinn to an existing configuration, the essential part is one
`vim.lsp.start` beside your rust-analyzer setup:

```lua
vim.api.nvim_create_autocmd("FileType", {
  pattern = "rust",
  callback = function(ev)
    vim.lsp.start({
      name = "rust-djinn-lsp",
      cmd = { "rust-djinn-lsp" },
      root_dir = vim.fs.root(ev.buf, { "Cargo.toml" }),
    })
  end,
})
```

and, for rust-analyzer, `settings = { ["rust-analyzer"] = { cargo = {
extraEnv = { DJINN_GATE = "off" } } } }` for the same reason as in VS Code.
The full file adds the status drawn as a dimmed line below each function,
key maps under `<leader>d`, and progress in the status line; copy what you
want from it.

### Without an editor

Use `cargo djinn` directly, e.g. `cargo djinn implement` to run the agent and
`cargo djinn verify` to verify.

`editors/lsp-check.py` is a scripted client that starts the server on a
file, prints the lenses, hints and diagnostics it sends, and can run
commands. It is the fastest way to tell whether a problem is in the server
or in the editor setup:

```sh
# in the checkout:
python3 editors/lsp-check.py rust-djinn-lsp example/clamp/src/spec.rs
```

# Next steps
Once you're set up, follow [FIRST_STEPS.md](FIRST_STEPS.md).
