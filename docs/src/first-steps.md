# First steps

In this chapter you'll look around a small djinn crate, add a function to it,
watch djinn catch a mistake, have an agent implement the fixed version, and
finally set up a crate of your own.

You'll need a working [installation](install/index.md). Ideally you've set up
the editor plugin too, but everything here also works from the command line.

## A tour of a djinn crate

The checkout comes with a small example crate. Open it:

```sh
# in the checkout:
cd example/clamp
code .                                              # VS Code, or:
nvim -u ../../editors/nvim/djinn.lua src/spec.rs   # Neovim
```

Here's what's inside:

| File | What it is |
|---|---|
| `src/spec.rs` | **Your specification.** The `djinn! { … }` block, plus some ordinary Rust. |
| `src/lib.rs`, `src/main.rs` | Ordinary Rust that wires things together. |
| `Cargo.toml` | Says this crate uses djinn. |
| `djinn/solution/` | The implementation. Written by the agent, never by you. |
| `djinn/proofs/` | The proofs. Also written by the agent. |
| `djinn/report.toml` | The result of the last verification. |
| `.djinnscratch/` | Scratch space: logs, backups, temporary files. Don't commit it. |

Open `src/spec.rs`. Near the top are four functions. Here are two of them:

```rust
djinn! {
    #[requires(lo <= hi)]
    pub fn clamp(x: i32, lo: i32, hi: i32) -> r: i32 {
        lo <= r <= hi;
        x < lo => r == lo;
        x > hi => r == hi;
        lo <= x <= hi => r == x;
    }

    pub fn min(a: i32, b: i32) -> r: i32 {
        r <= a;
        r <= b;
        r == a || r == b;
    }
}
```

Let's read `clamp`:

- `-> r: i32` gives the result a name, `r`, so we can talk about it.
- Each line in the body is a **fact** about `r`, and all of them must hold
  at once. None of them is an instruction. `r == lo` doesn't assign
  anything; it says "`r` equals `lo`".
- `a => b` means "if `a`, then `b`".
- `#[requires(lo <= hi)]` is a **precondition**. Whoever calls `clamp`
  promises that `lo <= hi`, and the implementation may rely on it.

So `clamp` says: the result is between `lo` and `hi`; if `x` is too small
it's `lo`; if `x` is too big it's `hi`; otherwise it's `x`. That's exactly one
answer for every input, which is what djinn insists on.

Every djinn function becomes a real Rust function. The `djinn!` macro turns
`clamp` into a plain `pub fn clamp(x: i32, lo: i32, hi: i32) -> i32`, whose
body is the code the agent writes. There's no wrapper and no runtime: once
it's compiled, it's just Rust, and you can call it, export it from your
crate, or use it from another crate like any other function.

Scroll down past the `djinn!` block and you'll find ordinary Rust doing
exactly that:

```rust
let clamped: Vec<i32> = values.iter().map(|&x| clamp(x, lo, hi)).collect();
```

This ordinary code is never verified. Its one job is to keep the promises:
before calling `clamp`, it checks that `lo <= hi`.

## The status line

After every function, your editor shows its status:

- <span style="color:#2F7D4E">**✓ ok**</span>: implemented, and every proof
  checks out.
- **unverified**: not implemented or not proven yet.
- **changed since verification**: you edited it, so the old proof may no
  longer apply.
- <span style="color:#B5482F">**red**</span>: the smoke-test found a
  problem.

Above the first function there's a row of buttons: `obligations`, `proofs`,
`▶ implement`, `verify`, `smoke-test`. Click `obligations` on `clamp` to see
what the agent had to prove, and `proofs` to see that it did. (You don't need
to understand either. It's just nice to know they're there.)

![clamp in VS Code: the buttons above the function, and the green "✓ ok" after it](images/clamp.png)

## Catching a mistake

Let's add a function. Type this into the `djinn!` block, below the last function, `max`:

```rust
    pub fn abs(x: i32) -> r: i64 {
        r == x || r == -x;
    }
```

(Why `i64`? Because `-i32::MIN` doesn't fit into an `i32`.)

A moment after you stop typing, the status turns red:

```
abs unambiguity: AMBIGUOUS
x = -1  admits both  r = -1   and also   r = 1
```

This is the **smoke-test**. It tries lots of small inputs and looks for
trouble. Here it found that for `x = -1`, both `-1` and `1` fit our
description. We forgot to say the result can't be negative!

![abs in VS Code: the name underlined, and a red status that says the specification is ambiguous](images/abs-amb.png)

Add the missing fact:

```rust
    pub fn abs(x: i32) -> r: i64 {
        r >= 0;
        r == x || r == -x;
    }
```

and the error goes away.

The smoke-test runs as you type and costs nothing, so it's worth listening
to. An agent would also have noticed the problem eventually, but only after
burning through a lot of tokens trying to prove something false.

You can also run it from the terminal: `cargo djinn smoke-test`.

> [!NOTE]
> The smoke-test only tries *small* inputs. When it says "ok", that's good
> news, but not a proof. The real proof comes next.

## Having it implemented

Click `▶ implement` (or run `cargo djinn implement` in the terminal). An agent
starts working in a sandbox. It writes Rust code for `abs`, writes proofs,
and runs the verifier over and over until everything checks out. You'll see
its progress in the editor's status bar:

```
abs: unambiguity proof now passing
verify #2: PASS
djinn implement (codex): PASS — every obligation verified
```

`implement` only works on what's missing, so the other four functions are
left alone. For a function like `abs`, it takes a few minutes and costs a
fraction of a dollar with Codex, or a dollar or two with Claude.

When the status after `abs` turns green, you're done. `cargo build` works,
and the ordinary Rust in your crate can call `abs` like any other function.

Curious what the agent wrote? It's in `djinn/solution/mod.rs`. You don't need
to read it, though: the proof checker has already checked it.

## What did the agent prove?

For every function, the agent has to prove a few things. These are called
**obligations**:

| Obligation | What it means |
|---|---|
| `unambiguous` | Your specification allows only one answer per input. |
| `impl_correct` | The code returns that answer, always finishes, and never panics. |
| `exists` | Every input that meets the precondition has an answer. |
| `wf` | Your specification never indexes out of bounds or divides by zero. (Only when needed.) |
| `ens_0`, `ens_1`, … | Each `#[ensures]` follows from the specification. (Only when you have some.) |

Notice what's *not* on the list: "the specification is what you meant". That
part is still your job. The good news is that a specification is usually much
shorter and easier to check than code.

## What this proves

Put together: **for every input that meets the preconditions, the code
finishes, doesn't panic, and returns exactly the answer your specification
describes.** On all inputs, not just the ones you tested.

That guarantee rests on your specification being what you meant, and on the
tools that check the proofs ([Charon](https://github.com/AeneasVerif/charon),
[Aeneas](https://github.com/AeneasVerif/aeneas), [Lean](https://lean-lang.org)
and djinn itself). It says nothing about speed or memory use.

## The build gate

If you edit a function and then run `cargo build`, you get an error:

```
error: djinn func `abs` is not verified; run `cargo djinn implement`
```

That's on purpose: djinn won't let you compile code whose proof doesn't match
the specification anymore. Run `cargo djinn implement` and you're back in
business.

The same goes for any other change to the crate: a file under `src/` (even
the ordinary Rust parts), `Cargo.toml`, `Cargo.lock` or `build.rs`. These
can change what the verified code means, so djinn wants to check again:

```
error: djinn func `clamp`: the verified files (solution, proofs, `src/`, `Cargo.toml`,
`Cargo.lock`, `build.rs`) changed since the last `cargo djinn verify` … changed: src/main.rs
```

If your functions didn't change, this doesn't need an agent: `cargo djinn
verify` checks the existing proofs again, for free. Stray files count too,
so don't leave editor backups lying around in `src/`.

The editor plugins switch this check off for rust-analyzer, so you can keep
editing in peace. `cargo build` always enforces it.

## Your own crate

Time to start from scratch. Create a library:

```sh
cargo new --lib hello
cd hello
```

Add djinn to `Cargo.toml`:

```toml
[dependencies]
djinn = { path = "/path/to/rust-djinn/rust-djinn" }

[package.metadata.charon]
preset = "aeneas"

[package.metadata.djinn]
namespace = "Hello"
```

`namespace` is a name for your crate's proofs. Any capitalized name works.
The `charon` section is needed by the Lean backend; copy it as it is.
(If you didn't set the environment variables from the [install
page](install/lean.md#telling-djinn-where-the-tools-are), also add
`charon = "…"`, `aeneas = "…"` and `aeneas_lean = "…"` here, with the same
paths.)

Replace `src/lib.rs` with:

```rust
pub mod spec;
djinn::solution!();
```

The second line pulls in the code the agent will write. (The example crates
spell this out by hand; `djinn::solution!()` does the same thing.) Now create
`src/spec.rs`:

```rust
use djinn::djinn;

djinn! {
    pub fn abs(x: i32) -> r: i64 {
        r >= 0;
        r == x || r == -x;
    }
}
```

Other Rust code reaches the function as `spec::abs` (or add `pub use spec::abs;` to
`lib.rs`). djinn picks up every `djinn!` block in `src/`, so you can spread your
specification over as many files as you like.

Then:

```sh
cargo djinn smoke-test      # check the specification (free, takes seconds)
cargo djinn implement       # have the agent implement and prove it
cargo build                 # and use it!
```

## The commands you'll use

| Command | What it does |
|---|---|
| `cargo djinn status` | Shows every function and how far along its proofs are. **The one to remember.** |
| `cargo djinn smoke-test` | Quick checks for ambiguities and contradictions. Free. |
| `cargo djinn implement` | Runs the agent until everything is proven. Add `--agent claude` or `--limit 5` (dollars) as you like. |
| `cargo djinn verify` | Checks the current code and proofs, without an agent. Free. |
| `cargo djinn bench` | Times your benchmark. See [Optimization](optimization/index.md). |
| `cargo djinn optimize` | Has the agent make your code faster. See [Optimization](optimization/index.md). |
| `cargo djinn clean` | Moves the implementation and proofs into a backup, so you can start over. `clean --restore` brings them back. |

Here's what `status` looks like right after you've edited `abs`:

```
  func clamp     unambiguous ✓   impl drafted   impl_correct ✓   [exists ✓]   → ok
  func abs       unambiguous ✓?  impl drafted   impl_correct ✓?  [exists ✓?]  → CHANGED since verification — re-run verify
  funcs implemented and fully verified: 4/5
```

## When something goes wrong

| Symptom | What to try |
|---|---|
| `no such command: djinn` | `cargo-djinn` isn't on your `PATH`. See [step 1](install/step1-build.md). |
| `cargo djinn` acts like an old version | Make sure `~/.cargo/bin/cargo-djinn` is a symlink to your build, not an old copy. Cargo looks there first. |
| `AMBIGUOUS` | Your specification allows two answers. Look at the counterexample and add the missing fact. |
| A contradiction | Two of your facts can't both be true. The editor marks the lines that clash. |
| The agent finishes without `PASS` | Run `cargo djinn status` to see which obligation is stuck. Sometimes the specification is fine and the proof is just hard: run `implement` again. |

## Where next?

[Djinn by Example](by-example.md) is a collection of tricks for writing
specifications, and the [language reference](reference.md) lists everything
you can write. The `example/` directory has larger crates to learn from:
`sort`, `sudoku`, `lz77`, and a whole gzip implementation.
