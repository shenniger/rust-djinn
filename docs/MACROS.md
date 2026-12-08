# Macros in specifications

_Status: new in this release._

Djinn's macro system is Rust's. Any Rust macro, `macro_rules!` or
procedural, from the crate or from a dependency, may produce
specification: whole declarations, constraint statements inside a body, or
an expression inside a constraint. rustc expands them, with its hygiene, its
paths and its crate loading, and `cargo djinn` reads the result from the
expanded crate through a small rustc driver, `djinn-expand`. The core knows
nothing about any particular macro: a family of similar functions or a
table generator is a macro that expands to the three forms below.

`example/macros` shows every form.

## The three forms

**Declarations.** A macro that expands to a `djinn!` block produces
declarations as if they were typed in. It may be called at item level or
among the declarations of a block:

```rust
macro_rules! clamp_for {
    ($name:ident, $t:ty) => {
        djinn! {
            #[requires(lo <= hi)]
            pub fn $name(x: $t, lo: $t, hi: $t) -> r: $t {
                lo <= r <= hi;
                x < lo => r == lo;
                x > hi => r == hi;
                lo <= x <= hi => r == x;
            }
        }
    };
}

clamp_for!(clamp_u8, u8);

djinn! {
    clamp_for!(clamp_u16, u16);
    pub fn in_band(x: u8) -> b: bool { b == (clamp_u8(x, 10, 20) == x); }
}
```

Each generated declaration is implemented, verified, gated and listed by
`status` on its own, and handwritten declarations may call it. A macro may
also expand to Rust items beside the block (an `enum` the declarations use,
a `const` table, a driver function): they join the specification like the
file's own items.

**Statements.** A macro called where a constraint statement may stand
expands to `djinn::stmts! { … }`:

```rust
macro_rules! within {
    ($x:tt, $lo:tt, $hi:tt) => { djinn::stmts! { $lo <= $x; $x <= $hi; } };
}

djinn! {
    #[requires(lo <= hi)]
    pub fn clamp_mid(x: i32, lo: i32, hi: i32) -> r: i32 {
        within!(r, lo, hi);
        lo > 0 => within!(r, 1, hi);   // `=>` implies every statement
        …
    }
}
```

The statements stand where the call stood, as one: after `c =>` all of them
are implied, and a `#[cfg(..)]` on the call selects all of them.

**Expressions.** A macro inside a constraint expression (also in
`#[requires]`) expands to `djinn::expr! { … }`. The expression takes the
place of the call in parentheses, so precedence is the one the macro author
wrote:

```rust
macro_rules! larger {
    ($a:tt, $b:tt) => { djinn::expr! { if $a >= $b { $a } else { $b } } };
}
```

Pieces nest: a `djinn::stmts!` may call other statement or expression
macros, which are expanded in their turn.

### What a macro author should know

- **Matchers.** Specification syntax is not Rust expression syntax
  (`lo <= r <= hi`, `x in v`, `=>`), so `$x:expr` does not match it in
  general. Use `tt` and `$($x:tt)*`; parenthesise a call that is passed as
  one argument (`within!(r, lo, (larger!(lo, hi)))`).
- **Entry points by path.** Write `djinn::stmts!` / `djinn::expr!` (or
  `::djinn::…`). A macro library is an ordinary crate that depends on
  `djinn` and exports its macros.
- **Where a call resolves.** A call inside a declaration is re-emitted in
  item position at the place of the `djinn!` block, so a `use` in that
  module and a `macro_rules!` defined above the block both work.
- **Exactly one piece per call.** A macro called inside a declaration must
  expand to exactly one `djinn::stmts!` (statement position) or
  `djinn::expr!` (expression position), plus any Rust items. Anything else
  is an error at the call.
- **Hygiene.** As in Rust, a name a `macro_rules!` writes is not the
  caller's name. A binder the macro introduces (`exists k`, `any k`,
  `for k in`, a closure's `|k|`) is renamed apart (`k_1`, …) when the
  declaration also holds a `k` of the caller's, so a macro's private
  binder cannot capture the caller's variable. A parameter or result whose
  name the declaration's other side uses with a different origin is an
  error, as the same mismatch is in Rust. Declarations without such a
  clash keep every name.
- **Attribute macros on declarations** are not supported: rustc parses the
  item an attribute is on before the attribute runs, and a constraint body
  is not Rust. A function-like macro that wraps the declaration does the
  job.
- **Doc comments** on declarations are allowed and are not part of the
  declaration's text (so they never make it stale).

## Features (`#[cfg]`)

Expansion happens under the crate's active features, the profile `cargo
djinn` works with (`--features`, `--no-default-features`, the defaults
otherwise): the driver runs `cargo check` with the same feature arguments
and the macros evaluate `#[cfg]` under the same set. So:

- `#[cfg(feature = "…")]` on an item-level macro call selects it and every
  declaration it produces (rustc does);
- `#[cfg(..)]` on a generated declaration, a statement or a `match` arm
  inside a generated block works as it does in a typed block;
- `#[cfg(..)]` on a statement macro's call selects all of its statements;
- `#[cfg(..)]` on a macro call among a block's declarations selects the
  call (only `cfg` / `cfg_attr` are allowed there).

`cargo djinn expand --no-default-features` shows what another profile
holds.

## Across Djinn crates (MODULES.md)

Macros and [Djinn dependencies](MODULES.md) combine both ways:

- **A dependency's macros in this crate.** A dependency may export
  macros (`#[macro_export]`, written with full paths: `::djinn::djinn!`,
  `::djinn::stmts!`), and this crate calls them like its own
  (`use dep::{clamp_for, within};`). What they produce is this crate's
  specification: generated declarations are this crate's, pieces in its
  declarations are gated by its report.
- **A dependency whose specification macros produce.** A dependency's
  declarations are read from its sources, and those of such a dependency
  are not the whole of it. A dependency counts as one when a declaration
  of its calls a macro, a macro is called among the declarations of one of
  its `djinn!` blocks, or a file under its `src/` calls at item level a
  macro that may expand to a `djinn!` block. Where specification is
  written (a specification file, a file in the module tree of one, or a
  file that invokes `djinn!`, `func!` or `rel!`) that is any macro the
  dependency defines itself (`macro_rules!`, in any of its files), one of
  its own Djinn dependencies' (by path, or imported with `use`), or a call
  whose arguments mention `djinn` (`cfg_if!` around a block). In any other
  file (the driver, a C ABI, other glue) only a macro that can reach a
  `djinn!` block counts: a Djinn dependency's, or one whose definition
  invokes `djinn!`, `func!` or `rel!` or such a macro in turn; an ordinary
  helper macro there is not specification. A macro of std or of some
  other crate (`thread_local!`, `bitflags!`) does not count, so a
  dependency that uses no specification macros is read from its files as
  before. `cargo djinn` then expands it too (`cargo check -p <dep>` with the
  driver, from this crate, with the features the dependency graph gives it)
  and reads the synthetic files written under
  `.djinnscratch/expand/deps/<dep>/` in place of its own (`specs.json` there
  lists them with their modules): the declarations its macros generate can
  be named (`use dep::clamp_u8;`), and `Deps/<dep>/spec.rs` shows the
  implementer the expanded specification. The build gate cannot expand a
  dependency: it reads the names from that list, and takes such a
  dependency's declarations as the dependency's own report records them;
  the dependency's own build holds its expansion to that report, so a
  change there stops this crate's build until it is verified again.

`example/macros-user` uses `example/macros` both ways, including
`macrodemo::clamp_i16`, which a macro produces in `macrodemo`'s `src/extra.rs`,
a module without a `djinn!` block.

## Checked calls and `no_std`

The `<f>_pre` / `<f>_checked` companions ([CHECKED_CALLS.md](CHECKED_CALLS.md))
are emitted by `djinn!` beside every `fn` it is given, whoever wrote the
block, so a generated `fn` has them too. The macro computes them from what
it sees: a `#[requires]` that calls a macro, or one that reaches a relation
whose body calls a macro, cannot be made executable there, so that `fn` gets
no companions and the hidden `__DJINN_NO_PRE_<f>` constant says why
(fail-closed: a caller does not build). A `requires` written without macros
keeps its companions even when the body uses them.

A `no_std` crate works unchanged: the driver checks the profile's
build, with `std` on as the verifier reads the specification
([NO_STD.md](NO_STD.md)), and the hoisted calls expand in the `no_std` build
like any other item.

## The build gate

`djinn!` sees a declaration with its macro calls unexpanded, so the report
records two texts for such a declaration: `tokens`, the declaration as
verified (calls filled in, a binder hygiene renamed apart), and `written`,
the declaration as the macro sees it, which the gate compares against. What
a call expands to is checked by `djinn::stmts!` / `djinn::expr!`
themselves: each compares its own text with the `pieces` the report
recorded and refuses to compile when the macro's definition changed since
the last verify. A generated declaration is gated by the `djinn!` block
that carries it, like a typed one; the report marks it `generated`, and a
block that uses it without seeing its text (it is in no file) takes it as
the report records it. A declaration deleted from a file is gone to the
gate, like any other: what used it is stale, and its leftover solution
function is an orphan.

## How it works

1. **Traces.** Under the driver (`DJINN_EXPAND_OUT` in the environment),
   `djinn!` also leaves every declaration behind as the transcriber of an
   inert `macro_rules! __djinn_decl_<name>_<hash>`, which rustc keeps in
   the expanded crate with every token's span. Everywhere else
   (`cargo build`, Charon) the expansion is the one Djinn always had, plus
   the hoisted calls of a block that has any.
2. **Hoisting.** A macro call inside a declaration is parsed as
   `__djinn_macro_call()` and re-emitted in item position right after the
   declaration, where rustc expands it in place, so the pieces
   (`__djinn_stmts_*` / `__djinn_expr_*` traces) follow the declaration in
   the order of the calls.
3. **The reader.** `djinn-expand` (`rust-djinn/expand`) is a
   `rustc_driver` on Charon's pinned nightly. Run by `cargo djinn` as
   cargo's `RUSTC_WORKSPACE_WRAPPER`, it builds dependencies with the real
   rustc and, for the crate itself, stops after expansion and writes
   `.djinnscratch/expand/snapshot.json`: the traces with the position and
   hygiene mark of each token, and the crate's `struct`, `enum`, `const`
   and `fn` items with their modules and derives. It parses no constraint;
   everything that understands Djinn stays on stable.
4. **Synthetic files.** `cargo djinn` fills every call with its piece and
   writes what the expansion adds as specification files under
   `.djinnscratch/expand/`: a file whose declarations call macros, with each
   such declaration replaced in place by its filled text (line count kept),
   and the declarations and items macros generate appended to the file of
   their call. These stand in for the user's files for every command;
   errors inside them are reported at the user's token (a macro's own
   tokens at the macro definition, an argument at the call). A crate whose
   expansion adds nothing has no synthetic file: every command reads
   exactly the files it read before, and the generated Lean is
   byte-identical.

Without the driver (not installed, or `DJINN_EXPAND=off`) nothing is
synthesized, and a declaration that calls a macro, a macro call among a
block's declarations, or an item-level call of a macro that may produce
specification (the rule above) is an error rather than being read without
its expansion.

## Reviewing a macro-produced specification

What is verified is the expansion, so that is what a reviewer reads:

- `cargo djinn status` lists every declaration macros generated or filled
  in, with the macro call that produced it (or the declaration, for filled
  calls) and the line of its expanded text in the synthetic file; a
  `#[weakly_specified]` one is flagged for review there.
- `cargo djinn expand --show NAME` prints one declaration as verified and
  where it comes from (a dependency's `dep::name` too).
- The implementer's guide (`GUIDE.md`, section 3c) lists the same
  declarations with their expanded text.

## Implement and optimize (jails)

An agent works in a jail, a copy of the crate; its `./verify`, `./status`,
the MCP `verify` tool and the harness's own verify of the result all verify
the real crate with the jail's solution and proofs, so they read the same
expansion. The jail's scripts and MCP server carry the driver the jail was
made with (`DJINN_EXPAND`, which the agent's environment may override), and
its `Cargo.toml` the absolute `expand` path. When macros produce part of the
specification the jail also gets:

- `expanded/`: the synthetic files (the crate's and its dependencies'),
  read-only, refreshed after every verify;
- `./expand`: `cargo djinn expand` of the real crate (`--show NAME`);
- a note in `CLAUDE.md`/`AGENTS.md` and the guide's section 3c.

Every file under the jail's `src/` is the specification's, not only the
specification files: a macro may be defined anywhere there. An edit is
reported and restored by the next verify and never reaches the verifier.

## Verus

`cargo djinn verify --backend verus` works on a macro-produced specification:
the mirror holds the generated items (derives included, in the module that
produced them), the filled declarations become relations like any other
(splices, `cfg`-selected statements, hygiene-renamed binders: a renamed `exists`
binder is an existential with its trigger, so a solution provides the witness,
as `example/macros`' `echo` does). `example/macros` verifies with both
backends. Djinn dependencies (MODULES.md) are not supported by the Verus
backend yet (dependency declarations are lowered as `dep::name_spec`, which
is no Verus name), with or without macros.

## Installing `djinn-expand`

The driver links rustc itself, so it is built on the nightly Charon is
pinned to (`rust-djinn/expand/rust-toolchain.toml`), outside the stable
workspace:

```sh
rustup toolchain install nightly-2026-09-17 --component rustc-dev llvm-tools rust-src
cd rust-djinn/expand && cargo build --release
```

The build writes `djinn-expand.toolchain` next to the binary; `cargo djinn`
reads it (also through a symlink to the binary) and runs that toolchain's
cargo under `rustup run <channel>`. Name the binary with `expand = "…"` in
`[package.metadata.djinn]`, `DJINN_EXPAND=/path/to/djinn-expand`, or put it
on `PATH` (a symlink into `~/.cargo/bin` will do). Where another `cargo`
stands in front of rustup's on `PATH` (Homebrew's), `rustup run` is not
enough: that `cargo` still calls the `rustc` in front, which has no
`rustc_private` crates (`can't find crate for rustc_ast`). Put the pinned
toolchain's own binaries first:

```sh
TC=~/.rustup/toolchains/nightly-2026-09-17-$(rustc -vV | sed -n 's/^host: //p')
PATH=$TC/bin:$PATH cargo build --release
``` `cargo djinn expand` takes the snapshot and lists what
macros add; `translate`, `verify`, `status`, `smoke-test` and the rest take it
once per run.

## Not done

- **The editor.** The language server checks unsaved buffers and reads the
  source files only: declarations macros produce are not shown, and a
  declaration that calls a macro is reported as calling an unknown
  function. `cargo djinn status` and `smoke-test` see everything.
- **Djinn dependencies with the Verus backend**: not supported by the Verus
  backend yet, macros or not (see above).
