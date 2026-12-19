# Macros

Rust's macro system is really powerful, and you can use it on top of Djinn!

Take this example:
some specifications are really tables. An instruction set is a list of
opcodes and their byte values. A protocol is a list of states and the events
that move between them. You'd like to write that list once, and have the
types, the functions and the proofs follow from it.

That's what macros are for. djinn's macros are ordinary Rust macros
(`macro_rules!`), and they can produce specifications.

## One table, three things that agree

Here's an instruction set. One macro call lists the opcodes and their byte
values:

```rust
opcodes!(Op, encode, decode {
    Nop  = 0x00,
    Push = 0x01,
    Pop  = 0x02,
    Add  = 0x10,
    Jump = 0x20,
});
```

From that, the macro produces an `enum Op`, an `encode` function that turns
an opcode into its byte, and a `decode` function that turns a byte back into
an opcode, or `None` if no opcode has that byte:

```rust
macro_rules! opcodes {
    ($name:ident, $encode:ident, $decode:ident { $($op:ident = $code:literal),* $(,)? }) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        pub enum $name { $($op),* }

        djinn! {
            pub fn $encode(op: $name) -> b: u8 {
                match op { $($name::$op => { b == $code; })* }
            }

            pub fn $decode(b: u8) -> r: Option<$name> {
                if b in range($encode) {
                    exists op: $name { $encode(op) == b; r == Some(op); }
                } else {
                    r == None;
                }
            }
        }
    };
}
```

Look at `decode`. It doesn't list the opcodes again. It says: "if some
opcode encodes to `b`, return that opcode." So the decoder can never fall out
of step with the encoder. Add an opcode to the table, and both functions grow
with it.

And there's a check you get for free. `decode` has to be unambiguous, like
every djinn function. If you accidentally gave two opcodes the same byte,
`decode` would have two possible answers for it, and the proof can't go
through. A copy-paste mistake in the table becomes an error.

Both generated functions are implemented, verified and listed by
`cargo djinn status` like any you'd have typed in, and the rest of your
specification can call them.

## A state machine from its transitions

Here's a traffic light. It has three states and two kinds of events, and the
table lists what each event does in each state:

```rust
state_machine!(step(Light { Red, Green, Yellow }, Event { Timer, Emergency }) {
    Red    + Timer     => Green,
    Green  + Timer     => Yellow,
    Yellow + Timer     => Red,
    Green  + Emergency => Red,
    Yellow + Emergency => Red,
});
```

The macro declares both enums and a function `step(s, e)` that returns the
next state. One fact per row says where that row leads, and one last fact
says that every combination not in the table leaves the state as it is:

```rust
macro_rules! state_machine {
    ($step:ident($state:ident { $($s:ident),* }, $event:ident { $($e:ident),* }) {
        $($from:ident + $on:ident => $to:ident),* $(,)?
    }) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        pub enum $state { $($s),* }

        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        pub enum $event { $($e),* }

        djinn! {
            pub fn $step(s: $state, e: $event) -> r: $state {
                $( s == $state::$from && e == $event::$on => r == $state::$to; )*
                $( !(s == $state::$from && e == $event::$on) && )* true => r == s;
            }
        }
    };
}
```

Again, mistakes in the table can't slip through. Two rows for the same state
and event, leading to different places, contradict each other: for that
input, no answer fits, and djinn says so.

## Setting up

Macros need one more tool, **djinn-expand**. It asks the Rust compiler to
expand your macros, so djinn can see what they produce. It's built with the
same nightly compiler as Charon:

```sh
# in the checkout:
cd rust-djinn/expand
TC=~/.rustup/toolchains/nightly-2026-09-17-$(rustc -vV | sed -n 's/^host: //p')
PATH=$TC/bin:$PATH cargo build --release
```

(The `PATH=…` part makes sure the build uses that nightly compiler, even if
you have another Rust installed, say from Homebrew.)

Then tell djinn where the driver is, the same way as for the other tools. A
line in your shell profile is easiest:

```sh
export DJINN_EXPAND=/path/to/rust-djinn/rust-djinn/expand/target/release/djinn-expand
```

(A symlink called `djinn-expand` somewhere on your `PATH` works too, and so
does `expand = "…"` in your crate's `[package.metadata.djinn]`.)

Crates without macros in their specifications don't need any of this.

## Three kinds of macro

The examples above expand to whole `djinn!` blocks. Macros can also produce
smaller pieces, to be used *inside* a function:

| A macro that expands to… | can be used… | and produces |
|---|---|---|
| `djinn! { … }` | where you'd write an item, or among the declarations of a `djinn!` block | whole functions and relations |
| `djinn::stmts! { … }` | where you'd write a fact | one or more facts |
| `djinn::expr! { … }` | inside a fact, or in `#[requires]`/`#[ensures]` | a value |

For example, a macro that expands to `djinn::stmts! { $lo <= $x; $x <= $hi; }`
can be called as `within!(r, lo, hi);` in a function body, and both facts
stand where the call stood. An expression macro's result is put in
parentheses, so you don't have to worry about operator precedence.

Two tips for writing them:

- **Use `tt` in the matcher**, not `expr`. Specifications aren't quite Rust
  expressions (`lo <= x <= hi` and `=>` aren't valid Rust), so `$x:expr`
  often won't match. `tt` matches a single token, or anything in
  parentheses.
- So when you pass something longer than one token, put it in parentheses:
  `within!((r.lo), 0, 10);`.

## Features

A macro call is an item like any other, so `#[cfg]` works on it as you'd
expect:

```rust
#[cfg(feature = "extended")]
opcodes!(ExtOp, encode_ext, decode_ext { Mul = 0x30, Div = 0x31 });
```

## Sharing macros between crates

Macros can live in their own crate and be used by others, like any Rust
macro. Mark them `#[macro_export]` and write full paths inside
(`::djinn::djinn!`, `::djinn::stmts!`, `::djinn::expr!`), since the crate
using them might not have imported anything.

## Seeing what a macro produced

What gets verified is what your macros expand to, so that's also what you
should read when reviewing. Two commands help:

```sh
cargo djinn expand                 # lists everything the macros added
cargo djinn expand --show decode   # one declaration, expanded
```

`cargo djinn status` also has a section listing every declaration that
macros generated or filled in, and where they came from.

> [!NOTE]
> The editor plugin doesn't understand macros yet. It won't show the status
> of generated functions, and it may complain that a function calling a
> macro calls something unknown. `cargo djinn status` and
> `cargo djinn smoke-test` see everything.

## Good to know

- A macro used inside a function must expand to exactly one
  `djinn::stmts!` (where a fact goes) or `djinn::expr!` (inside a fact).
- Macros can call other macros.
- Attribute macros (`#[my_macro] pub fn …`) don't work on djinn declarations.
  Use a macro that wraps the whole declaration instead.
- If a `#[requires]` uses a macro, djinn can't generate the `_checked`
  companion that checks the precondition at runtime.

The `example/macros` and `example/macros-user` crates in the checkout show
more, both fully verified. The [implementation
notes](https://github.com/shenniger/rust-djinn/blob/master/docs/implementation-notes/MACROS.md)
explain how it works under the hood.
