# FAQ

## Do I need to know Lean?

No. You write specifications in djinn and the rest of your program in Rust.
Lean works behind the scenes as the proof checker, and the agent writes the
Lean proofs. You'll only see Lean if you go looking for it, for example via
the `proofs` button in the editor.

## I heard people are rewriting their code in Lean. Is this different?

Yes, in that djinn also has you write your program as a set of constraints,
so you are getting many of the benefits of writing your code in Lean.

No, in that djinn aims to bring verification into your Rust crate.
A djinn function is an ordinary Rust function. It lives in
your existing crate, is built by `cargo`, and is called by the rest of your
code like any other function. There's no second language to call into, and
no boundary to cross. You can verify one function today, leave the rest of
your program as it is, and add more later. For that reason, djinn uses
Rust's type system, not Lean's.

If you can read Rust, you can read a djinn specification. You don't need to learn Lean's syntax,
its type theory, or how to write proofs: Lean is only the proof checker
behind the scenes.

## Can an AI help me write the specification, too?

Yes. djinn comes with a skill for Claude Code that helps you write and fix
specifications, and runs the smoke-test for you. See [how to install
it](install/step3-agent.md#optional-help-with-writing-specifications).

## How do you know that a specification is unambiguous?

Because it's proven. For every function, the agent has to prove an
obligation called `unambiguous`: if two outputs both satisfy your
specification for the same input, they're equal. Lean checks that proof like
any other, so a function only compiles once its specification is known to
allow exactly one answer.

You usually find out much earlier, though. The smoke-test searches small
inputs for two different answers while you type, and when it finds some, it
shows you the input. Most ambiguities are caught that way, in seconds.

## What if the LLM just doesn't find an implementation? Isn't this undecidable?

Yes, it is. Whether a specification can be implemented at all, or whether it
allows exactly one answer, is undecidable in general, and no tool can always
find the code or the proof. Sometimes the agent will get stuck.

What matters is what happens then: **you don't get wrong code, you get no
code.** A function without a finished proof doesn't compile. A compiler that
sometimes doesn't finish is a new kind of problem, but it's a much better one
than a compiler that quietly produces broken programs.

In practice, LLMs are really good at this and silent failures don't really happen
very often. In the very rare case, there's a lot of strategies you can do about it:

- The smoke-test catches most impossible or ambiguous specifications in
  seconds, before an agent ever sees them.
- `cargo djinn status` shows which obligation is stuck. A stuck
  `unambiguous` often means the specification really is ambiguous, just not
  for inputs small enough for the smoke-test to try.
- Simplify: split a big function into smaller ones, or pull an idea out into a
  [rel](intermediate/rels.md).
- Try again, or try the other agent. Proof search has some luck to it.
- `--limit` caps what a run can cost, so a stuck run doesn't get expensive.

## What does it cost?

The checking (smoke-test, `verify`, benchmarks) is free and runs on your
machine. The agent costs money, or uses up your subscription. As a rough
guide: a small function like an absolute value takes a few minutes, and costs
a fraction of a dollar with Codex or a dollar or two with Claude. The two
`optimize` rounds in the [sorting example](optimization/example.md) cost
about $8 with Claude. Pass `--limit 5` to stop any run at about five
dollars.

## What can't djinn do?

Djinn is fundamentally limited by the Rust its backends can process.

Currently, djinn cannot handle floating-point numbers, generics, traits or
methods (`self` parameters), closures as arguments, tuples (use a
struct), `Box`, `HashSet` or `BTreeMap`. It can only handle `HashMap` if its keys
are integers.

Apart from that, anything with side effects (files, network, threads, printing)
stays in ordinary Rust.

We are actively working on these restrictions.

## What about side effects?

djinn functions don't have any. A djinn function takes inputs and produces
outputs (a `&mut` parameter counts as an output), and that's all it does: no
printing, no files, no network, no clock, no randomness, no global state. The
generated code can't do these things either; it wouldn't pass verification.

Side effects live in the ordinary Rust around your djinn functions. A typical
program reads its input in Rust, hands it to djinn functions that do the real
work, and writes the result in Rust. If you need randomness, generate it in
Rust and pass it in as an input.

## What exactly does a proof rely on?

Besides your specification: the ordinary Rust that calls djinn functions has
to keep their preconditions (or use the `_checked` variants), and ordinary
Rust helpers that a specification calls become part of it. Then there's the
toolchain that checks the proofs (Charon, Aeneas, Lean, djinn itself, and
`rustc`). Proofs don't cover speed, memory or timing, and verified crates
only build for 64-bit targets.

## `cargo build` passed. Does that mean the proofs were checked?

Not on your machine. `cargo build` checks that your files still match
`djinn/report.toml`, the record of the last `cargo djinn verify`, and trusts
what that record says. If you pulled changes from someone else, run
`cargo djinn verify` (it's free) to check the proofs yourself, and run it in
CI. See [What this proves](first-steps.md#what-this-proves).

## Can djinn reuse Rust code I already wrote?

Partly. Put your code in `djinn/solution/mod.rs` and write a specification
for it, and `cargo djinn implement` will reuse it. But the agent is allowed
to change the code if that's easier than proving it, so there's no guarantee
your version survives. If you know Lean, you can write the proofs yourself;
`cargo djinn verify` checks them whoever wrote them.

## Do I still need tests?

Yes, but they test something different. The proofs already show that the
code does what the specification says. Tests now check that the
*specification* says what you meant: a few `#[test]`s with known inputs and
outputs are a cheap way to catch a specification that's precise, unambiguous,
and wrong.

## How do I use djinn functions as methods of my types?

Currently, djinn functions are free functions; they can't take `self`. Write an
ordinary method that calls them:

```rust
impl Ledger {
    pub fn transfer(&mut self, t: Transfer) -> bool {
        spec::transfer(&mut self.balances, t)
    }
}
```

We are working on this.

Types that a specification uses (like `Transfer` here) have to be declared
in a file with a `djinn!` block.

## Why does `!=` behave strangely with a rel?

A rel can have many answers, and using it inside an expression means "*some*
answer". `perm(v) == r` reads as "some rearrangement of `v` equals `r`",
which is what you want. But `perm(v) != r` reads as "some rearrangement of
`v` is different from `r`", which is true for almost any list. To say "`r` is
not a rearrangement of `v`", write `!(perm(v) == r)`.

This only matters for rels with several answers. A `fn` has exactly one, so
`!=` means what you'd expect.

## Is it safe to let the agent run on my machine?

The agent works on a copy of your crate, and runs builds, tests and
benchmarks on your machine. How much else it may do depends on the agent:
Claude Code and Antigravity only get a list of allowed commands, and Codex
runs in its own sandbox that limits writes to the copy. `--yolo` lifts these
restrictions. If that's not enough for you, run djinn in a virtual machine or
a separate user account.

## Which Lean may the proofs use?

Almost all of it: proofs may define their own tactics, elaborators and
macros, since those run only while Lean checks the file. Before it runs
Lean, `cargo djinn verify` refuses the Lean that reaches further:

- commands that run code (`#eval`, `#guard`, `#widget`, `#postprocess_traces`,
  `register_error_explanation`, `idbg`, `run_cmd`, `run_elab`, `run_meta`,
  simprocs, Lean's `builtin_*` commands) or end the file early (`#exit`);
- `initialize`, which runs code whenever the module is imported. Two forms
  are allowed: `` initialize registerTraceClass `x `` and
  `initialize r : IO.Ref T ← IO.mkRef v`, each alone on its line;
- commands that expand to `initialize`. Three are allowed:
  `register_simp_attr`, `register_label_attr` and `register_option`.
  Others that the check knows of, such as `register_grind_attr` and
  Aeneas's `register_simp_attr'`, are refused;
- attributes that bind or run compiled code (`init`, `extern`,
  `implemented_by`, `export`, `builtin_*`, …), however they're written;
- `unsafe`, evaluating terms (`evalExpr`, `evalConst`, …), and the `IO`
  library beyond printing, timing and references.

The check reads files the way Lean's lexer does. A keyword glued to other
text, quoted with `«»`, written as a name literal such as `` `init `` or
spelled out as a string still counts. A comment or string doesn't hide code
from it.

The check is a second line of defence. A text scan can't see what a macro
expands to, so a command from a library or one the proofs define may still
expand to `initialize`. The real boundary is the sandbox Lean runs in
(Landlock on Linux; see
[Installing Lean](install/lean.md#a-note-on-linux-landlock)), together with
the final audit, which re-checks every proof in Lean's kernel.

## How do I give the agent hints?

Pass them with `--prompt "…"` or `--prompt-file FILE` to `implement` or
`optimize`. Hints change *how* the agent works ("use a hash map", "try a
lookup table"), never *what* is computed: that's still up to your
specification.

## What should I commit?

Everything in `djinn/`: the solution, the proofs (including the generated
Lean files) and `report.toml`. Leave out `djinn/proofs/.lake`,
`.djinnscratch/` and `target/`.

This allows a user to compile your code without running their own implementer
or verifier if they want to.

## I updated djinn, and now nothing builds.

After an update, the records of earlier verifications may be outdated, and
the build says so. Run `cargo djinn verify` once in each crate. It doesn't
need an agent.
