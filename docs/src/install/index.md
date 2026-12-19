# Installing djinn

A working djinn setup has four parts, and this guide has one page for each:

1. **[Build djinn](step1-build.md)**: the `cargo djinn` command and the
   `djinn!` macro.
2. **[Pick a backend](step2-backend.md)**: the proof tools that check the
   LLM's work. Most people want [Aeneas + Lean](lean.md), and on macOS and
   Linux there's a [prebuilt version](lean.md#option-1-a-prebuilt-bundle) that installs in minutes.
3. **[Set up a coding agent](step3-agent.md)**: Claude Code, Codex or
   Antigravity, which writes the code and the proofs.
4. **[Set up your editor](step4-editor.md)** (optional, but you'll want it).

Building everything from source takes an afternoon, most of it waiting for
things to compile. With the prebuilt backend, it's more like half an hour.

You need a Unix-like system (Linux or macOS) with
[rustup](https://rustup.rs) installed. Windows has not been tested.

Once you're done, the [next steps](next-steps.md) page tells you where to go.
