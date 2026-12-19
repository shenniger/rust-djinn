# macrodemo

Specification produced by macros: declarations a `macro_rules!` generates
(also under `#[cfg(feature = "wide")]`), statement and expression macros
inside declarations, nested macros, and a macro whose binder hygiene keeps
apart from the caller's names. See `src/spec.rs` and docs/implementation-notes/MACROS.md.

It needs `djinn-expand` (docs/src/intermediate/macros.md, "Setting up"). The solution and the proofs are
here; the generated Lean and the report are not, so run

```sh
cargo djinn expand     # what the macros add
cargo djinn verify     # translates, checks the proofs, writes djinn/report.toml
cargo test             # the build gate passes once verify did; checked calls of generated fns
```
