# macrouserdemo

A Djinn crate over `macrodemo` (`example/macros`), whose specification macros
produce: it generates a declaration with `macrodemo`'s exported
`clamp_for!`, calls its exported `within!` inside a declaration, and names
`macrodemo::clamp_u8`, a declaration a macro generated there. See
`src/spec.rs`, docs/MACROS.md and docs/MODULES.md.

It needs `djinn-expand` (docs/INSTALL.md): `cargo djinn` expands
`macrodemo` too, to read the declarations its macros generate. Verify
`example/macros` first (its report is what this crate's build gate holds
`macrodemo`'s declarations to), then

```sh
cargo djinn expand     # what the macros add, here and in macrodemo
cargo djinn verify
```
