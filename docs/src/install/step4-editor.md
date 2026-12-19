# Step 4 (optional): Set up your editor

The editor plugin shows the proof status after every function, runs the
smoke-test as you type, and gives you buttons for implementing and verifying.
It makes djinn much nicer to use.

## VS Code

The extension lives in `editors/vscode`. Package it once and install it:

```sh
# in the checkout:
cd editors/vscode
npm install
npx @vscode/vsce package --allow-missing-repository
code --install-extension rust-djinn-*.vsix
```

That's it: the extension finds `rust-djinn-lsp` on your `PATH`. Its settings
are all under `djinn.` (for example `djinn.agent` picks the agent).

## Neovim

`editors/nvim/djinn.lua` is a complete configuration for Neovim 0.10 or
later. Try it without touching your own config:

```sh
# in the checkout:
nvim -u editors/nvim/djinn.lua example/clamp/src/spec.rs
```

To add djinn to your own config, copy what you like from that file. The
essential part is starting the language server for Rust files:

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

Also add this to the settings of your rust-analyzer setup, so that it doesn't
show an error on every function that isn't verified yet:

```lua
settings = { ["rust-analyzer"] = { cargo = { extraEnv = { DJINN_GATE = "off" } } } }
```

(The VS Code extension does this for you.)

That's it! Have a look at the [next steps](next-steps.md).
