# Step 2c: Aeneas and Rocq

> [!NOTE]
> The Rocq backend is experimental and lives on its own branch,
> [`rocq-backend`](https://github.com/shenniger/rust-djinn/tree/rocq-backend).
> The smoke-test and `cargo djinn optimize` don't work with it yet. If you're
> not sure which backend to use, [Aeneas and Lean](lean.md) is the safer
> choice.

This backend works like the Lean one, but with
[Rocq](https://rocq-prover.org) (formerly Coq) as the proof checker. Charon
and Aeneas translate your Rust into a model, and Rocq checks the LLM's proofs
about it.

Why use it? Your specifications can **refer to definitions in an existing
Rocq library**. For example, you could say "this compiler preserves the
meaning of C programs" using CompCert's own definition of what C programs
mean, instead of writing that definition yourself.

## Switch to the branch

> [!TIP]
> Already have the Lean backend's Aeneas in `tools/aeneas`? The two versions
> can't share that directory, so the easiest way out is a second clone of
> rust-djinn just for the Rocq branch.

The Rocq backend isn't on `master` yet. Check out its branch and rebuild:

```sh
# in the checkout:
git checkout rocq-backend
cd rust-djinn && cargo build --workspace
```

The symlinks you created in [step 1](step1-build.md) pick up the
new build automatically.

## OCaml, Charon and Aeneas

Follow the [OCaml](lean.md#ocaml) section of the Lean page. Then build
Aeneas. The Rocq backend was tested with upstream Aeneas (not the fork the
Lean page uses), at commit `7d2dc399`:

```sh
# in the checkout:
mkdir -p tools && cd tools
git clone https://github.com/AeneasVerif/aeneas
cd aeneas && git checkout 7d2dc399
opam install ppx_deriving_hash re menhirLib   # on top of the Lean page's list
make setup-charon && make
```

You don't need Lean or the Aeneas Lean library for this backend.

## Rocq

Install Rocq 9 with its standard library. A separate opam environment works
well:

```sh
opam switch create rocq 5.4.0
eval $(opam env --switch=rocq)
opam install rocq-prover
rocq --version
```

If `rocq` isn't on your `PATH` when you run djinn, tell djinn where it is with
`DJINN_ROCQ=/path/to/bin/rocq`, or with `rocq = "…"` in your crate's
`[package.metadata.djinn]`.

## Check that it works

```sh
# in the checkout:
cd example/clamp-rocq
cargo djinn verify
```

After Charon, Aeneas, and a few Rocq compile steps, it prints
`audit: 12 obligation(s), every one proved` and `PASS`, in under a minute.

To use the Rocq backend in your own crate, set `backend = "rocq"` in its
`[package.metadata.djinn]`, or add `--backend rocq` to each command.

## What's different from Lean

- **No smoke-test and no `optimize`** yet. `implement` and `verify` work.
- **A smaller language**: no strings or `char`, no `HashMap`, and no
  recursion with `#[decreases]`.
- **Some extras**: specifications can name definitions from Rocq libraries.

The full story, including how to refer to a Rocq library, is in `docs/ROCQ.md`
on the `rocq-backend` branch.

Everything working? Go back to [step 3 of the install
guide](step3-agent.md).
