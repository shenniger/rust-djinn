# Modules: Djinn crates that use Djinn crates

_Status: implemented. The specification side (§1–§3, §5) is tested with
`smoke-test`, `translate`, `status`, the build gate and unit tests; the
implementation side (§4) has been run through `cargo djinn verify` on
`example-user/` (next to the `ukanren` crate): Charon extracts the
dependency's bodies, Aeneas names them as predicted, the dependency `fn`'s
`impl_correct` is generated and elaborates, and the run ends at the axiom
audit on the `sorry`s an implementer has yet to replace. The last section
says what each part does and what remains._

## The problem

A Djinn crate's specification is one flat namespace, so today the only way
for crate B to use crate A's relations is to list A's file among B's own
specification files (`spec = ["../a/src/vocab.rs", "src/spec.rs"]`).
That works for a file of `rel`s, and only for one. A's `fn`s cannot be
shared at all: nothing lets B's specification name them, and if B's
implementation called `a::spec::f`, B's verification would have to prove
A's code all over again (Charon follows the call), which defeats having
verified A.

What we want:

- A Djinn crate is installed like any Rust crate, centrally, from a
  registry or a path, and other crates depend on it with one line in
  `Cargo.toml`.
- B's specification uses A's `rel`s and `fn`s by name, as vocabulary.
- B's implementer may call A's verified implementation from Rust and
  replay A's proof, or ignore it and implement A's specification afresh.
  The choice is the implementer's, never the specifier's.
- Nothing of A is opaque: the verifier sees A's implementation as it sees
  B's, and nothing is trusted that was not checked in B's own package.

## The design in one paragraph

Distribution is Cargo's. A Djinn crate ships its specification sources,
`djinn/solution/`, `djinn/proofs/` and `djinn/report.toml` (it already
commits them; `cargo package` already includes them). `cargo djinn` and
the `djinn!` macro find a crate's Djinn dependencies through `cargo
metadata`: every direct dependency whose manifest has
`[package.metadata.djinn]`. A specification names a dependency's
declarations with Rust syntax (`use ukanren::{appendo, all};` or
`ukanren::appendo(l, s)`). Everything of a dependency that B reaches is
re-verified inside B's own Lean package, from the dependency's sources:
its declarations are lowered again under a sub-namespace, as if they were
local; its implementation, where B's implementation calls it, is
translated by Charon and Aeneas like B's own code, and its `impl_correct`
obligation is generated again, with the dependency's shipped proof as the
seed. Nothing of a dependency is opaque and no foreign Lean package is
imported. The implementer sees the dependency's specification and its
translated implementation side by side, and chooses: call the central
implementation and replay its proof, or write a bespoke one and prove it
against the same specification.

## 1. Distribution and discovery

A Djinn crate is a Cargo crate. "Centrally installed" means what it means
for Rust: in the registry cache, a vendored directory, a path or git
dependency. We add no second package manager.

What a crate ships (all already committed by convention; `.gitignore`
excludes only `.lake/` and `.djinnscratch/`):

```
src/…               the specification (and the driver)
djinn/solution/     the verified implementation
djinn/proofs/       the Lean package: Spec, Obligations, Proofs, Code, Vocab, lakefile
djinn/report.toml   what was verified, with the evidence fingerprint
```

A dependency is declared in `Cargo.toml` as usual:

```toml
[dependencies]
ukanren = "0.1"                       # or path = "../ukanren"
```

`cargo djinn` and the macro run `cargo metadata --format-version 1` once
per manifest (cached under `.djinnscratch/` by the manifest's hash; the
macro reads the cache and only falls back to running `cargo metadata`
when it is missing). From the resolved graph they take every *direct*
dependency whose manifest has `[package.metadata.djinn]` and which the
crate's specification files name as the head of a path (`use ukanren::…`,
`ukanren::appendo(..)`, in a `djinn!` block or around one):

```rust
struct Dep {
    name: String,        // the Cargo package name, `-` → `_`: the Djinn path prefix
    dir: PathBuf,        // the package's source directory
    specs: Vec<PathBuf>, // its specification files, per its own metadata
    ns: String,          // its Lean namespace
    work_dir: PathBuf,   // its djinn/ (solution, proofs, report.toml)
    deps: Vec<Dep>,      // its own Djinn dependencies, recursively
}
```

A Djinn crate the specification does not name is an ordinary Rust
dependency: the driver, the tests or other glue code may call it, but its
declarations do not join the crate's specification, so the two may use
the same names, and its code is not translated with the crate's (Charon
sees it as any other dependency). Naming is decided from the files on
every run; only the list of Djinn crates among the dependencies is cached.

Transitive dependencies are resolved recursively because A's
specification may itself name crate C's declarations; B's specification
cannot name C's unless B depends on C directly, as in Rust.

Features: a dependency's specification is read under the features Cargo
resolved for it (`cargo metadata` reports them), so `#[cfg]` in A means
in B what it meant when A was built.

## 2. Names

Within a crate the specification stays one flat namespace. A dependency
adds a second level, named after the crate:

```rust
djinn! {
    use ukanren::{appendo, all};       // Rust syntax, inside the block
    use ukanren::Token;                // enums and structs come along

    pub fn positives(l: &[i64]) -> r: Vec<i64> {
        for y in r { ukanren::membero(l) == y; y > 0; }   // or qualified
        for x in l { x > 0 => all(x) == r; }
    }
}
```

- `use dep::name;`, `use dep::{a, b};`, `use dep::*;` are items of the
  block. `syn` parses them; the parser records them on the `Program`
  (`imports: Vec<(String, String)>` of local name and qualified name).
- A qualified call `dep::name(…)` needs no `use`. The parser's "calls
  must be to a plain name" becomes "a plain name or `dep::name`".
- The Djinn path is `crate::decl`, whatever file of the dependency holds
  the declaration; the dependency's own namespace is flat, so this is
  unambiguous. It is *not* the Rust module path (`ukanren::spec::append`
  for the Rust function); the Rust path is the implementer's business and
  the guide states it.
- An imported name that collides with a local declaration, or two imports
  of the same name, is an error at the `use` (the claim check in
  `parse_sources_with_features` extends naturally).
- Only direct dependencies are nameable. A's specification is read with
  A's imports in scope, so a declaration of A that calls C's relation
  lowers correctly in B's package without B naming C.

## 3. Lowering: a dependency's declarations are relations

B's `cargo djinn translate` lowers the closure of every dependency
declaration that B's specification reaches (and nothing more) into B's
Lean package, under a dotted name that mirrors the Djinn path:

```
djinn/proofs/B/Spec.lean          namespace B.Spec
                                    def ukanren.appendo_spec … := …
                                    def ukanren.append_spec  … := …
                                    def positives_spec … := … ukanren.all_spec x r …
```

So `ukanren::appendo(l, s) == out` lowers to `ukanren.appendo_spec l s
out`. The dependency's enums, structs and `const` tables are emitted the
same way (`B.Spec.ukanren.Token`, `B.Tables.ukanren.K`). The Lean text is
produced by the same lowering as for local declarations, with the name
prefix: no second code path.

A dependency's `fn` is lowered as a relation. Its unambiguity is A's
obligation, proved in A, and B's specification does not need it: for B,
`ukanren::append(l, s) == out` is membership in `append_spec`, like any
`rel`. (If B's *specification* wants to rely on it being a function, that
is what `ensures` is for in A.)

Obligations of dependency declarations are generated again in B, under
B's `Obligations` namespace, and only those the audit needs:

| obligation | in B |
|---|---|
| `rel` `wf`, `exists` (`#[total]`) | generated and proved again, as `ukanren.conso.wf` |
| `fn` `wf` | generated and proved again |
| `fn` `unambiguous`, `ens_i` | not generated: A's business |
| `lemma` `holds` | not generated: A's business |
| `fn` `impl_correct`, `exists` | generated iff B's implementation calls the `fn` (§4) |

"Proved again" is cheap: `translate` seeds B's `Proofs.lean` with the
theorem bodies from A's shipped `Proofs.lean` for the same names (they
are keyed by declaration name, and the statements are textually the same
up to the prefix), so the agent usually has nothing to do. If A was never
implemented (a pure vocabulary crate such as `ukanren`, whose `rel`s
nobody paid to prove), the obligations are simply open in B, which is
what we want: using a vocabulary crate must not require it to have been
verified.

This is the "`rel`s get re-implemented on use" the design accepts, and it
is what makes a vocabulary crate usable without any Lean artefacts from
it: the specification side of the design reads only A's *sources*. §4
extends the same principle to A's implementations.

What `translate` writes for each dependency the specification uses, under
`<proofs>/<NS>/Deps/<dep>/` (regenerated every time, copied into jails
with the proof project, not part of the evidence):

| file | content |
|---|---|
| `spec.rs` | the dependency's specification files, concatenated |
| `solution.rs` | its verified implementation (`djinn/solution/mod.rs`) |
| `Proofs.lean.seed` | its `Proofs.lean`, renamed into B's names: `A.Spec.x` → `B.Spec.a.x`, `append_spec` → `a.append_spec`, `theorem append.wf` → `theorem a.append.wf` |
| `STATUS.md` | whether it is verified as shipped (its report says PASS and its evidence fingerprint matches its files), and the declarations B uses with their Rust paths |

## 4. Implementations: a dependency's code is translated, not modelled

Nothing of a Djinn dependency is opaque to Charon. B's `verify` runs
Charon from B's `fn`s as today, and tells it to extract the bodies of
every item it reaches in a Djinn dependency (`--include=ukanren::*`;
non-Djinn dependencies, `std` first of all, stay covered by the model
library as now). The "no escape hatches" check, which today fails on a
local opaque item, fails on an opaque item of a Djinn dependency too.
Aeneas then puts the dependency's code into B's package next to B's own:

```
djinn/proofs/B/Code/Funs.lean     B.spec.positives …          B's solution
                                  B.ukanren.spec.append …     A's solution, reached from B
                                  B.ukanren.solution.… …      A's helpers
```

So B's package holds, for every dependency `fn` that B's implementation
calls, both its specification (§3, `B.Spec.ukanren.append_spec`) and the
translation of its implementation. That makes the `fn`'s obligations
statable in B, and they are generated there:

| obligation of a dependency declaration | in B |
|---|---|
| `rel` `wf`, `exists` (`#[total]`) | generated and proved again, as `ukanren.conso.wf` |
| `fn` `wf` | generated and proved again |
| `fn` `impl_correct` (and the derived `exists`) | generated iff B's implementation reaches the `fn`; stated over the code translated in B |
| `fn` `unambiguous`, `ens_i` | not generated: A's business; B uses the `fn` as a relation |
| `lemma` `holds` | not generated: A's business |

Which `fn`s are reached is read from Aeneas's `translation.json` after the
run, as `impl_names_from_json` already does for local functions.

### The implementer's two options

The guide lists every dependency `fn` B's specification reaches:

```
ukanren::append(l: &[i64], s: &[i64]) -> Vec<i64>
    spec:   B.Spec.ukanren.append_spec
    Rust:   ukanren::spec::append            verified in ukanren 0.1.3
    code:   B.ukanren.spec.append            (once your solution calls it)
    proof:  B.Proofs.ukanren.append.impl_correct, seeded from ukanren's own proof
    Call it, or implement append_spec yourself: both are proved here.
```

1. **Call the central implementation.** The solution calls
   `ukanren::spec::append`. The obligation `ukanren.append.impl_correct`
   appears in B's `Obligations.lean`, pinned like every other, and its
   proof comes from A: `translate` copies A's shipped `Proofs.lean` into
   `B/Deps/ukanren/Proofs.lean` with A's Lean names rewritten to their
   names in B's package (the renaming is mechanical: `UKanren.Spec.x` →
   `B.Spec.ukanren.x`, `UKanren.spec.f` → `B.ukanren.spec.f`, and so on,
   driven by `translation.json`). The file is written once and never
   overwritten, like `Proofs.lean`; it is the implementer's. Same source,
   same Aeneas, same lowering: the replayed proof goes through unchanged.
   When it does not (A was verified with another Aeneas or `djinn`), the
   agent repairs it: it has A's code, A's specification and A's proof
   text in front of it, and nothing is hidden.

2. **Implement it afresh.** The solution does not call `ukanren::spec::append`;
   it has its own function, and the proof of B's `fn` uses a lemma the
   agent proves about it against `B.Spec.ukanren.append_spec`. This needs
   no tooling at all: helper functions in `solution/mod.rs` and helper
   lemmas in `Proofs.lean` are how every solution is written today.
   `cargo djinn optimize` can take this road on its own: a bespoke,
   inlined, or specialised `append` is a legal rewrite exactly when the
   verifier accepts it. (Optional sugar: `#[implements(ukanren::append)]`
   on a solution function makes the tooling pin
   `my_append.impl_correct` against `append_spec` as a named obligation,
   so `status` lists it.)

Both roads end in the same place: every line of Rust that B's `fn`s
execute, A's included, is translated in B's package and proved against a
specification regenerated in B's package.

## 5. Trust: nothing of a dependency is taken on faith

A dependency contributes *sources*: its specification, which is trusted
exactly as any specification is (it is what B's author chose to build
on), and its solution and proofs, which are verified again in B. Its
`report.toml` is only a hint: `status` shows whether A is verified as
shipped (its report says pass and its evidence fingerprint matches its
files), because that predicts whether the seeded proofs replay, but B's
verification does not depend on it.

B's `report.toml` records, per dependency, its name, version and the
tokens of each used declaration, as `uses = ["ukanren::appendo", …]`
entries with `kind = "dep"`. The gate's staleness closure then covers
them: bump `ukanren` to a version whose `appendo` changed, and every B
`fn` that reaches it reads "changed since verification", as today for a
local relation. The dependency's *solution* is covered by B's evidence
through B's regenerated `Code/`, which is what B's proofs are about.

The trusted computing base does not grow: Lean's kernel, the generated
`Spec.lean` (now including a dependency's declarations, regenerated
locally from its sources), the model library for non-Djinn code, Aeneas,
and the four axioms. The audit is unchanged: everything in B's package
is B's, and B's package is the only one, so the trusted-base rule and the
global names of `Vocab.lean` and the model files are not an issue. (A
dependency's own package, built when A was verified, is never imported.)

## 6. Costs, and what they buy

- **Lean builds grow** by the dependency code B reaches and its proofs.
  Mathlib dominates anyway, and Lake caches per module.
- **Proofs replay rather than import.** This is the price of no opacity:
  a dependency verified with another Aeneas may need its proofs repaired
  in B. In exchange, there is no version coupling between packages, no
  second Lake `require`, no shared-vocabulary package, and every theorem
  B's audit checks is about code in B's own package.
- **Cargo compiles A once** as a normal dependency, with A's own macro
  gate against A's shipped report; B's Rust calls A's compiled function.
  The code B's proofs are about is the code Charon read from A's sources,
  which is the code Cargo compiled.

## 7. What the user sees

```sh
cargo add ukanren                   # a Djinn crate, from the registry
```

```rust
djinn! {
    use ukanren::{membero, all};
    pub fn positives(l: &[i64]) -> r: Vec<i64> { … }
}
```

```
$ cargo djinn status
  dep  ukanren 0.1.3     verified as shipped ✓   uses: membero, all, append
  dep  ukanren::append   impl_correct ✓ (proof replayed from ukanren)   called by: concat
  func positives         unambiguous ✓  impl drafted  impl_correct ✓  → ok
  func concat            unambiguous ✓  impl drafted  impl_correct ✓  → ok
```

## 8. What is implemented, and where

| part | where | state |
|---|---|---|
| Discovery: `Dep`, `deps()` via `cargo metadata`, the `.djinnscratch/deps.json` cache keyed by `Cargo.toml` + `Cargo.lock`, only the dependencies the specification names (`named_deps`), `DepSources` | `syntax/src/project.rs`; `Config::deps` in `cargo-djinn/src/config.rs`; `gate::Project::deps` in `macros/src/gate.rs` | done; the macro runs `cargo metadata --offline` itself when the cache is missing (tested inside `cargo check`) |
| Names: `use dep::{a, b as c};`, `use dep::*;` as block items; `dep::name(..)` calls; errors for unknown crates and names and for clashes | `syntax/src/parse.rs` (`parse_block_items_with_features`, `use_imports`), `syntax/src/lib.rs::parse_crate_with_features` | done, unit-tested |
| The crate program: dependencies parsed recursively with their own imports, declarations qualified (`Decl::krate`, `Decl::module`), their calls qualified (`rename_calls`), types/consts/ambients merged unqualified, reached closure kept | `syntax/src/lib.rs`, `syntax/src/ast.rs` | done, unit-tested |
| Lowering: `Lowered::name` is the Lean form (`ukanren.appendo`), `Lowered::dep`; the five call-site formats go through `lean_decl` | `syntax/src/lower.rs` | done; `example-user`'s `Spec.lean` checked by eye |
| Obligations of dependency declarations: `wf`/`exists` generated, `unambiguous`/`ens` skipped, `impl_correct` iff Aeneas translated the `fn` | `syntax/src/emit.rs::obligations`, `verify.rs::impl_names*` | done; the `impl_correct` branch waits for a Charon run |
| Smoke-test with dependencies in scope (their declarations not checked) | `cargo-djinn/src/smoke.rs`, `lsp/src/main.rs` | done |
| Report and gate: qualified `uses` (`a : : b` in the canonical tokens), `kind = "func"` entries named `dep::f`, staleness closure over them | `syntax/src/project.rs::index_with`, `verify.rs::decl_statuses`, `macros/src/gate.rs` | done |
| `status`: `dep` lines for dependency `fn`s | `cargo-djinn/src/status.rs` | done |
| Charon: `--include=<dep>` per Djinn dependency, `--start-from` only for the crate's own items; an opaque dependency item fails the escape-hatch check | `verify.rs::aeneas_pipeline` | done, run: `ukanren::spec::append` and `ukanren::solution::append` arrive as foreign, non-opaque items; Aeneas names them `KUser.ukanren.spec.append`, `KUser.ukanren.solution.append` |
| `Deps/<dep>/` materials and the seed renaming; the "verified as shipped" check | `verify.rs::write_dep_materials`, `rename_dep_proofs`, `dep_verified` | done; the predicted code names (`<NS>.<dep>.<module>.<f>`) match what Aeneas produced |
| Guide §3b: the two roads | `cargo-djinn/src/guide.rs::deps_section` | done |

Still to do:

1. A dependency's *ambient* functions and the Rust paths of its types are
   not yet passed to Charon as `--start-from` (they are reached through the
   dependency's own functions when those are called; a dependency type that
   only B's relations mention is not).
2. `#[implements(dep::f)]` on a solution function (optional sugar).
3. An end-to-end PASS: `cargo djinn implement` on `example-user` has not been
   run (it costs an agent run); everything up to the proofs is exercised.
