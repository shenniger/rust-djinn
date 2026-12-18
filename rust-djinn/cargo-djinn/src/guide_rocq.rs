//! GUIDE.md for the Rocq backend: what the implementer writes and how it is checked.

use crate::config::Config;
use djinn_syntax::lower::Lowered;
use djinn_syntax::Kind;

pub fn guide(cfg: &Config, lowered: &[Lowered]) -> String {
    let ns = &cfg.ns;
    let sol = cfg.sol_rel();
    let proofs = cfg.proof_main_rel();
    let helpers = cfg.proof_helpers_rel();
    let project = cfg.rel(&cfg.rocq_proofs());
    let funcs: Vec<&str> = lowered.iter().filter(|d| d.kind == Kind::Func).map(|d| d.name.as_str()).collect();
    format!(
        r#"# GUIDE — implementing and proving `{krate}` (Rocq backend)

The specification is in the crate's `djinn!` blocks. You write two things:

1. **The implementation**, in safe Rust, under `{sol}/`: one `pub fn` per
   specified `fn` ({funcs}), with the same signature.
2. **The proofs**, in Rocq, in `{proofs}` (and any helper files under
   `{helpers}/`).

`cargo djinn verify --backend rocq` checks everything, from scratch: Charon and
Aeneas (`-backend coq`) translate the Rust into a Rocq model (`Code_Funs.v`),
the trusted files are regenerated, and every file is compiled with `rocq
compile`; then `Audit.v` and `rocqchk` check what the proofs assume.

## The files in `{project}/`

| file | who | what |
|---|---|---|
| `Primitives.v` | djinn (trusted) | Aeneas's machine integers, slices, arrays, `Vec`, as djinn ships them |
| `Vocab.v` | djinn (trusted) | the specification vocabulary (`djinn_at`, `djinn_count`, …) and bridging lemmas |
| `Code_Types.v`, `Code_Funs.v` | Aeneas | the model of your Rust: `spec_<f>` delegates to `solution_<f>` |
| `Spec.v` | djinn (trusted) | `<f>_pre` and `<f>_spec`: the specification in Rocq |
| `Statements.v` | djinn (trusted) | every obligation, as a `Definition … : Prop` |
| `Obligations.v` | djinn (trusted) | pins `Proofs.X` to the type `Statements.X` |
| `Proofs.v`, `Proofs/` | **you** | one `Theorem X : {ns}.Statements.X.` per obligation |

## The obligations

- `f_unambiguous`: two outputs satisfying `f_spec` are equal.
- `f_wf`: every partial operation of the specification is in its domain.
- `f_ens_<i>`: an `ensures` clause follows from the relation.
- `f_impl_correct`: on the precondition, the model returns `Ok` and the result
  satisfies `f_spec`. A function with a loop or recursion takes **fuel**
  (`djinn_fuel : nat`): give enough of it (`exists (S (length l))`, say) and
  prove the loop with an invariant over the fuel.
- `f_exists`: derived from `impl_correct` by djinn; nothing to do.
- `l_holds`: a `lemma l` holds (`l_spec`), proved from the relations alone; a
  `fn` or `rel` named in it means its relation, never the implementation.

## How to prove

- Machine integers are `scalar`s; `to_Z` gives their value. `scalar_ext` turns
  `to_Z a = to_Z b` into `a = b`; `to_Z_bounds` gives the bounds.
- `zify_cmp` rewrites the boolean comparisons Aeneas uses (`x s< y`) in the
  hypotheses into `Z` comparisons for `lia`; `djinn_decide_spec` turns a
  `djinn_decide P = true` into `P`.
- `scalar_add_ok` (and `_sub_ok`, `_mul_ok`, `usize_add_ok`) say when an
  operation succeeds and what it returns.
- Unfold the model with `unfold spec_f, solution_f` and case on its tests with
  `destruct (x s< y) eqn:E`.

## What is not allowed

In your files: `Axiom`, `Parameter`, `Admitted` (allowed while you work, but
an admitted obligation fails the verify), `Declare ML Module`, `Load`, the
checker flags (`Unset Guard Checking`, `#[bypass_check]`, `Typing Flags`), and
file names that shadow djinn's (`Spec.v`, `Vocab.v`, …). The only axioms a
proof may rest on are classical logic (`classic`), the choice behind
`djinn_decide` (`constructive_indefinite_description`), functional
extensionality and proof irrelevance.
"#,
        krate = cfg.crate_name,
        funcs = if funcs.is_empty() { "none".to_string() } else { funcs.iter().map(|f| format!("`{f}`")).collect::<Vec<_>>().join(", ") },
    )
}
