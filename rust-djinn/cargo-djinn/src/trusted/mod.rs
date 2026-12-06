//! The trusted part of `cargo djinn` (Lean backend): what a `PASS` rests on
//! besides the `djinn_syntax::trusted` modules, Charon, Aeneas and Lean.
//!
//! - `models`: the Lean models of standard-library items Aeneas has no model
//!   of (`String`, `HashMap`, `memchr`, bit counts, `sort`), and the writing of
//!   the ghost vocabulary's models (`djinn_syntax::ghost_models`) and of the
//!   tables' models into `Code/FunsExternal.lean` / `Code/TypesExternal.lean`
//!   against the signatures Aeneas printed (`cover`).
//!
//! In `verify.rs`, trusted for the verdict (everything else there is logging,
//! reports, jails and the agent loop):
//! - `aeneas_pipeline`: what Charon starts from (`--start-from`: the `fn`
//!   stubs, the ambient functions, the user types, the leaves) and keeps opaque
//!   (`--opaque`: the tables, the ghost modules), the refusal of literals
//!   Aeneas cannot print (`unprintable_literals`, `check_code_literals`), the
//!   `translation.json` check that no local function is opaque (escape
//!   hatches), and the externals' coverage (`external_patterns`, `cover`);
//! - `leaves_available` / `types_available`: when `Code/` must be regenerated
//!   before `Spec.lean` may refer to it;
//! - `verify_inner`: the `lake build` of the proofs and statements, the two
//!   audit phases (`Audit.lean`, from `djinn_syntax::emit`) and the reading of
//!   their verdicts (`audit_records`), and the evidence fingerprint
//!   `report.toml` carries for the build gate (`djinn_syntax::project`).

pub mod models;
