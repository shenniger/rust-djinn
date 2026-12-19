//! The Djinn driver (Lean/Aeneas, Verus and Rocq/Aeneas backends) as a library: used by the `cargo-djinn` binary
//! and by `rust-djinn-lsp`.

pub mod agent;
pub mod bench;
pub mod config;
pub mod expand;
pub mod funsplit;
pub mod guide;
pub mod guide_rocq;
pub mod guide_verus;
pub mod held;
pub mod jail;
pub mod layout;
pub mod leancheck;
pub mod mcp;
pub mod models;
pub mod ideator;
pub mod optimize;
pub mod postmortem;
pub mod sandbox;
pub mod smoke;
pub mod stats;
pub mod status;
pub mod toolbox;
pub mod verify;
pub mod mirror_rocq;
pub mod verify_rocq;
pub mod verify_verus;
