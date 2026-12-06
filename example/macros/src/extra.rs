//! A module without a `djinn!` block of its own: the declaration below is
//! macro output only. `cargo djinn` finds it in the crate's expansion, and
//! so does a crate that depends on this one (`example/macros-user`).

crate::clamp_for!(clamp_i16, i16);
