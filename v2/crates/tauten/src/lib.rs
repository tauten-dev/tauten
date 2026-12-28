//! Clean v2 runtime library for tauten.
//!
//! Replaces the old universal `Authority::acquire()` god-object with narrow,
//! resource-scoped capabilities (`cap`) minted once at `#[tauten::startup]`
//! (`#214`). `2.0-M3` extends this crate with Sovel-DSL refinements (`#215`)
//! and Lean-proved origin primitives (`#216`).

pub mod cap;
