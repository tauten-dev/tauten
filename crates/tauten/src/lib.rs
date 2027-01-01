//! Clean v2 runtime library for tauten (`2.0-M2` + `2.0-M3`).
//!
//! - [`cap`]: unforgeable narrow capabilities (`ReadDir`, `WriteDir`,
//!   `HttpEndpoint` with `RedirectPolicy` A54, `WallClock`, `MonotonicClock`,
//!   `Subprocess`, test-gated `testing` fakes A50) (`#214`).
//! - [`pool`]: Lean-proved generational [`pool::Pool<T>`] (`A05`/`A06`/`A07`) (`#216`).
//! - [`brand`]: zero-cost generative lifetime [`brand::Brand<'id>`] (`A03`/`A97`) (`#216`).
//! - [`stamped`]: revision-stamped cross-`.await` workflow evidence (`Marked` /
//!   `StateCell` / `Stamped`, replacing unsound `Evidence::redeem()`) (`#216`).
//! - [`refine`]: what a [`refined`] type may wrap.
//! - [`durable`]: minimal atomic single-file publish driver, world-logged
//!   [`durable::FakeFs`], and interior-mutable [`durable::SharedManualClock`] (`#13`).
//! - Proc-macros: [`refined`], [`requires`], [`ensures`], [`Marked`],
//!   [`startup`], [`must_finish`], [`non_suspendable`], [`persisted`], [`pure`] (`#215`).

#![forbid(unsafe_code)]

extern crate self as tauten;

pub mod brand;
pub mod cap;
#[cfg(all(unix, feature = "dir-fd"))]
mod dir_fd;
pub mod durable;
pub mod machine;
pub mod pool;
pub mod refine;
pub mod stamped;
pub mod testing;

pub use tauten_macros::{
    Conform, Marked, ensures, must_finish, non_suspendable, persisted, pure, refined, requires,
    startup,
};
