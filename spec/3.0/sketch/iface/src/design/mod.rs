//! What a product is written against. A product is a [`Kernel`]: pure functions from values to values. It names its
//! roots, its requests and its waits; the loop of this library performs them.
//!
//! | File | Holds |
//! |---|---|
//! | [`data`] | what a state, a command and an event are made of |
//! | [`path`] | a path below a root, and literals over text |
//! | [`request`] | the vocabulary: requests, answers, raw events, waits |
//! | [`program`] | the kernel's trait, the start of a program, its end, the loop |
//! | [`opening`], [`publication`] | the two library kernels that turn one wish into several requests |
//! | [`pool`] | a pool and its issuer |
//! | [`explore`] | tauten's one explorer, and what an invariant may read |
//! | [`verdict`], [`engine`] | claims, jobs, records, the verdict; an engine's adapter |
//! | [`host`] | the real side; nothing in it can be reached from a product |
pub mod data;
pub mod engine;
pub mod explore;
mod host;
pub mod opening;
pub mod path;
pub mod pool;
pub mod program;
pub mod publication;
pub mod request;
pub mod verdict;

pub use crate::{Refused, text};
pub use data::{Data, Explorer, Never};
pub use explore::{Config, History, Pending};
pub use path::RelPath;
pub use pool::{Handle, Issuer, Pool};
pub use program::{Action, End, Exit, Failure, From, Input, Invocation, Kernel, Open, Owes, Pass, Plan, Rights, Root, RunId, Start, Status, World, drive, run};
pub use publication::Publish;
pub use request::{Answer, Child, Ended, Entry, EntryKind, Error, Key, Kind, Order, RawEvent, Request, Signal, Size, Slot, Stream, Ticks, Wait};
/// The derive, beside the trait of the same name.
pub use tauten_iface_macros::Data;

/// The whole `main` of a product. No product code runs in it.
#[macro_export]
macro_rules! main {
    ($kernel:ty) => { fn main() -> ::std::process::ExitCode { $crate::design::run::<$kernel>() } };
}
