//! A stand-in for `ureq`'s entry points; it does no I/O.
#![no_std]

/// A request that is never sent.
pub struct Request;

/// `ureq::get`.
#[must_use]
pub const fn get(_path: &str) -> Request {
    Request
}

/// An agent.
pub struct Agent;

impl Agent {
    /// `ureq::Agent::new_with_defaults`.
    #[must_use]
    pub const fn new_with_defaults() -> Self {
        Self
    }
}
