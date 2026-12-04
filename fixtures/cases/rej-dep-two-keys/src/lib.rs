//! TAU-T003 (#115): a kernel crate that declares both keys has no readable list.
#![no_std]

/// Identity.
#[must_use]
pub const fn id(x: u8) -> u8 {
    x
}
