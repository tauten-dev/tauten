//! Panicking index.
#![no_std]

/// First byte.
#[must_use]
pub fn first(v: &[u8]) -> u8 {
    v[0]
}
