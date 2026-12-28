//! Unchecked arithmetic.
#![no_std]

/// Next value.
#[must_use]
pub fn next(x: u8) -> u8 {
    x + 1
}
