//! A kernel crate proved by its project's own gate (#118).
#![no_std]

/// The sum of the halves of the first two values, or 0 when there are fewer
/// than two. Proved total by one theorem, which covers every arithmetic and
/// indexing site in the body.
#[must_use]
pub fn half_pair(values: &[u32]) -> u32 {
    if values.len() < 2 {
        return 0;
    }
    let a = values[0] / 2;
    let b = values[1] / 2;
    a + b
}

/// Not claimed: its finding stays an error.
#[must_use]
pub fn triple(a: u32) -> u32 {
    a * 3
}
