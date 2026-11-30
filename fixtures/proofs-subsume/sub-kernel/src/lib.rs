//! Proof subsumption fixture: arithmetic and indexing in proved functions.
#![no_std]

/// The sum, or `u32::MAX` when it does not fit. Proved total: the guard
/// keeps both operations in range.
#[must_use]
pub fn add_capped(a: u32, b: u32) -> u32 {
    if a > u32::MAX - b { u32::MAX } else { a + b }
}

/// The first value, or 0 for an empty slice. Proved total.
#[must_use]
pub fn first_or_zero(values: &[u32]) -> u32 {
    if values.is_empty() { 0 } else { values[0] }
}

/// Doubles a value. Its theorem needs a hypothesis (`a <= 1000`), so it is
/// not total and its arithmetic finding stays an error.
#[must_use]
pub fn double(a: u32) -> u32 {
    a * 2
}

/// Not claimed at all: its finding stays an error.
#[must_use]
pub fn triple(a: u32) -> u32 {
    a * 3
}

/// The later of two counter readings. Correct only under a named
/// assumption about the counter (`FIXTURE.counter-monotone`), so its claim
/// is proved under that assumption, never proved outright.
#[must_use]
pub fn latest(stored: u32, seen: u32) -> u32 {
    if seen >= stored { seen } else { stored }
}

extern crate alloc;

/// Copies a slice into a new vector, one push at a time. The only thing
/// that can make it fail is the vector reaching `usize::MAX` elements, which
/// no slice Rust can hand it allows: proved total under `ALLOC.object-size`
/// (`SliceFits 4 values`), so its arithmetic and indexing findings are
/// subsumed under that assumption, never plainly.
#[must_use]
pub fn copy_all(values: &[u32]) -> alloc::vec::Vec<u32> {
    let mut out = alloc::vec::Vec::new();
    let mut i = 0;
    while i < values.len() {
        out.push(values[i]);
        i += 1;
    }
    out
}

/// Appends one more than a value. Its total theorem has one more hypothesis
/// than the allocation bound (`x < 100`, a caller bound), so the audit does
/// not accept it and the claim is `audit-failed`: the finding stays an error.
#[must_use]
pub fn bump_all(mut v: alloc::vec::Vec<u32>, x: u32) -> alloc::vec::Vec<u32> {
    v.push(x + 1);
    v
}

/// Appends a value. Its total theorem puts the allocation bound on a term
/// that is not an input (`v.deref`), so the audit does not accept it either.
#[must_use]
pub fn append_deref(mut v: alloc::vec::Vec<u32>, x: u32) -> alloc::vec::Vec<u32> {
    v.push(x);
    v
}
