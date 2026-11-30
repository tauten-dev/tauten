//! Executable property-testing playground (experimental, unpublished).
//!
//! A scenario prepares a native environment, runs a real executable through
//! a sequence of operations, checks a stated law with an independent oracle
//! and reduces a failing case to a replayable record. This crate gathers
//! facts and never decides: every verdict (whether a campaign passed, whether
//! a shrink candidate is kept, whether the required set has a negative
//! control, whether a record is still about the current inputs, what may be
//! claimed) is a call into `tauten-check-kernel`.
//!
//! What is tested and not proved (listed in `proofs/TRUST.md`): Proptest's
//! generation and shrink trees; the generators and the oracle; turning a
//! process result into a [`Case`](tauten_check_kernel::campaign::Case);
//! the record's serialization; the digests; every OS interaction.
#![forbid(unsafe_code)]

pub mod engine;
pub mod env;
pub mod planted;
pub mod proc;
pub mod queue;
pub mod record;
pub mod ship;

/// Lowercase hexadecimal of `bytes`.
#[must_use]
pub fn hex(bytes: &[u8]) -> String {
    let mut out = String::new();
    for b in bytes {
        out.push(char::from_digit(u32::from(b >> 4), 16).unwrap_or('0'));
        out.push(char::from_digit(u32::from(b & 15), 16).unwrap_or('0'));
    }
    out
}

/// Bytes of the lowercase hexadecimal `text`, or `None` if it is malformed.
#[must_use]
pub fn unhex(text: &str) -> Option<Vec<u8>> {
    let digits: Vec<u32> = text
        .chars()
        .map(|c| c.to_digit(16))
        .collect::<Option<_>>()?;
    let mut out = Vec::new();
    for pair in digits.chunks(2) {
        let hi = pair.first()?;
        let lo = pair.get(1)?;
        out.push(u8::try_from(hi.checked_mul(16)?.checked_add(*lo)?).ok()?);
    }
    Some(out)
}

/// A 64-bit FNV-1a digest of `bytes`, as hexadecimal. Not collision
/// resistant: it identifies a target, adapter or case, it does not
/// authenticate one.
#[must_use]
pub fn digest(bytes: &[u8]) -> String {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for b in bytes {
        h ^= u64::from(*b);
        h = h.wrapping_mul(0x0100_0000_01b3);
    }
    format!("{h:016x}")
}
