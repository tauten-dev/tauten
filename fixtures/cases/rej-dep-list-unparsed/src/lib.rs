//! TAU-T003 (#115): a list that is not a list of names is a finding, even with no dependency.

/// Identity.
#[must_use]
pub const fn id(x: u8) -> u8 {
    x
}
