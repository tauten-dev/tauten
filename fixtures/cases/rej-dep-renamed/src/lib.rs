//! TAU-T003 (#115): a renamed dependency is matched by its real package name, not its alias.

/// Identity.
#[must_use]
pub const fn id(x: u8) -> u8 {
    x
}
