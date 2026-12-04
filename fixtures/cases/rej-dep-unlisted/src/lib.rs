//! TAU-T003 (#115): a core crate depends on a package its allowed-deps does not list.

/// Identity.
#[must_use]
pub const fn id(x: u8) -> u8 {
    x
}
