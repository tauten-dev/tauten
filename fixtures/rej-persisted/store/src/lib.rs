//! A store record that outlives one run.

/// What kind of receipt it is.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    /// Written once.
    Once,
    /// Written many times.
    Many(u8),
}

/// A receipt as it is written to the store.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Receipt {
    /// The id.
    pub id: u64,
    /// The kind.
    pub kind: Kind,
    /// Added after the lock was written.
    pub note: u8,
}

/// The id of a receipt; a function body is not part of the shape.
#[must_use]
pub const fn id_of(receipt: &Receipt) -> u64 {
    receipt.id
}
