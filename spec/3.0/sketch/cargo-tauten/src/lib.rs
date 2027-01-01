//! tauten's own program as pages 11 and 13 describe it: a `main`, and the run plan as a kernel that asks for each
//! engine to be started, takes the records and calls the verdict function. Formats are toys; the order is not.
//!
//! * [`strict`]: against the pages' interfaces only, as far as that goes.
//! * [`kernel`] with [`types`] and [`verdict`]: to the end, with the proposed additions.
//! * [`tiers`]: variant 2, what `stated` means at the first tier.
pub mod kernel;
pub mod strict;
pub mod tiers;
pub mod types;
pub mod verdict;
