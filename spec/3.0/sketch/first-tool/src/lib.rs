//! The first form of tauten's own program, as pages 11 and 13 described it, on the first probe's interfaces. It is kept
//! because it is the evidence of the stops T-01 to T-10; the program is now `../cargo-tauten`. It has a `main`, and the
//! run plan as a kernel that asks for each engine to be started, takes the records and calls the verdict function.
//! Formats are toys; the order is not.
//!
//! * [`strict`]: against the pages' interfaces only, as far as that goes.
//! * [`kernel`] with [`types`] and [`verdict`]: to the end, with the proposed additions.
//! * [`tiers`]: variant 2, what `stated` means at the first tier.
pub mod kernel;
pub mod strict;
pub mod tiers;
pub mod types;
pub mod verdict;
