//! A batch tool of an ordinary kind: it reads a policy and a tree of signed claims, checks each signature, replaces a
//! ledger file atomically, prints a summary, and ends with a status.
//!
//! * [`strict`]: against the pages' interfaces only, as far as that goes.
//! * [`types`], [`decide`], [`kernel`]: under the design's rules with the proposed additions, to the end.
//! * [`direct`]: the same program as a person would write it without the rules.
pub mod decide;
pub mod direct;
pub mod kernel;
pub mod strict;
pub mod types;
