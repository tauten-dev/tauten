//! The skeleton of tauten's own program, against `tauten::design`. A run goes from the files of a tree to a status:
//!
//! | File | Step | The definition that it follows |
//! |---|---|---|
//! | [`policy`] | the pins, and the table of tiers | `Judge.Tiers.defaultMin` |
//! | [`claims`] | what is owed, from the facts | `Judge.Tiers.owedAt` |
//! | [`key`] | the input of an engine, its key and its seed | `Judge.Key.Input` |
//! | [`plan`] | the jobs of a tier | `Judge.Tiers.planAt` |
//! | [`engines`] | an adapter: a directory from the input, a record from the answer | `Judge.Grant` |
//! | [`witness`] | how a counterexample is written down and read back | `Ledger.resolved` |
//! | [`ledger`] | what earlier runs did not see met | `Ledger.Book` |
//! | [`manifest`] | the manifest and the comparison with the base | `Ratchet.counted` |
//! | [`server`] | what the job of the server reads itself, and the count | `Ratchet.across` |
//! | [`ending`] | how the run ends | `Judge.finish` |
//! | [`files`] | the written forms | |
//! | [`kernel`] | the order of the effects | |
//!
//! The verdict itself is `tauten::design::verdict`. What stands in for a part that does not exist yet: the reader parses
//! text (`sketch-facts`), and the engines called verifier and proof kernel try every value of a small type ([`site`]).
pub mod claims;
pub mod ending;
pub mod engines;
pub mod files;
pub mod kernel;
pub mod key;
pub mod ledger;
pub mod manifest;
pub mod plan;
pub mod policy;
pub mod server;
pub mod site;
pub mod witness;
