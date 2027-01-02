//! What is allowed in a kernel, asked of the facts of one unit. Pure: no input and no output, and no clock.
//!
//! - **Rule B**: a function of a kernel has no effect, by itself or through anything that it leads to.
//! - **Rule C**: it uses functions of the library, constructs and types that are on the lists, and its signature holds data only.
//!
//! - **What is owed** ([`duties`]): a function that another crate can come to and whose answer holds a choice owes a law, or a waiver.
//! - **What is judged** ([`not_a_leaf`], [`not_judged`]): a build in which a kernel depends on nothing but the standard library and other
//!   kernels, and in which an overflow panics.
//!
//! What is on no list is refused, and so is every place where the compiler had no answer. The lists are the files in `lists/`; each
//! line of a function or a type names one definition (#554). The page is docs/architecture/3.0/02-effects.md.
#![forbid(unsafe_code)]

mod build;
mod graph;
mod judge;
mod lists;
mod owed;

pub use build::{not_a_leaf, not_judged};
pub use judge::{At, Below, Cause, Effect, Flag, Judged, Loose, Outcome, Reason, Rule, Unit, judge};
pub use lists::{BUILT_IN, ListError, Lists, Sources};
pub use owed::{About, Duties, Fault, Law, Led, Need, Owes, Shape, Spot, State, Taken, Waiver, duties, unused};

use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;
use tauten_facts::FactError;

/// The judgement about the unit whose facts these bytes are. Facts of another format are an error, and nothing in them is read.
pub fn check(bytes: &[u8], lists: &Lists) -> Result<Outcome, FactError> { Ok(judge(&tauten_facts::read(bytes)?, lists)) }

/// What is said of everything that a product marked.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Answer {
    /// Each marked package has a function, and everything in each of its units is accepted.
    Accepted,
    Refused,
    /// Nothing is refused, and of these packages no function was judged; or no package is marked at all.
    NothingJudged(Vec<String>),
}

pub fn answer(marked: &BTreeSet<String>, units: &[Unit]) -> Answer {
    if units.iter().any(Unit::refused) {
        return Answer::Refused;
    }
    let judged = |package: &&String| units.iter().any(|u| u.package == **package && !u.functions.is_empty());
    let without: Vec<String> = marked.iter().filter(|p| !judged(p)).cloned().collect();
    if marked.is_empty() || !without.is_empty() { Answer::NothingJudged(without) } else { Answer::Accepted }
}
