//! The adapter of the verifier (docs/architecture/3.0/04-laws.md, part "Engines"). Pure: [`source`] makes the input of the verifier
//! from the laws and the source, [`report`] reads what it wrote, and [`conclude`] makes the records, the plan and what is owed for
//! the judge. `cargo-tauten` starts the program and touches the files. This crate never says green: [`tauten_verdict`] does.
//!
//! **How plain Rust reaches the verifier.** It reads a copy of the source, in which tauten has added text on the lines that are
//! there, so each line in its report is a line in the source:
//!
//! - a law is claimed to answer `true` on every input, and a second copy of it to answer `false` on every input. The second has to
//!   fail: if both are shown, the lines that the verifier takes on trust contradict each other, and nothing is shown;
//! - a function that a law leads to has to answer as its twin, which is its own body read as a specification. One whose body is none
//!   has a `verus_spec` in the source, below `cfg_attr(verus_keep_ghost, ..)`, which the verifier has to show of the body;
//! - a function that no law leads to is not handed over, and one that the verifier cannot read is given to it without its body. So
//!   neither can sink the law of another;
//! - in more copies the functions that laws are about have no body: nothing is known but that the same input gives the same answer,
//!   and leaves the same behind. Each law has to fail there. One that holds says nothing about its function. It also fails
//!   where the verifier cannot decide it, so a law that says nothing in a way too hard for the verifier is not found by this;
//! - for each law and each function that it is about, two statements with the ids of the claim: the law takes every input and
//!   answers `true`, and the function takes every input.
//!
//! **What counts.** Not the exit status and no total. For each claim, its ids, its law, and every function that the law leads to
//! have to be named by the report, each as shown. What is not named is not concluded, and then the judge says red. What is taken on
//! trust is held item by item against what the source declares.
//!
//! **One program.** The verifier has to see the program that is built, and [`same`] holds what the compiler makes of the one against
//! the other. No rule about the text of the source stands for that.
#![forbid(unsafe_code)]

pub mod conclude;
pub mod names;
pub mod report;
pub mod same;
pub mod source;
mod written;
