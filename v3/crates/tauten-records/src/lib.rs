//! The written form of a record and of a result: JSON with a schema number, as #536 recommends for step 1. It is apart from
//! `tauten-verdict`, which has the types and no written form, because the translator to Lean does not read this code.
//!
//! A value has one written form, and nothing else is read: another schema, a field that is not known here or is there twice, a space or a
//! byte too many, a hash in capitals, a set that does not rise, a coverage of nothing. What is read is no more than a [`Found`], which
//! [`verdict`](tauten_verdict::verdict::verdict()) holds against its plan, or an [`Outcome`], which is a report: no
//! [`Green`](tauten_verdict::verdict::Green) can be read from a file.
//!
//! The baseline of the ratchet is stored as the history of its merges, without its id: [`read_baseline`] takes the id from the caller, who
//! has to keep it apart from the file. An acknowledgement is read for a count at hand, and is the one of a loss in it, or none.
//!
//! Names are hashes here as they are in the judge. Whoever makes a name keeps its text.
#![forbid(unsafe_code)]
mod history;
mod wire;
use tauten_ratchet::{Baseline, Count, Read};
use tauten_verdict::hashes::{Hash256, Name};
use tauten_verdict::verdict::{Found, Header, Reason, Verdict};

/// Of every file. A change of one form is another number.
pub const SCHEMA: u32 = 1;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Unreadable {
    /// Not JSON, or not with these fields.
    Form(String),
    /// Written by a tool with another schema.
    Schema(u32),
    /// No hash, no set, or no coverage.
    Value(&'static str),
    /// It can be read, and is not what this crate writes for what it says.
    NotAsWritten,
}

/// What a result file says of a run.
#[derive(Clone, PartialEq, Eq)]
pub struct Outcome {
    pub run: [u8; 16],
    pub tree: Hash256,
    /// The reasons for red. None: the run was green.
    pub red: Option<Vec<Reason>>,
    /// The functions that owe nothing.
    pub unchecked: Vec<Name>,
}
impl Outcome {
    /// Nothing for a green of another run or another tree than the header names.
    pub fn of(header: &Header, verdict: &Verdict, unchecked: &[Name]) -> Option<Outcome> {
        let red = match verdict {
            Verdict::Green(g) if g.run() != header.run || g.tree() != header.tree => return None,
            Verdict::Green(_) => None,
            Verdict::Red(reasons) => Some(reasons.clone()),
        };
        Some(Outcome { run: header.run.bytes(), tree: header.tree, red, unchecked: unchecked.to_vec() })
    }
}

pub fn write_record(found: &Found) -> Vec<u8> { wire::write(&wire::RecordFile::from(found)) }
pub fn read_record(bytes: &[u8]) -> Result<Found, Unreadable> { as_written(bytes, wire::read::<wire::RecordFile>(bytes)?.found()?, write_record) }
pub fn write_result(outcome: &Outcome) -> Vec<u8> { wire::write(&wire::ResultFile::from(outcome)) }
pub fn read_result(bytes: &[u8]) -> Result<Outcome, Unreadable> { as_written(bytes, wire::read::<wire::ResultFile>(bytes)?.outcome()?, write_result) }

pub fn write_baseline(baseline: &Baseline) -> Vec<u8> { wire::write(&history::BaselineFile::from(baseline)) }
/// `id`: the one that the baseline had when it was written. A file with another history, a later one or an earlier one, is refused.
pub fn read_baseline(bytes: &[u8], id: Hash256) -> Result<Baseline, Unreadable> {
    let history = wire::read::<history::BaselineFile>(bytes)?.history()?;
    as_written(bytes, Baseline::restored(history, id).ok_or(Unreadable::Value("a history that is not the one of this id"))?, write_baseline)
}
pub fn write_acknowledgement(read: &Read) -> Vec<u8> { wire::write(&history::AcknowledgementFile::from(read.of())) }
/// The acknowledgement in this file, if it is of something that `count` names. There is no other way to get one from a file.
pub fn read_acknowledgement(bytes: &[u8], count: &Count) -> Option<Read> {
    count.unread().iter().map(|loss| loss.acknowledge()).find(|read| write_acknowledgement(read) == bytes)
}

fn as_written<T>(bytes: &[u8], value: T, write: fn(&T) -> Vec<u8>) -> Result<T, Unreadable> {
    if write(&value) == bytes { Ok(value) } else { Err(Unreadable::NotAsWritten) }
}
