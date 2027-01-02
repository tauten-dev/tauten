//! The publishing kernel, the kernel as it was first designed, and the wrong versions of both.

use crate::model::{Answer, DST, Request, TMP};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Do { Write, WriteNew, SyncData, Rename, SyncEntries }
use Do::*;

/// A version: its requests in order, and what it does with a taken name and with the last answer.
#[derive(Debug, Clone, Copy)]
pub struct Version { pub order: &'static [Do], pub synced: &'static str, pub removes_leftover: bool, pub reads_last_answer: bool, pub works: bool, pub says_done: bool }
const fn version(order: &'static [Do]) -> Version { Version { order, synced: TMP, removes_leftover: true, reads_last_answer: true, works: true, says_done: true } }

// The first design: the temporary file is opened by name.
pub const PAGE: Version = version(&[Write, SyncData, Rename, SyncEntries]);
pub const NO_DATA_SYNC: Version = version(&[Write, Rename, SyncEntries]);
pub const NO_ENTRY_SYNC: Version = version(&[Write, SyncData, Rename]);
pub const RENAME_FIRST: Version = Version { synced: DST, ..version(&[Write, Rename, SyncData, SyncEntries]) };
pub const SYNC_ENTRIES_FIRST: Version = version(&[SyncEntries, Write, SyncData, Rename, SyncEntries]);

/// The kernel: the temporary file is created exclusively.
pub const PUBLISHER: Version = version(&[WriteNew, SyncData, Rename, SyncEntries]);
/// Its mutants, each with the claims that have to reject it.
pub const MUTANTS: [(&str, Version, &[&str]); 10] = [
    ("opens tmp by name", PAGE, &["P1", "P2", "P3"]),
    ("no creation", version(&[SyncData, Rename, SyncEntries]), &["P1", "P2", "P3", "P4"]),
    ("no sync of the data", version(&[WriteNew, Rename, SyncEntries]), &["P1", "P2", "P3", "P4"]),
    ("no rename", version(&[WriteNew, SyncData, SyncEntries]), &["P3", "P4"]),
    ("no sync of the entries", version(&[WriteNew, SyncData, Rename]), &["P3", "P4"]),
    ("done before the answer", Version { reads_last_answer: false, ..PUBLISHER }, &["P3"]),
    ("rename before the sync", Version { synced: DST, ..version(&[WriteNew, Rename, SyncData, SyncEntries]) }, &["P1", "P2", "P3"]),
    ("no removal of a leftover", Version { removes_leftover: false, ..PUBLISHER }, &["P4"]),
    ("does nothing", Version { works: false, ..PUBLISHER }, &["P4"]),
    ("says it failed", Version { says_done: false, ..PUBLISHER }, &["P4"]),
];

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Input { Start(Vec<u8>), Answer(Answer) }
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Action { Do(Request), Exit(bool) }

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default)]
pub enum Leftover { #[default] NotMet, Removing, Removed }
/// What is being published, the position in the order, and whether the name of the temporary file was taken.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Default)]
pub struct State { pub job: Option<Vec<u8>>, pub at: u8, pub leftover: Leftover, pub ended: Option<bool> }

pub fn step(v: &Version, s: State, input: Input) -> (State, Action) {
    let end = |s: State, ok| (State { ended: Some(ok), ..s }, Action::Exit(ok && v.says_done));
    let s = match (input, s) {
        (Input::Start(value), _) => State { job: Some(value), ..State::default() },
        (Input::Answer(Answer::Done), s) if s.leftover == Leftover::Removing => State { leftover: Leftover::Removed, ..s },
        (Input::Answer(Answer::Done), s) => State { at: s.at + 1, ..s },
        (Input::Answer(Answer::Exists), s) if v.removes_leftover && s.leftover == Leftover::NotMet =>
            return (State { leftover: Leftover::Removing, ..s }, Action::Do(Request::Remove { name: TMP })),
        (Input::Answer(_), s) if !v.reads_last_answer && s.at as usize + 1 == v.order.len() => return end(s, true),
        (Input::Answer(_), s) => return end(s, false),
    };
    if !v.works { return end(s, false) }
    let bytes = s.job.clone().unwrap_or_default();
    let request = match v.order.get(s.at as usize) {
        None => return end(s, true),
        Some(Write) => Request::Write { name: TMP, bytes },
        Some(WriteNew) => Request::WriteNew { name: TMP, bytes },
        Some(SyncData) => Request::SyncData { name: v.synced },
        Some(Rename) => Request::Rename { from: TMP, to: DST },
        Some(SyncEntries) => Request::SyncEntries,
    };
    (s, Action::Do(request))
}
