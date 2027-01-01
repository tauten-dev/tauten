//! The library kernel of w05:200-204, against the page's `Kernel` trait and vocabulary, with the wrong versions that
//! the pages name.

use std::process::ExitCode;
use tauten::cap::{self, fs::{Answer, Request}, publish::Publish};
use tauten::named_only::EntryName;
use tauten::{Action, Input, Kernel, Slot};

pub fn name(s: &str) -> EntryName { EntryName::try_new(s.into()).expect("a fixed name") }

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Do { Write, SyncData, Rename, SyncEntries }
use Do::*;

pub const PAGE: u8 = 0;
pub const NO_DATA_SYNC: u8 = 1;
pub const NO_ENTRY_SYNC: u8 = 2;
pub const RENAME_FIRST: u8 = 3;
pub const SYNC_ENTRIES_FIRST: u8 = 4;
pub const fn order(version: u8) -> &'static [Do] {
    match version {
        PAGE => &[Write, SyncData, Rename, SyncEntries],
        NO_DATA_SYNC => &[Write, Rename, SyncEntries],
        NO_ENTRY_SYNC => &[Write, SyncData, Rename],
        RENAME_FIRST => &[Write, Rename, SyncData, SyncEntries],
        _ => &[SyncEntries, Write, SyncData, Rename, SyncEntries],
    }
}

/// The position in the order, and what is being published. `ended` repeats what `Action::Exit` carries, because an
/// `ExitCode` cannot be hashed, and an explorer keeps what it has seen in a set.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub struct State { pub job: Option<Job>, pub at: u8, pub ended: Option<bool> }
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Job(pub Publish);

pub struct Publisher<const V: u8>;
impl<const V: u8> Kernel for Publisher<V> {
    type State = State;
    type Command = Publish;
    type Event = ();
    fn init() -> State { State::default() }
    fn step(s: &State, input: Input<Self>) -> (State, Action) {
        let (job, at) = match (input, &s.job) {
            (Input::Start(publish), _) => (Job(publish), 0),
            (Input::Answer(cap::Answer::Fs(Answer::Done)), Some(job)) => (job.clone(), s.at + 1),
            (Input::Answer(_), Some(job)) => return (State { job: Some(job.clone()), at: s.at, ended: Some(false) }, Action::Exit(ExitCode::FAILURE)),
            _ => return (s.clone(), Action::Wait),
        };
        let (dir, tmp): (Slot, _) = (job.0.dir, name("tmp"));
        let request = match order(V).get(at as usize) {
            None => return (State { job: Some(job), at, ended: Some(true) }, Action::Exit(ExitCode::SUCCESS)),
            Some(Write) => Request::Write { dir, name: tmp, bytes: job.0.bytes.clone() },
            Some(SyncData) if V == RENAME_FIRST => Request::SyncData { dir, name: job.0.name.clone() },
            Some(SyncData) => Request::SyncData { dir, name: tmp },
            Some(Rename) => Request::Rename { dir, from: tmp, to: job.0.name.clone() },
            Some(SyncEntries) => Request::SyncEntries { dir },
        };
        (State { job: Some(job), at, ended: None }, Action::Do(cap::Request::Fs(request)))
    }
}
