//! The same tool against the pages' interfaces alone. It compiles; the comments say where it had to stop.
use crate::types::{Keys, RawFile};
use crate::decide;
use std::process::ExitCode;
use tauten::cap::{self, Ambient, fs::{Answer, Request}};
use tauten::named_only::EntryName;
use tauten::{Action, Caps, Input, Kernel, Slot};

/// Page 05's `main`, letter for letter but for the kernel's name.
/// STOP B-01: `batch --help` opens a directory called `--help` and fails; no product code has run.
/// STOP B-05: a second capability of another type does not fit into the table.
pub fn main() -> ExitCode {
    let caps = Caps::new([(Slot::Store, cap::WriteDir::open_ambient(Ambient::Arg(1)))]);
    tauten::run::<Batch>(caps)
}

pub struct Batch;
/// STOP B-03: nothing makes one of these out of the arguments.
pub enum Command { Check }
pub enum State {
    Ready,
    ReadingPolicy,
    Listing(Keys),
    /// STOP B-06: here the names of the entries of one directory are known, without their kinds, and nothing can
    /// open one that is a directory. STOP B-02: nothing can be said to the user.
    Stuck,
}
impl Kernel for Batch {
    type State = State;
    type Command = Command;
    type Event = ();
    fn init() -> State { State::Ready }
    fn step(s: &State, input: Input<Self>) -> (State, Action) {
        let dir = Slot::Store;
        match (s, input) {
            // STOP B-10: a name fixed in the source goes through a constructor that can refuse.
            (State::Ready, Input::Start(Command::Check)) => match EntryName::try_new("policy.txt".into()) {
                Ok(name) => (State::ReadingPolicy, Action::Do(cap::Request::Fs(Request::Read { dir, name }))),
                Err(_) => (State::Stuck, Action::Exit(ExitCode::FAILURE)),
            },
            (State::ReadingPolicy, Input::Answer(cap::Answer::Fs(Answer::Bytes(b)))) => match decide::parse_policy(&RawFile(b.0)) {
                Ok(keys) => (State::Listing(keys), Action::Do(cap::Request::Fs(Request::List { dir }))),
                Err(_) => (State::Stuck, Action::Exit(ExitCode::FAILURE)),
            },
            _ => (State::Stuck, Action::Exit(ExitCode::FAILURE)),
        }
    }
}
