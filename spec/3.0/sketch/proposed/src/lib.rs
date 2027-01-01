//! The first probe of what the draft lacked: the smallest additions under which a skeleton could be written to its end.
//! The design took its place, `tauten::design`; `sketch-cargo-tauten` alone still stands on the probe. Each item names the
//! stops of `stops/stops.toml` that it removes.
//!
//! [`testing`] is for the design: a world in memory.

use std::collections::VecDeque;
use tauten::Refused;

pub mod mem;
pub mod real;
pub mod testing;

/// B-04. A slot that the product names; `tauten::Slot` has the one name of page 05.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Slot(pub &'static str);

/// B-06. A path of several entries below a slot. The pages have one entry of one directory.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[tauten::refined(|p: &String| p == "." || p.split('/').all(|e| !e.is_empty() && e != "." && e != ".."))]
pub struct RelPath(String);

impl RelPath {
    pub fn root() -> RelPath { RelPath(".".into()) }
    /// B-10. A name fixed in the source. `lit` cannot be generated for text, so this panics on a bad literal, and the
    /// claim "returns" is then owed for every use.
    pub fn fixed(p: &'static str) -> RelPath { RelPath::try_new(p.into()).expect("a fixed path") }
    pub fn child(&self, entry: &str) -> Result<RelPath, Refused> {
        RelPath::try_new(if self.0 == "." { entry.into() } else { format!("{}/{entry}", self.0) })
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Text(pub String);
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Bytes(pub Vec<u8>);

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum EntryKind { File, Dir, Other }
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Entry { pub path: RelPath, pub kind: EntryKind }
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Entries(pub Vec<Entry>);

/// B-13.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum FsError { NotFound, Exists, Denied, Other }

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Stream { Out, Err }
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Signal { Interrupt, Terminate, Kill }
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Child(pub u32);
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Ticks(pub u32);
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Size { pub columns: u16, pub rows: u16 }

/// One primitive each, so that a kill falls between any two.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Request {
    Read { dir: Slot, path: RelPath },                       // B-06
    List { dir: Slot, path: RelPath },                       // B-06, B-07
    Write { dir: Slot, path: RelPath, bytes: Bytes },        // B-06
    Append { dir: Slot, path: RelPath, bytes: Bytes },       // I-07
    CreateDir { dir: Slot, path: RelPath },                  // T-01
    Publish { dir: Slot, path: RelPath, bytes: Bytes },      // a library kernel, as on page 03
    Print { to: Stream, text: Text },                        // B-02
    Run { program: Slot, args: Args },                       // T-02: to its end, output taken
    Random,                                                  // T-03
    EnterRaw, LeaveRaw, Draw(Text),                          // I-01
    TickEvery(Ticks),                                        // I-04
    Spawn { program: Slot, args: Args },                     // I-05: its end is an event
    SendSignal { child: Child, signal: Signal },             // I-05
}
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Args(pub Vec<Text>);

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Answer {
    Done,
    Bytes(Bytes),
    Entries(Entries),
    Random([u8; 16]),
    Ran { code: Option<u8>, out: Bytes },
    Spawned(Child),
    Size(Size),
    Failed(FsError),
}

/// I-02. Events are tauten's, since tauten's loop has to make them.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Event { Key(Key), Resized(Size), Tick, Signalled(Signal), ChildEnded { child: Child, code: Option<u8> } }
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Key { Char(char), Enter, Up, Down, Escape }

/// B-08. An `ExitCode` has no hash and no number in it that can be read.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Status(pub u8);

/// VARIANT 1, the pure phase before `step`.
pub trait Product {
    type State: Clone + std::fmt::Debug;
    type Command: Clone + std::fmt::Debug;
    /// Arguments to a command and the capabilities it needs, or an output and an end without any capability.
    fn configure(args: &RawArgs, env: &RawEnv) -> Result<Plan<Self::Command>, Early>;
    fn init() -> Self::State;
    fn step(state: &Self::State, input: Input<Self::Command>) -> (Self::State, Action);
}
pub struct RawArgs(pub Vec<Text>);
pub struct RawEnv(pub Vec<(Text, Text)>);
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Plan<C> { pub command: C, pub grants: Grants }
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Grants(pub Vec<(Slot, Root)>);
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Root {
    ReadDir(Text),
    WriteDir(Text),
    /// T-04. Nearest directory above the working directory that has this entry. `configure` is pure and cannot look.
    ReadDirAbove { marker: Text },
    /// T-04. A directory below another slot's root, made when absent.
    WriteDirBelow { slot: Slot, path: RelPath },
    Program(Text),
    Terminal,
    Entropy,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Early { pub to: Stream, pub text: Text, pub status: Status }

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Input<C> { Start(C), Answer(Answer), Event(Event) }
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Action { Do(Request), Wait, Exit(Status) }

/// What the loop needs of a world: answers, and events when the kernel waits.
pub trait Interpreter {
    fn grant(&mut self, grants: &Grants) -> Result<(), Text>;
    fn perform(&mut self, request: Request) -> Answer;
    /// `None`: nothing will ever arrive.
    fn wait(&mut self) -> Option<Event>;
}

/// The loop. `None` is a kernel that waits for what never comes.
pub fn run<P: Product>(args: &RawArgs, env: &RawEnv, world: &mut impl Interpreter) -> Option<Status> {
    let plan = match P::configure(args, env) {
        Ok(plan) => plan,
        Err(early) => {
            world.perform(Request::Print { to: early.to, text: early.text });
            return Some(early.status);
        }
    };
    if let Err(why) = world.grant(&plan.grants) {
        world.perform(Request::Print { to: Stream::Err, text: why });
        return Some(Status(2));
    }
    let (mut state, mut queue) = (P::init(), VecDeque::from([Input::Start(plan.command)]));
    loop {
        let input = match queue.pop_front() {
            Some(input) => input,
            None => Input::Event(world.wait()?),
        };
        let (next, action) = P::step(&state, input);
        state = next;
        match action {
            Action::Do(request) => queue.push_front(Input::Answer(world.perform(request))),
            Action::Wait => {}
            Action::Exit(status) => return Some(status),
        }
    }
}
