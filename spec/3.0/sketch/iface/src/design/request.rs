//! The vocabulary. A kernel returns a request and gets an answer; it waits and gets an event. Which model each request
//! has is in `spec/3.0/world/requests.tsv`.
use super::{RelPath, publication::Publish};
use std::collections::BTreeSet;
use tauten_iface_macros::Data;

/// The product's name for one of its roots, or for a directory it opened below one.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Data)]
pub struct Slot(pub &'static str);

/// Each is answered before the kernel takes its next step, and none can take for ever: what has no bound is a start,
/// answered at once, and an event that may never come.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Data)]
pub enum Request {
    Read { dir: Slot, path: RelPath },
    List { dir: Slot, path: RelPath },
    /// The file as a whole, durable once answered `Done`: `publication`, four requests. There is no request that
    /// writes a destination in place.
    Publish(Publish),
    /// Durable once answered, and also when the answer is `Exists`: `publication`, two requests.
    CreateDir { dir: Slot, path: RelPath },
    /// Adds to a file, which it makes if there is none. Visible to others once answered, and not durable.
    Append { dir: Slot, path: RelPath, bytes: Vec<u8> },
    /// Not durable.
    Remove { dir: Slot, path: RelPath },
    /// An empty directory only. Not durable.
    RemoveDir { dir: Slot, path: RelPath },
    /// A new root inside one that is open, with the same rights.
    OpenBelow { slot: Slot, dir: Slot, path: RelPath },
    Print { to: Stream, text: String },
    EnterRaw,
    LeaveRaw,
    Draw(String),
    /// Answered at once; its end is [`RawEvent::ChildEnded`].
    Spawn { program: Slot, args: Vec<String> },
    Send { child: Child, order: Order },
    /// Answered at once; each tick is an event.
    TickEvery(Ticks),
    Now,
    Random,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Data)]
pub enum Answer {
    Done,
    Bytes(Vec<u8>),
    Entries(Vec<Entry>),
    /// The terminal is in raw mode and has this size.
    Raw(Size),
    Started(Child),
    /// Seconds since 1970, by a clock that anyone may set.
    Time(u64),
    Random([u8; 16]),
    /// Any request can fail, a composite one too. After a failed `Publish` the destination may hold either value.
    Failed(Error),
}

/// The closed list of what can be told apart.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Data)]
pub enum Error { NotFound, Exists, Denied, NotADirectory, IsADirectory, NotEmpty, NoSpace, Closed, NotOpen, NotHere, Other }

#[derive(Debug, Clone, PartialEq, Eq, Hash, Data)]
pub struct Entry { pub path: RelPath, pub kind: EntryKind }
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Data)]
pub enum EntryKind { File, Dir, Link, Other }
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Data)]
pub enum Stream { Out, Err }
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Data)]
pub struct Child(pub u32);
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Data)]
pub struct Ticks(pub u32);
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Data)]
pub struct Size { pub columns: u16, pub rows: u16 }
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Data)]
pub enum Key { Char(char), Enter, Up, Down, Escape }
/// The signals a program can catch. The one it cannot is no event: after it the terminal stays as it was.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Data)]
pub enum Signal { Interrupt, Terminate, HangUp }
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Data)]
pub enum Order { Signal(Signal), Kill }
#[derive(Debug, Clone, PartialEq, Eq, Hash, Data)]
pub struct Ended { pub code: Option<u8>, pub out: Vec<u8> }

/// What the loop itself produces. `Kernel::decode` turns it into the product's event, or drops it.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Data)]
pub enum RawEvent { Key(Key), Resized(Size), Tick, Signalled(Signal), ChildEnded { child: Child, ended: Ended }, Deadline }
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Data)]
pub enum Kind { Key, Resized, Tick, Signalled, ChildEnded }

/// A wait names the events that end it. One that leaves out the user's input has a deadline, by construction.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Data)]
pub struct Wait { events: BTreeSet<Kind>, deadline: Option<Ticks> }
impl Wait {
    pub fn for_user(also: &[Kind]) -> Wait { Wait { events: also.iter().copied().chain([Kind::Key]).collect(), deadline: None } }
    pub fn until(deadline: Ticks, events: &[Kind]) -> Wait { Wait { events: events.iter().copied().collect(), deadline: Some(deadline) } }
    pub fn deadline(&self) -> Option<Ticks> { self.deadline }
    pub fn takes(&self, event: &RawEvent) -> bool {
        let kind = match event {
            RawEvent::Key(_) => Kind::Key,
            RawEvent::Resized(_) => Kind::Resized,
            RawEvent::Tick => Kind::Tick,
            RawEvent::Signalled(_) => Kind::Signalled,
            RawEvent::ChildEnded { .. } => Kind::ChildEnded,
            RawEvent::Deadline => return self.deadline.is_some(),
        };
        self.events.contains(&kind)
    }
}
