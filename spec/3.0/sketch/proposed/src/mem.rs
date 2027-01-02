//! An in-memory world that answers the proposed requests; for tests of the skeletons.
use crate::*;
use std::collections::{BTreeMap, BTreeSet};

type Program = Box<dyn FnMut(&Args, &mut BTreeMap<String, Vec<u8>>) -> (Option<u8>, Vec<u8>)>;

/// Files are keyed `slot/path`.
#[derive(Default)]
pub struct Mem {
    pub files: BTreeMap<String, Vec<u8>>,
    pub dirs: BTreeSet<String>,
    pub programs: BTreeMap<&'static str, Program>,
    pub out: String,
    pub err: String,
    pub events: VecDeque<Event>,
    pub raw: bool,
    pub drawn: Vec<String>,
    pub signals: Vec<(Child, Signal)>,
    pub log: Vec<Request>,
    pub random: u8,
}

fn key(dir: Slot, path: &RelPath) -> String {
    if path.get() == "." { dir.0.into() } else { format!("{}/{}", dir.0, path.get()) }
}

impl Interpreter for Mem {
    fn grant(&mut self, _: &Grants) -> Result<(), Text> { Ok(()) }
    fn perform(&mut self, request: Request) -> Answer {
        self.log.push(request.clone());
        match request {
            Request::Read { dir, path } => match self.files.get(&key(dir, &path)) {
                Some(b) => Answer::Bytes(Bytes(b.clone())),
                None => Answer::Failed(FsError::NotFound),
            },
            Request::List { dir, path } => {
                let prefix = format!("{}/", key(dir, &path));
                let mut entries = BTreeMap::new();
                for f in self.files.keys().chain(self.dirs.iter()) {
                    if let Some(rest) = f.strip_prefix(&prefix) {
                        let (name, kind) = match rest.split_once('/') {
                            Some((d, _)) => (d, EntryKind::Dir),
                            None if self.dirs.contains(f) => (rest, EntryKind::Dir),
                            None => (rest, EntryKind::File),
                        };
                        entries.insert(path.child(name).unwrap(), kind);
                    }
                }
                if entries.is_empty() && !self.dirs.contains(prefix.trim_end_matches('/')) {
                    return Answer::Failed(FsError::NotFound);
                }
                Answer::Entries(Entries(entries.into_iter().map(|(path, kind)| Entry { path, kind }).collect()))
            }
            Request::Write { dir, path, bytes } | Request::Publish { dir, path, bytes } => {
                self.files.insert(key(dir, &path), bytes.0);
                Answer::Done
            }
            Request::Append { dir, path, bytes } => {
                self.files.entry(key(dir, &path)).or_default().extend(bytes.0);
                Answer::Done
            }
            Request::CreateDir { dir, path } => {
                if self.dirs.insert(key(dir, &path)) { Answer::Done } else { Answer::Failed(FsError::Exists) }
            }
            Request::Print { to: Stream::Out, text } => { self.out += &text.0; Answer::Done }
            Request::Print { to: Stream::Err, text } => { self.err += &text.0; Answer::Done }
            Request::Run { program, args } => match self.programs.get_mut(program.0) {
                Some(p) => { let (code, out) = p(&args, &mut self.files); Answer::Ran { code, out: Bytes(out) } }
                None => Answer::Failed(FsError::NotFound),
            },
            Request::Random => { self.random += 1; Answer::Random([self.random; 16]) }
            Request::EnterRaw => { self.raw = true; Answer::Size(Size { columns: 80, rows: 24 }) }
            Request::LeaveRaw => { self.raw = false; Answer::Done }
            Request::Draw(text) => { self.drawn.push(text.0); Answer::Done }
            Request::TickEvery(_) => Answer::Done,
            Request::Spawn { .. } => Answer::Spawned(Child(1)),
            Request::SendSignal { child, signal } => { self.signals.push((child, signal)); Answer::Done }
        }
    }
    fn wait(&mut self) -> Option<Event> { self.events.pop_front() }
}
