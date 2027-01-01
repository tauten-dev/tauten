//! A world in memory for `tauten::design`, for tests only. In the design it is the crate `tauten-testing`, which no unit
//! of a product but a test may depend on. It keeps what a reader sees, and nothing of what a power loss could take away.
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use tauten::design::{opening::{self, Got, Place}, publication, *};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Sent { Asked(Request), Opened(opening::Step), Published(publication::Step) }

/// Files and directories are keyed by the path they would have on a system.
#[derive(Debug, Clone, Default)]
pub struct Memory {
    pub files: BTreeMap<String, Vec<u8>>,
    pub dirs: BTreeSet<String>,
    /// The working directory and those above it, the nearest first.
    pub here: Vec<String>,
    /// What the run has opened.
    pub open: BTreeMap<Slot, (String, Rights)>,
    pub out: String,
    pub err: String,
    pub events: VecDeque<RawEvent>,
    pub raw: bool,
    pub drawn: Vec<String>,
    pub orders: Vec<(Child, Order)>,
    pub log: Vec<Sent>,
    /// The request with this number, from 0, fails so. A failed write has made a part of the file.
    pub fails: Option<(usize, Error)>,
    /// The process is killed in place of the request with this number.
    pub killed_at: Option<usize>,
}
/// What `drive` unwinds with when the process is killed.
pub struct Killed;

/// Runs a program to its end, or to where it is killed.
pub fn run<K: Kernel>(args: &[&str], world: &mut Memory) -> Option<u8> {
    let inv = Invocation { args: args.iter().map(|a| (*a).into()).collect(), ..Invocation::default() };
    let ended = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| drive::<K>(&inv, world).number()));
    match ended {
        Ok(status) => Some(status),
        Err(why) if why.is::<Killed>() => None,
        Err(why) => std::panic::resume_unwind(why),
    }
}

impl Memory {
    pub fn with(dirs: &[&str], files: &[(&str, &str)]) -> Memory {
        Memory {
            files: files.iter().map(|(p, t)| ((*p).into(), (*t).into())).collect(),
            dirs: dirs.iter().map(|d| (*d).into()).collect(),
            ..Memory::default()
        }
    }
    /// The next process over the same files.
    pub fn again(&self) -> Memory { Memory { files: self.files.clone(), dirs: self.dirs.clone(), here: self.here.clone(), ..Memory::default() } }
    /// The primitives that publication sent.
    pub fn published(&self) -> Vec<&publication::Step> { self.log.iter().filter_map(|s| if let Sent::Published(s) = s { Some(s) } else { None }).collect() }

    fn sent(&mut self, what: Sent) -> Result<(), Error> {
        let n = self.log.len();
        if self.killed_at == Some(n) { std::panic::resume_unwind(Box::new(Killed)) }
        self.log.push(what);
        match self.fails { Some((at, error)) if at == n => Err(error), _ => Ok(()) }
    }
    fn at(&self, dir: Slot, path: &RelPath, change: bool) -> Result<String, Error> {
        let (root, rights) = self.open.get(&dir).ok_or(Error::NotOpen)?;
        if change && *rights == Rights::Read { return Err(Error::Denied) }
        Ok(if path.get() == "." { root.clone() } else { format!("{root}/{}", path.get()) })
    }
    fn taken(&self, at: &str) -> bool { self.files.contains_key(at) || self.dirs.contains(at) }
    fn room(&self, at: &str) -> Result<(), Error> {
        if at.rsplit_once('/').is_some_and(|(dir, _)| !self.dirs.contains(dir)) { Err(Error::NotFound) } else { Ok(()) }
    }
    fn answer(&mut self, request: &Request) -> Result<Answer, Error> {
        Ok(match request {
            Request::Read { dir, path } => Answer::Bytes(self.files.get(&self.at(*dir, path, false)?).ok_or(Error::NotFound)?.clone()),
            Request::List { dir, path } => {
                let at = self.at(*dir, path, false)?;
                if !self.dirs.contains(&at) { return Err(Error::NotFound) }
                let inside = |p: &String| p.strip_prefix(&format!("{at}/")).filter(|r| !r.contains('/')).map(str::to_owned);
                let of = |names: Vec<String>, kind| names.into_iter().map(move |n| (n, kind));
                let all = of(self.files.keys().filter_map(inside).collect(), EntryKind::File).chain(of(self.dirs.iter().filter_map(inside).collect(), EntryKind::Dir));
                Answer::Entries(all.collect::<BTreeMap<_, _>>().into_iter().map(|(n, kind)| Entry { path: path.child(&n).unwrap(), kind }).collect())
            }
            Request::Append { dir, path, bytes } => {
                let at = self.at(*dir, path, true)?;
                self.room(&at)?;
                self.files.entry(at).or_default().extend(bytes);
                Answer::Done
            }
            Request::Remove { dir, path } => { let at = self.at(*dir, path, true)?; self.files.remove(&at).ok_or(Error::NotFound)?; Answer::Done }
            Request::RemoveDir { dir, path } => {
                let at = self.at(*dir, path, true)?;
                if self.files.keys().chain(&self.dirs).any(|p| p.starts_with(&format!("{at}/"))) { return Err(Error::NotEmpty) }
                if self.dirs.remove(&at) { Answer::Done } else { return Err(Error::NotFound) }
            }
            Request::OpenBelow { slot, dir, path } => {
                let at = self.at(*dir, path, false)?;
                if self.open.contains_key(slot) { return Err(Error::Exists) }
                if !self.dirs.contains(&at) { return Err(Error::NotADirectory) }
                let rights = self.open[dir].1;
                self.open.insert(*slot, (at, rights));
                Answer::Done
            }
            Request::Print { to: Stream::Out, text } => { self.out += text; Answer::Done }
            Request::Print { to: Stream::Err, text } => { self.err += text; Answer::Done }
            Request::EnterRaw => { self.raw = true; Answer::Raw(Size { columns: 80, rows: 24 }) }
            Request::LeaveRaw => { self.raw = false; Answer::Done }
            Request::Draw(text) => { self.drawn.push(text.clone()); Answer::Done }
            Request::Spawn { .. } => Answer::Started(Child(1)),
            Request::Send { child, order } => { self.orders.push((*child, *order)); Answer::Done }
            Request::TickEvery(_) => Answer::Done,
            Request::Now => Answer::Time(0),
            Request::Random => Answer::Random([self.log.len() as u8; 16]),
            Request::Publish(_) | Request::CreateDir { .. } => unreachable!("the loop sends its primitives"),
        })
    }
}

impl World for Memory {
    fn ask(&mut self, request: &Request) -> Answer {
        self.sent(Sent::Asked(request.clone())).and_then(|()| self.answer(request)).unwrap_or_else(Answer::Failed)
    }
    fn publish(&mut self, step: &publication::Step) -> Result<(), Error> {
        use publication::Step::*;
        let fate = self.sent(Sent::Published(step.clone()));
        match step {
            WriteNew { dir, path, bytes } => {
                let at = self.at(*dir, path, true)?;
                self.room(&at)?;
                if self.taken(&at) { return Err(Error::Exists) }
                let n = if fate.is_ok() { bytes.len() } else { bytes.len() / 2 };
                self.files.insert(at, bytes[..n].to_vec());
                fate
            }
            SyncData { dir, path } => { fate?; if self.files.contains_key(&self.at(*dir, path, false)?) { Ok(()) } else { Err(Error::NotFound) } }
            SyncEntries { dir, path } => { fate?; if self.dirs.contains(&self.at(*dir, path, false)?) { Ok(()) } else { Err(Error::NotFound) } }
            Rename { dir, from, to } => {
                fate?;
                let (from, to) = (self.at(*dir, from, true)?, self.at(*dir, to, true)?);
                if self.dirs.contains(&to) { return Err(Error::IsADirectory) }
                let bytes = self.files.remove(&from).ok_or(Error::NotFound)?;
                self.files.insert(to, bytes);
                Ok(())
            }
            MakeDir { dir, path } => {
                fate?;
                let at = self.at(*dir, path, true)?;
                self.room(&at)?;
                if self.taken(&at) { return Err(Error::Exists) }
                self.dirs.insert(at);
                Ok(())
            }
        }
    }
    fn open(&mut self, step: &opening::Step) -> Got {
        if let Err(error) = self.sent(Sent::Opened(step.clone())) { return Got::Failed(error) }
        match step {
            opening::Step::Look { up, marker } => match self.here.get(*up as usize) {
                None => Got::NothingAbove,
                Some(dir) if self.taken(&format!("{dir}/{marker}")) => Got::Done,
                Some(_) => Got::No,
            },
            opening::Step::Dir { slot, at, rights } => {
                let path = match at { Place::Named(path) => path.clone(), Place::Above(up) => self.here[*up as usize].clone() };
                if !self.dirs.contains(&path) { return Got::Failed(Error::NotFound) }
                self.open.insert(*slot, (path, *rights));
                Got::Done
            }
            opening::Step::Program { .. } | opening::Step::Terminal => Got::Done,
        }
    }
    /// The first event that the wait takes; the others stay, in order. When none is left, the deadline comes.
    fn next(&mut self, wait: &Wait) -> Option<RawEvent> {
        match self.events.iter().position(|e| wait.takes(e)) {
            Some(at) => self.events.remove(at),
            None => wait.deadline().map(|_| RawEvent::Deadline),
        }
    }
}
