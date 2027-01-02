//! The library kernel that makes a change durable. A product asks once, with [`Request::Publish`] or
//! [`Request::CreateDir`]; this kernel turns the wish into primitives, one at a time. The primitives are its own: no
//! request of a product can name them.
use super::{Answer, Error, RelPath, Request, Slot};
use tauten_iface_macros::Data;

/// The value of the file `path`, as a whole.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Data)]
pub struct Publish { pub dir: Slot, pub path: RelPath, pub bytes: Vec<u8> }

#[derive(Debug, Clone, PartialEq, Eq, Hash, Data)]
pub enum Step {
    /// Makes a file that was not there and writes it. `Exists` when the name is taken, by a file of any kind, and then
    /// nothing was touched. So after `Done` the file is a new one: no name left by an earlier run, and no rename of it
    /// that is still pending, leads to it.
    WriteNew { dir: Slot, path: RelPath, bytes: Vec<u8> },
    SyncData { dir: Slot, path: RelPath },
    Rename { dir: Slot, from: RelPath, to: RelPath },
    MakeDir { dir: Slot, path: RelPath },
    /// The entries of one directory.
    SyncEntries { dir: Slot, path: RelPath },
}

/// Names tried before the answer is `Exists`. A name is taken by a file that a killed run left, or by another
/// publisher that is at work.
pub const NAMES: u32 = 1000;

#[derive(Debug, PartialEq, Eq, Hash, Data)]
enum At { Writing { name: u32 }, SyncingData { name: u32 }, Renaming, Making, SyncingEntries { then: Answer } }
#[derive(Debug, PartialEq, Eq, Hash, Data)]
pub struct Publication { dir: Slot, path: RelPath, bytes: Vec<u8>, at: At }
#[derive(Debug, PartialEq, Eq)]
pub enum Next { Do(Publication, Step), End(Answer) }

/// The first primitive of a composite request; any other request is given back.
pub fn start(request: Request) -> Result<(Publication, Step), Request> {
    match request {
        Request::Publish(Publish { dir, path, bytes }) => Ok(Publication { dir, path, bytes, at: At::Making }.write(0)),
        Request::CreateDir { dir, path } => {
            let step = Step::MakeDir { dir, path: path.clone() };
            Ok((Publication { dir, path, bytes: vec![], at: At::Making }, step))
        }
        other => Err(other),
    }
}

impl Publication {
    fn write(mut self, name: u32) -> (Publication, Step) {
        self.at = At::Writing { name };
        let step = Step::WriteNew { dir: self.dir, path: self.path.beside(name), bytes: self.bytes.clone() };
        (self, step)
    }
    fn sync_entries(mut self, then: Answer) -> Next {
        self.at = At::SyncingEntries { then };
        let step = Step::SyncEntries { dir: self.dir, path: self.path.parent() };
        Next::Do(self, step)
    }
    pub fn answer(mut self, got: Result<(), Error>) -> Next {
        let dir = self.dir;
        match (self.at, got) {
            (At::Writing { name }, Err(Error::Exists)) if name + 1 < NAMES => {
                self.at = At::Making;
                let (next, step) = self.write(name + 1);
                Next::Do(next, step)
            }
            (At::Writing { name }, Ok(())) => {
                self.at = At::SyncingData { name };
                let path = self.path.beside(name);
                Next::Do(self, Step::SyncData { dir, path })
            }
            (At::SyncingData { name }, Ok(())) => {
                self.at = At::Renaming;
                let (from, to) = (self.path.beside(name), self.path.clone());
                Next::Do(self, Step::Rename { dir, from, to })
            }
            (At::Renaming, Ok(())) => { self.at = At::Renaming; self.sync_entries(Answer::Done) }
            (At::Making, Ok(())) => { self.at = At::Making; self.sync_entries(Answer::Done) }
            // A directory that an earlier run made may not be durable yet.
            (At::Making, Err(Error::Exists)) => { self.at = At::Making; self.sync_entries(Answer::Failed(Error::Exists)) }
            (At::SyncingEntries { then }, Ok(())) => Next::End(then),
            (_, Err(error)) => Next::End(Answer::Failed(error)),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn page() -> Request { Request::Publish(Publish { dir: Slot("site"), path: RelPath::try_new("p/note").unwrap(), bytes: vec![1] }) }
    fn room() -> Request { Request::CreateDir { dir: Slot("site"), path: RelPath::try_new("p").unwrap() } }
    /// The steps' names, and the answer, when the world gives these.
    fn run(request: Request, mut got: impl FnMut(&Step) -> Result<(), Error>) -> (Vec<&'static str>, Answer) {
        let (mut job, mut step) = start(request).unwrap();
        let mut names = vec![];
        loop {
            names.push(match &step { Step::WriteNew { .. } => "write", Step::SyncData { .. } => "data", Step::Rename { .. } => "rename", Step::MakeDir { .. } => "make", Step::SyncEntries { .. } => "entries" });
            match job.answer(got(&step)) { Next::Do(j, s) => (job, step) = (j, s), Next::End(a) => return (names, a) }
        }
    }

    #[test]
    fn done_only_after_the_last_sync() {
        let all = ["write", "data", "rename", "entries"];
        assert_eq!(run(page(), |_| Ok(())), (all.to_vec(), Answer::Done));
        for n in 0..4 {
            let mut at = 0;
            let failed = run(page(), |_| { at += 1; if at == n + 1 { Err(Error::NoSpace) } else { Ok(()) } });
            assert_eq!(failed, (all[..=n].to_vec(), Answer::Failed(Error::NoSpace)));
        }
    }
    #[test]
    fn a_name_that_is_taken_is_left_alone() {
        let mut names = vec![];
        let (steps, answer) = run(page(), |s| match s { Step::WriteNew { path, .. } => { names.push(path.get().to_owned()); if names.len() < 3 { Err(Error::Exists) } else { Ok(()) } } _ => Ok(()) });
        assert_eq!((steps.len(), answer), (6, Answer::Done));
        assert_eq!(names, ["p/note.tauten-0", "p/note.tauten-1", "p/note.tauten-2"]);
        assert_eq!(run(page(), |_| Err(Error::Exists)), (vec!["write"; NAMES as usize], Answer::Failed(Error::Exists)));
    }
    /// A directory that is there may have been made by a run that was killed before its entry was durable.
    #[test]
    fn a_directory_is_durable_also_when_it_was_there() {
        assert_eq!(run(room(), |_| Ok(())), (vec!["make", "entries"], Answer::Done));
        assert_eq!(run(room(), |s| if matches!(s, Step::MakeDir { .. }) { Err(Error::Exists) } else { Ok(()) }), (vec!["make", "entries"], Answer::Failed(Error::Exists)));
        assert_eq!(run(room(), |_| Err(Error::Denied)), (vec!["make"], Answer::Failed(Error::Denied)));
    }
}
