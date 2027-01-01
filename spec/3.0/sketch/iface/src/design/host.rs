//! The real side. The module is private and `run` alone makes a [`Host`], so a product cannot reach any of this.
//! Files, output, the clock and random bytes only: the sketch has no terminal and starts no program, and answers such a
//! request with `NotHere`.
use super::opening::{self, Got, Place};
use super::{Answer, Entry, EntryKind, Error, RawEvent, RelPath, Request, Rights, Slot, Stream, Wait, World, publication};
use std::{collections::BTreeMap, fs, io, io::Write, path::{Path, PathBuf}};

#[derive(Default)]
pub struct Host { open: BTreeMap<Slot, (PathBuf, Rights)> }

fn error(e: &io::Error) -> Error {
    use io::ErrorKind::*;
    match e.kind() {
        NotFound => Error::NotFound,
        AlreadyExists => Error::Exists,
        PermissionDenied | ReadOnlyFilesystem => Error::Denied,
        NotADirectory => Error::NotADirectory,
        IsADirectory => Error::IsADirectory,
        DirectoryNotEmpty => Error::NotEmpty,
        StorageFull | QuotaExceeded => Error::NoSpace,
        BrokenPipe => Error::Closed,
        _ => Error::Other,
    }
}
fn answer<T>(got: io::Result<T>, then: impl FnOnce(T) -> Answer) -> Answer { got.map_or_else(|e| Answer::Failed(error(&e)), then) }
fn print(mut to: impl Write, text: &str) -> io::Result<()> { to.write_all(text.as_bytes())?; to.flush() }

impl Host {
    fn at(&self, dir: Slot, path: &RelPath) -> Result<PathBuf, Error> { Ok(self.open.get(&dir).ok_or(Error::NotOpen)?.0.join(path.get())) }
    /// The same, for a change.
    fn to(&self, dir: Slot, path: &RelPath) -> Result<PathBuf, Error> {
        match self.open.get(&dir) { Some((_, Rights::Read)) => Err(Error::Denied), _ => self.at(dir, path) }
    }
    fn files(&mut self, request: &Request) -> Result<Answer, Error> {
        let done = |got: io::Result<()>| answer(got, |()| Answer::Done);
        Ok(match request {
            Request::Read { dir, path } => answer(fs::read(self.at(*dir, path)?), Answer::Bytes),
            Request::List { dir, path } => answer(list(&self.at(*dir, path)?, path), Answer::Entries),
            Request::Append { dir, path, bytes } => {
                done(fs::OpenOptions::new().append(true).create(true).open(self.to(*dir, path)?).and_then(|mut f| f.write_all(bytes)))
            }
            Request::Remove { dir, path } => done(fs::remove_file(self.to(*dir, path)?)),
            Request::RemoveDir { dir, path } => done(fs::remove_dir(self.to(*dir, path)?)),
            Request::OpenBelow { slot, dir, path } => {
                let at = self.at(*dir, path)?;
                if self.open.contains_key(slot) { return Err(Error::Exists) }
                if !at.is_dir() { return Err(Error::NotADirectory) }
                let rights = self.open[dir].1;
                self.open.insert(*slot, (at, rights));
                Answer::Done
            }
            _ => Answer::Failed(Error::NotHere),
        })
    }
}
fn list(at: &Path, path: &RelPath) -> io::Result<Vec<Entry>> {
    let mut all = vec![];
    for entry in fs::read_dir(at)? {
        let entry = entry?;
        let kind = entry.file_type()?;
        let kind = if kind.is_symlink() { EntryKind::Link } else if kind.is_dir() { EntryKind::Dir } else if kind.is_file() { EntryKind::File } else { EntryKind::Other };
        // A name that is no text cannot be asked for, so the listing fails and does not hide it.
        let name = entry.file_name().into_string().map_err(|_| io::Error::other("a name that is not text"))?;
        all.push(Entry { path: path.child(&name).map_err(|_| io::Error::other("a name that is no path"))?, kind });
    }
    all.sort_by(|a, b| a.path.cmp(&b.path));
    Ok(all)
}

impl World for Host {
    fn ask(&mut self, request: &Request) -> Answer {
        match request {
            Request::Print { to: Stream::Out, text } => answer(print(io::stdout(), text), |()| Answer::Done),
            Request::Print { to: Stream::Err, text } => answer(print(io::stderr(), text), |()| Answer::Done),
            Request::Random => {
                let mut bytes = [0; 16];
                answer(fs::File::open("/dev/urandom").and_then(|mut f| io::Read::read_exact(&mut f, &mut bytes)), |()| Answer::Random(bytes))
            }
            Request::Now => std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map_or(Answer::Failed(Error::Other), |t| Answer::Time(t.as_secs())),
            other => self.files(other).unwrap_or_else(Answer::Failed),
        }
    }
    fn publish(&mut self, step: &publication::Step) -> Result<(), Error> {
        use publication::Step::*;
        let sync = |at: PathBuf| fs::File::open(at).and_then(|f| f.sync_all());
        match step {
            WriteNew { dir, path, bytes } => fs::OpenOptions::new().write(true).create_new(true).open(self.to(*dir, path)?).and_then(|mut f| f.write_all(bytes)),
            SyncData { dir, path } | SyncEntries { dir, path } => sync(self.at(*dir, path)?),
            Rename { dir, from, to } => fs::rename(self.to(*dir, from)?, self.to(*dir, to)?),
            MakeDir { dir, path } => fs::create_dir(self.to(*dir, path)?),
        }.map_err(|e| error(&e))
    }
    fn open(&mut self, step: &opening::Step) -> Got {
        let above = |up: u32| std::env::current_dir().map(|here| here.ancestors().nth(up as usize).map(Path::to_path_buf));
        match step {
            opening::Step::Look { up, marker } => match above(*up) {
                Err(e) => Got::Failed(error(&e)),
                Ok(None) => Got::NothingAbove,
                Ok(Some(dir)) => match fs::symlink_metadata(dir.join(marker)) {
                    Ok(_) => Got::Done,
                    Err(e) if e.kind() == io::ErrorKind::NotFound => Got::No,
                    Err(e) => Got::Failed(error(&e)),
                },
            },
            opening::Step::Dir { slot, at, rights } => {
                let path = match at {
                    Place::Named(path) => PathBuf::from(path),
                    Place::Above(up) => match above(*up) { Ok(Some(dir)) => dir, _ => return Got::Failed(Error::NotFound) },
                };
                match fs::metadata(&path) {
                    Ok(m) if m.is_dir() => { self.open.insert(*slot, (path, *rights)); Got::Done }
                    Ok(_) => Got::Failed(Error::NotADirectory),
                    Err(e) => Got::Failed(error(&e)),
                }
            }
            opening::Step::Program { .. } | opening::Step::Terminal => Got::Failed(Error::NotHere),
        }
    }
    fn next(&mut self, _: &Wait) -> Option<RawEvent> { None }
}
