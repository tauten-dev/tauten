//! The same requests on a real system, as far as the two batch skeletons need: files, output, programs, entropy.
use crate::*;
use std::{fs, io, io::Write, path::{Path, PathBuf}, process::Command};

#[derive(Default)]
pub struct Real { roots: Vec<(Slot, PathBuf)> }

fn err(e: &io::Error) -> Answer {
    Answer::Failed(match e.kind() {
        io::ErrorKind::NotFound => FsError::NotFound,
        io::ErrorKind::AlreadyExists => FsError::Exists,
        io::ErrorKind::PermissionDenied => FsError::Denied,
        _ => FsError::Other,
    })
}
fn done(r: io::Result<()>) -> Answer { r.map_or_else(|e| err(&e), |()| Answer::Done) }

/// The four steps of page 03's `Publish`.
pub fn publish(path: &Path, bytes: &[u8]) -> io::Result<()> {
    let dir = path.parent().unwrap_or(Path::new("."));
    let tmp = path.with_extension("tmp");
    let mut file = fs::File::create(&tmp)?;
    file.write_all(bytes)?;
    file.sync_all()?;
    fs::rename(&tmp, path)?;
    fs::File::open(dir)?.sync_all()
}

impl Real {
    fn root(&self, slot: Slot) -> PathBuf {
        self.roots.iter().find(|(s, _)| *s == slot).map(|(_, p)| p.clone()).unwrap_or_default()
    }
    fn at(&self, slot: Slot, path: &RelPath) -> PathBuf { self.root(slot).join(path.get()) }
}

impl Interpreter for Real {
    fn grant(&mut self, grants: &Grants) -> Result<(), Text> {
        for (slot, root) in &grants.0 {
            let path = match root {
                Root::ReadDir(p) | Root::WriteDir(p) => PathBuf::from(&p.0),
                Root::ReadDirAbove { marker } => {
                    let here = std::env::current_dir().map_err(|e| Text(e.to_string()))?;
                    match here.ancestors().find(|a| a.join(&marker.0).exists()) {
                        Some(found) => found.to_path_buf(),
                        None => return Err(Text(format!("no {} here or above\n", marker.0))),
                    }
                }
                Root::WriteDirBelow { slot, path } => {
                    let p = self.at(*slot, path);
                    fs::create_dir_all(&p).map_err(|e| Text(e.to_string()))?;
                    p
                }
                Root::Program(p) => { self.roots.push((*slot, PathBuf::from(&p.0))); continue }
                Root::Terminal | Root::Entropy => continue,
            };
            if !path.is_dir() {
                return Err(Text(format!("{}: not a directory\n", path.display())));
            }
            self.roots.push((*slot, path));
        }
        Ok(())
    }
    fn perform(&mut self, request: Request) -> Answer {
        match request {
            Request::Read { dir, path } => fs::read(self.at(dir, &path)).map_or_else(|e| err(&e), |b| Answer::Bytes(Bytes(b))),
            Request::List { dir, path } => match fs::read_dir(self.at(dir, &path)) {
                Ok(read) => {
                    let mut all: Vec<Entry> = read.flatten().filter_map(|e| {
                        let kind = e.file_type().ok()?;
                        let kind = if kind.is_dir() { EntryKind::Dir } else if kind.is_file() { EntryKind::File } else { EntryKind::Other };
                        Some(Entry { path: path.child(e.file_name().to_str()?).ok()?, kind })
                    }).collect();
                    all.sort_by(|a, b| a.path.cmp(&b.path));
                    Answer::Entries(Entries(all))
                }
                Err(e) => err(&e),
            },
            Request::Write { dir, path, bytes } => done(fs::write(self.at(dir, &path), bytes.0)),
            Request::Append { dir, path, bytes } => done(
                fs::OpenOptions::new().append(true).create(true).open(self.at(dir, &path)).and_then(|mut f| f.write_all(&bytes.0))),
            Request::CreateDir { dir, path } => done(fs::create_dir(self.at(dir, &path))),
            Request::Publish { dir, path, bytes } => done(publish(&self.at(dir, &path), &bytes.0)),
            Request::Print { to: Stream::Out, text } => done(io::stdout().write_all(text.0.as_bytes())),
            Request::Print { to: Stream::Err, text } => done(io::stderr().write_all(text.0.as_bytes())),
            Request::Run { program, args } => match Command::new(self.root(program)).args(args.0.iter().map(|a| &a.0)).output() {
                Ok(o) => Answer::Ran { code: o.status.code().map(|c| c as u8), out: Bytes(o.stdout) },
                Err(e) => err(&e),
            },
            Request::Random => {
                let mut bytes = [0; 16];
                let read = fs::File::open("/dev/urandom").and_then(|mut f| io::Read::read_exact(&mut f, &mut bytes));
                read.map_or_else(|e| err(&e), |()| Answer::Random(bytes))
            }
            // No terminal here: the interactive skeleton runs on `mem` only.
            Request::EnterRaw | Request::LeaveRaw | Request::Draw(_) | Request::TickEvery(_) | Request::Spawn { .. }
            | Request::SendSignal { .. } => Answer::Failed(FsError::Other),
        }
    }
    fn wait(&mut self) -> Option<Event> { None }
}
