//! The order of effects as a state machine (Rule I), with the proposed additions.
use crate::{decide, types::*};
use sketch_proposed::*;

pub const REPO: Slot = Slot("repo");
pub const POLICY: Slot = Slot("policy");

// region: configure
pub const HELP: &str = "usage: batch [--repo DIR] check [--policy FILE] [--quiet]\n";

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Check { pub policy: RelPath, pub quiet: bool }

fn usage(why: &str) -> Early { Early { to: Stream::Err, text: Text(format!("{why}\n{HELP}")), status: Status(2) } }

/// VARIANT 1. Pure, and before any capability exists.
pub fn configure(args: &RawArgs, _: &RawEnv) -> Result<Plan<Check>, Early> {
    let (mut repo, mut policy, mut quiet, mut verb) = (".".to_string(), None, false, false);
    let mut words = args.0.iter().map(|t| t.0.as_str());
    while let Some(word) = words.next() {
        match word {
            "--help" => return Err(Early { to: Stream::Out, text: Text(HELP.into()), status: Status(0) }),
            "--version" => return Err(Early { to: Stream::Out, text: Text("batch 0.0.0\n".into()), status: Status(0) }),
            "--repo" => repo = words.next().ok_or_else(|| usage("--repo needs a directory"))?.into(),
            "--policy" => policy = Some(words.next().ok_or_else(|| usage("--policy needs a file"))?),
            "--quiet" => quiet = true,
            "check" if !verb => verb = true,
            other => return Err(usage(&format!("unknown argument `{other}`"))),
        }
    }
    if !verb { return Err(usage("no command")) }
    // A file named by an argument is a directory to open and an entry in it.
    let (dir, file) = match policy {
        None => (repo.clone(), "policy.txt"),
        Some(p) => match p.rsplit_once('/') { Some(("", f)) => ("/".into(), f), Some((d, f)) => (d.into(), f), None => (".".into(), p) },
    };
    let policy = RelPath::try_new(file.into()).map_err(|_| usage("--policy needs a file"))?;
    let grants = Grants(vec![(REPO, Root::WriteDir(Text(repo))), (POLICY, Root::ReadDir(Text(dir)))]);
    Ok(Plan { command: Check { policy, quiet }, grants })
}
// end

// region: machine
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Phase {
    Ready,
    ReadingPolicy,
    Listing { keys: Keys, left: Paths, found: Paths },
    Judging { keys: Keys, reading: RelPath, left: Paths, rows: Rows },
    Publishing { rows: Rows },
    Printing { then: Ending },
    Complaining,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Ending { AllAccepted, SomeRefused }
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct State { pub quiet: bool, pub phase: Phase }

pub struct Batch;
impl Product for Batch {
    type State = State;
    type Command = Check;
    fn configure(args: &RawArgs, env: &RawEnv) -> Result<Plan<Check>, Early> { configure(args, env) }
    fn init() -> State { State { quiet: false, phase: Phase::Ready } }
    fn step(s: &State, input: Input<Check>) -> (State, Action) {
        let go = |phase, request| (State { quiet: s.quiet, phase }, Action::Do(request));
        let fail = |text: String| go(Phase::Complaining, Request::Print { to: Stream::Err, text: Text(text) });
        match (&s.phase, input) {
            (Phase::Ready, Input::Start(c)) => (
                State { quiet: c.quiet, phase: Phase::ReadingPolicy },
                Action::Do(Request::Read { dir: POLICY, path: c.policy }),
            ),
            (Phase::ReadingPolicy, Input::Answer(Answer::Bytes(b))) => match decide::parse_policy(&RawFile(b.0)) {
                Ok(keys) => list(s, keys, Paths(vec![RelPath::fixed("claims")]), Paths::default()),
                Err(e) => fail(decide::complaint(&e).0),
            },
            (Phase::ReadingPolicy, _) => fail("policy: cannot be read\n".into()),
            (Phase::Listing { keys, left, found }, Input::Answer(Answer::Entries(entries))) => {
                let (mut left, mut found) = (left.clone(), found.clone());
                for e in entries.0 {
                    match e.kind {
                        EntryKind::Dir => left.0.push(e.path),
                        EntryKind::File if e.path.get().ends_with(".claim") => found.0.push(e.path),
                        _ => {}
                    }
                }
                list(s, keys.clone(), left, found)
            }
            (Phase::Listing { .. }, _) => fail("claims: cannot be listed\n".into()),
            (Phase::Judging { keys, reading, left, rows }, Input::Answer(Answer::Bytes(b))) => {
                let mut rows = rows.clone();
                rows.0.push(Row { path: reading.clone(), outcome: decide::judge(keys, &RawFile(b.0)) });
                read(s, keys.clone(), left.clone(), rows)
            }
            (Phase::Judging { reading, .. }, _) => fail(format!("{}: cannot be read\n", reading.get())),
            (Phase::Publishing { rows }, Input::Answer(Answer::Done)) => {
                let then = if decide::all_accepted(rows) { Ending::AllAccepted } else { Ending::SomeRefused };
                if s.quiet { return end(s, then) }
                go(Phase::Printing { then }, Request::Print { to: Stream::Out, text: Text(decide::summary(rows).0) })
            }
            (Phase::Publishing { .. }, _) => fail("ledger.txt: cannot be written\n".into()),
            (Phase::Printing { then }, Input::Answer(Answer::Done)) => end(s, *then),
            (Phase::Printing { .. } | Phase::Complaining, _) => (s.clone(), Action::Exit(Status(2))),
            // Inputs that cannot come: no law of the vocabulary says so, so the kernel has to answer them.
            (Phase::Ready, _) => (s.clone(), Action::Wait),
        }
    }
}
fn end(s: &State, then: Ending) -> (State, Action) {
    (s.clone(), Action::Exit(Status(match then { Ending::AllAccepted => 0, Ending::SomeRefused => 1 })))
}
/// The next directory, or the first claim.
fn list(s: &State, keys: Keys, mut left: Paths, mut found: Paths) -> (State, Action) {
    match left.0.pop() {
        Some(dir) => (State { quiet: s.quiet, phase: Phase::Listing { keys, left, found } }, Action::Do(Request::List { dir: REPO, path: dir })),
        None => {
            found.0.sort_by(|a, b| b.cmp(a));
            read(s, keys, found, Rows::default())
        }
    }
}
/// The next claim, or the ledger.
fn read(s: &State, keys: Keys, mut left: Paths, rows: Rows) -> (State, Action) {
    match left.0.pop() {
        Some(path) => (
            State { quiet: s.quiet, phase: Phase::Judging { keys, reading: path.clone(), left, rows } },
            Action::Do(Request::Read { dir: REPO, path }),
        ),
        None => {
            let bytes = Bytes(decide::ledger(&rows).0.into_bytes());
            (State { quiet: s.quiet, phase: Phase::Publishing { rows } }, Action::Do(Request::Publish { dir: REPO, path: RelPath::fixed("ledger.txt"), bytes }))
        }
    }
}
// end
