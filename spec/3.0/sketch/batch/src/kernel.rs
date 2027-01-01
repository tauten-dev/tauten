//! The start of the program and the order of its effects, against `tauten::design`.
use crate::{decide::{self, AllAccepted}, types::*};
use tauten::{design::*, text};

pub const REPO: Slot = Slot("repo");
pub const POLICY: Slot = Slot("policy");

// region: configure
pub const HELP: &str = "usage: batch [--repo DIR] check [--policy FILE] [--quiet]\n";
const ROOTS: &[Root] = &[
    Root::Dir { slot: REPO, from: From::Fixed("."), rights: Rights::Write },
    Root::Dir { slot: REPO, from: From::Argument, rights: Rights::Write },
    Root::Dir { slot: POLICY, from: From::BesideArgument, rights: Rights::Read },
];

/// The policy is a file of the repository, or one beside an argument.
#[derive(Debug, PartialEq, Eq, Hash, Data)]
pub struct Check { pub policy: (Slot, RelPath), pub quiet: bool }

fn usage(why: &str) -> Start<Check> { Start::End(End::Usage(format!("{why}\n{HELP}"))) }

pub fn start(inv: &Invocation) -> Start<Check> {
    let (mut repo, mut policy, mut quiet, mut verb) = (Open::root(0), None, false, false);
    let mut words = inv.args.iter().enumerate();
    while let Some((_, word)) = words.next() {
        match word.as_str() {
            "--help" => return Start::End(End::Told(HELP.into())),
            "--version" => return Start::End(End::Told("batch 0.0.0\n".into())),
            "--repo" => match words.next() { Some((n, _)) => repo = Open::argument(1, n), None => return usage("--repo needs a directory") },
            "--policy" => match words.next() { Some(file) => policy = Some(file), None => return usage("--policy needs a file") },
            "--quiet" => quiet = true,
            "check" if !verb => verb = true,
            other => return usage(&format!("unknown argument `{other}`")),
        }
    }
    if !verb { return usage("no command") }
    let Some((n, file)) = policy else {
        return Start::Run { command: Check { policy: (REPO, text!(RelPath, "policy.txt")), quiet }, plan: Plan(vec![repo]) };
    };
    match RelPath::try_new(file.rsplit_once('/').map_or(file.as_str(), |(_, name)| name)) {
        Ok(name) => Start::Run { command: Check { policy: (POLICY, name), quiet }, plan: Plan(vec![Open::argument(2, n), repo]) },
        Err(_) => usage("--policy needs a file"),
    }
}
// end

// region: machine
#[derive(Debug, PartialEq, Eq, Hash, Data)]
pub enum Phase {
    Ready,
    ReadingPolicy,
    Listing { keys: Keys, left: Vec<RelPath>, found: Vec<RelPath> },
    Judging { keys: Keys, reading: RelPath, left: Vec<RelPath>, rows: Vec<Row> },
    Publishing { rows: Vec<Row> },
    Ending(Exit<AllAccepted>),
}
#[derive(Debug, PartialEq, Eq, Hash, Data)]
pub struct State { pub quiet: bool, pub run: Option<RunId>, pub phase: Phase }
type Next = (State, Action<AllAccepted>);

pub struct Batch;
impl Kernel for Batch {
    type State = State;
    type Command = Check;
    type Event = Never;
    type Pass = AllAccepted;
    const ROOTS: &'static [Root] = ROOTS;
    const CHECKS: &'static [&'static str] = &["check"];
    fn start(inv: &Invocation) -> Start<Check> { start(inv) }
    fn decode(_: RawEvent) -> Option<Never> { None }
    fn init(_: &mut Issuer) -> State { State { quiet: false, run: None, phase: Phase::Ready } }
    fn step(s: State, input: Input<Check, Never>) -> Next {
        let (quiet, run) = (s.quiet, s.run);
        let go = |phase, request| (State { quiet, run, phase }, Action::Do(request));
        let fail = |text: String| go(Phase::Ending(Exit::Failed(Failure::ERROR)), Request::Print { to: Stream::Err, text });
        match (s.phase, input) {
            (Phase::Ready, Input::Start { command: Check { policy: (dir, path), quiet }, run }) => {
                (State { quiet, run: Some(run), phase: Phase::ReadingPolicy }, Action::Do(Request::Read { dir, path }))
            }
            (Phase::Ready, Input::Unopened { slot: REPO, .. }) => fail("repo: cannot be opened\n".into()),
            (Phase::ReadingPolicy, Input::Answer(Answer::Bytes(b))) => match decide::parse_policy(&b) {
                Ok(keys) => list(go, keys, vec![text!(RelPath, "claims")], vec![]),
                Err(e) => fail(decide::complaint(e)),
            },
            (Phase::Ready | Phase::ReadingPolicy, _) => fail("policy: cannot be read\n".into()),
            (Phase::Listing { keys, mut left, mut found }, Input::Answer(Answer::Entries(entries))) => {
                for e in entries {
                    match e.kind {
                        EntryKind::Dir => left.push(e.path),
                        EntryKind::File if e.path.get().ends_with(".claim") => found.push(e.path),
                        _ => {}
                    }
                }
                list(go, keys, left, found)
            }
            (Phase::Listing { .. }, _) => fail("claims: cannot be listed\n".into()),
            (Phase::Judging { keys, reading, left, mut rows }, Input::Answer(Answer::Bytes(b))) => {
                rows.push(Row { path: reading, outcome: decide::judge(&keys, &b) });
                read(go, keys, left, rows)
            }
            (Phase::Judging { reading, .. }, _) => fail(format!("{}: cannot be read\n", reading.get())),
            (Phase::Publishing { rows }, Input::Answer(Answer::Done)) => {
                let end = run.and_then(|run| decide::all_accepted(&rows, run)).map_or(Exit::Failed(Failure::NO), Exit::Passed);
                if quiet { return (State { quiet, run, phase: Phase::Ready }, Action::Exit(end)) }
                go(Phase::Ending(end), Request::Print { to: Stream::Out, text: decide::summary(&rows) })
            }
            (Phase::Publishing { .. }, _) => fail("ledger.txt: cannot be written\n".into()),
            (Phase::Ending(end), Input::Answer(Answer::Done)) => (State { quiet, run, phase: Phase::Ready }, Action::Exit(end)),
            (phase @ Phase::Ending(_), _) => (State { quiet, run, phase }, Action::Exit(Exit::Failed(Failure::ERROR))),
        }
    }
}
/// The next directory, or the first claim.
fn list(go: impl Fn(Phase, Request) -> Next, keys: Keys, mut left: Vec<RelPath>, mut found: Vec<RelPath>) -> Next {
    match left.pop() {
        Some(path) => go(Phase::Listing { keys, left, found }, Request::List { dir: REPO, path }),
        None => {
            found.sort_by(|a, b| b.cmp(a));
            read(go, keys, found, vec![])
        }
    }
}
/// The next claim, or the ledger.
fn read(go: impl Fn(Phase, Request) -> Next, keys: Keys, mut left: Vec<RelPath>, rows: Vec<Row>) -> Next {
    match left.pop() {
        Some(path) => go(Phase::Judging { keys, reading: path.clone(), left, rows }, Request::Read { dir: REPO, path }),
        None => {
            let bytes = decide::ledger(&rows).into_bytes();
            go(Phase::Publishing { rows }, Request::Publish(Publish { dir: REPO, path: text!(RelPath, "ledger.txt"), bytes }))
        }
    }
}
// end
