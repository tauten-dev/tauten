//! The run plan. One request at a time, from the arguments to the status.
use crate::{types::*, verdict::{Green, Policy, Reason, RunError, Verdict, valid, verdict}};
use sketch_proposed::*;

pub const TREE: Slot = Slot("tree");
pub const OUT: Slot = Slot("out");
pub const CARGO: Slot = Slot("cargo");
pub const ENGINE: Slot = Slot("engine");
const HELP: &str = "usage: cargo tauten test\n";

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Command { Test }

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Run { pub nonce: Nonce, pub tree: Hashing, pub policy: Policy, pub owed: Owed, pub shown: Shown, pub dropped: Work, pub errors: Errors }

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Phase {
    Ready,
    Nonce,
    Directories { nonce: Nonce, left: Work },
    Policy { nonce: Nonce },
    /// Listing and reading the whole tree, one entry a step, before and after.
    Tree { run: Run, before: bool, dirs: Work, files: Work, hash: Hashing },
    Reader { run: Run },
    ListFacts { run: Run },
    Facts { run: Run, left: Work },
    Engine { run: Run, at: Position },
    Record { run: Run, at: Position },
    ListRecords { run: Run },
    Records { run: Run, reading: RelPath, left: Work },
    Result { end: End },
    Say { end: End },
    Complaining,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[tauten::plain("a position in the list of what is owed")]
pub struct Position(pub usize);
/// `Green` is not `Clone`, and the state is copied at every step, so the colour itself cannot wait in the state
/// (T-05): what waits is a word, and `status` is called before the result is written.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum End { Passed(Status), Failed }

/// Page 06 line 40: "returns status 0 only from a function that takes a `Green` by value".
pub fn status(_: Green) -> Status { Status(0) }

type Next = (Phase, Action);
fn go(phase: Phase, request: Request) -> Next { (phase, Action::Do(request)) }
fn complain(what: &str) -> Next { go(Phase::Complaining, Request::Print { to: Stream::Err, text: Text(format!("{what}\n")) }) }

pub struct CargoTauten;
impl Product for CargoTauten {
    type State = Phase;
    type Command = Command;
    fn configure(args: &RawArgs, _: &RawEnv) -> Result<Plan<Command>, Early> {
        let words: Vec<&str> = args.0.iter().map(|t| t.0.as_str()).collect();
        match words[..] {
            ["tauten", "test"] => Ok(Plan { command: Command::Test, grants: Grants(vec![
                // T-04: the workspace is above the working directory, and where output goes is known to Cargo only.
                (TREE, Root::ReadDirAbove { marker: Text("Cargo.toml".into()) }),
                (OUT, Root::WriteDirBelow { slot: TREE, path: RelPath::fixed("target/tauten") }),
                (CARGO, Root::Program(Text("cargo".into()))),
                (ENGINE, Root::Program(Text("tauten-sampler".into()))),
                (Slot("entropy"), Root::Entropy),
            ]) }),
            ["tauten", "--help"] => Err(Early { to: Stream::Out, text: Text(HELP.into()), status: Status(0) }),
            _ => Err(Early { to: Stream::Err, text: Text(HELP.into()), status: Status(2) }),
        }
    }
    fn init() -> Phase { Phase::Ready }
    fn step(s: &Phase, input: Input<Command>) -> Next {
        match (s.clone(), input) {
            (Phase::Ready, Input::Start(Command::Test)) => go(Phase::Nonce, Request::Random),
            (Phase::Nonce, Input::Answer(Answer::Random(bytes))) => {
                let (nonce, run) = (Nonce(bytes), run_dir(Nonce(bytes)));
                let records = run.child("records").expect("a fixed name");
                directories(nonce, Work(vec![records, run, RelPath::fixed("run")]))
            }
            // `run` is there from an earlier run; the run's own directory must not be.
            (Phase::Directories { nonce, left }, Input::Answer(Answer::Done)) => directories(nonce, left),
            (Phase::Directories { nonce, left }, Input::Answer(Answer::Failed(FsError::Exists))) if left.0.len() == 2 => directories(nonce, left),
            (Phase::Policy { nonce }, Input::Answer(Answer::Bytes(b))) => match read_policy(&Raw(b.0)) {
                Some(policy) => {
                    let run = Run { nonce, tree: start_hash(), policy, owed: Owed::default(), shown: Shown::default(), dropped: Work::default(), errors: Errors::default() };
                    tree(run, true, Work(vec![RelPath::root()]), Work::default(), start_hash())
                }
                None => complain("tauten.toml: cannot be understood"),
            },
            (Phase::Tree { run, before, mut dirs, mut files, hash: h }, Input::Answer(Answer::Entries(entries))) => {
                for e in entries.0 {
                    match e.kind {
                        EntryKind::Dir if e.path.get() != "target" && e.path.get() != ".git" => dirs.0.push(e.path),
                        EntryKind::File => files.0.push(e.path),
                        _ => {}
                    }
                }
                tree(run, before, dirs, files, h)
            }
            (Phase::Tree { run, before, dirs, files, hash: h }, Input::Answer(Answer::Bytes(b))) => tree(run, before, dirs, files, hash(h, &Raw(b.0))),
            (Phase::Reader { mut run }, Input::Answer(answer)) => {
                if !matches!(answer, Answer::Ran { code: Some(0), .. }) { run.errors.0.push(RunError::ReaderFailed); }
                go(Phase::ListFacts { run }, Request::List { dir: OUT, path: RelPath::fixed("facts") })
            }
            (Phase::ListFacts { run }, Input::Answer(Answer::Entries(e))) => facts(run, Work(e.0.into_iter().map(|e| e.path).collect())),
            (Phase::ListFacts { mut run }, Input::Answer(_)) => { run.errors.0.push(RunError::NoFacts); tree(run, false, Work(vec![RelPath::root()]), Work::default(), start_hash()) }
            (Phase::Facts { mut run, left }, Input::Answer(Answer::Bytes(b))) => {
                match derive_owed(&Raw(b.0), &run.policy) { Some(owed) => run.owed.0.extend(owed.0), None => run.errors.0.push(RunError::NoFacts) }
                facts(run, left)
            }
            (Phase::Engine { mut run, at }, Input::Answer(answer)) => {
                let claim = run.owed.0[at.0].claim.clone();
                let engine = *run.policy.pinned.0.first().expect("the policy pins one");
                let record = match answer {
                    Answer::Ran { code: Some(0), out } => adapt(&Raw(out.0), &claim, engine, &header(run.tree, run.nonce)),
                    _ => None,
                };
                match record {
                    Some(r) => {
                        let path = run_dir(run.nonce).child("records").and_then(|d| d.child(&format!("{}.rec", at.0))).expect("a number is a name");
                        go(Phase::Record { run, at }, Request::Write { dir: OUT, path, bytes: Bytes(encode(&r).0) })
                    }
                    None => { run.errors.0.push(RunError::EngineFailed(claim)); engine_from(run, Position(at.0 + 1)) }
                }
            }
            (Phase::Record { run, at }, Input::Answer(Answer::Done)) => engine_from(run, Position(at.0 + 1)),
            (Phase::ListRecords { run }, Input::Answer(Answer::Entries(e))) => records(run, Work(e.0.into_iter().map(|e| e.path).collect())),
            // An empty directory of records: no record, so what is owed is not shown.
            (Phase::ListRecords { run }, Input::Answer(_)) => records(run, Work::default()),
            (Phase::Records { mut run, reading, left }, Input::Answer(answer)) => {
                let head = header(run.tree, run.nonce);
                match answer {
                    Answer::Bytes(b) => match decode(&Raw(b.0), &head) {
                        Some(r) if valid(&head, &run.policy, &r) => run.shown.0.push(r),
                        Some(_) => run.dropped.0.push(reading),
                        None => run.errors.0.push(RunError::BadRecord),
                    },
                    _ => run.errors.0.push(RunError::BadRecord),
                }
                records(run, left)
            }
            (Phase::Result { end }, Input::Answer(Answer::Done)) => {
                let text = match end { End::Passed(_) => "verdict: green   tier: b (test)   NOT a qualification\n", End::Failed => "verdict: red   tier: b (test)\n" };
                go(Phase::Say { end }, Request::Print { to: Stream::Out, text: Text(text.into()) })
            }
            (Phase::Say { end: End::Passed(status) }, Input::Answer(Answer::Done)) => (s.clone(), Action::Exit(status)),
            (Phase::Say { .. } | Phase::Complaining, _) => (s.clone(), Action::Exit(Status(1))),
            (_, Input::Answer(_)) => complain("the run could not go on"),
            (phase, _) => (phase, Action::Wait),
        }
    }
}
fn directories(nonce: Nonce, mut left: Work) -> Next {
    match left.0.pop() {
        Some(path) => go(Phase::Directories { nonce, left }, Request::CreateDir { dir: OUT, path }),
        None => go(Phase::Policy { nonce }, Request::Read { dir: TREE, path: RelPath::fixed("tauten.toml") }),
    }
}
fn tree(mut run: Run, before: bool, mut dirs: Work, mut files: Work, hash: Hashing) -> Next {
    if let Some(path) = files.0.pop() { return go(Phase::Tree { run, before, dirs, files, hash }, Request::Read { dir: TREE, path }) }
    if let Some(path) = dirs.0.pop() { return go(Phase::Tree { run, before, dirs, files, hash }, Request::List { dir: TREE, path }) }
    if before {
        run.tree = hash;
        return go(Phase::Reader { run }, Request::Run { program: CARGO, args: Args(vec![Text("check".into())]) });
    }
    if run.tree != hash { run.errors.0.push(RunError::TreeChanged); }
    let (end, text) = match verdict(&run.policy, &run.owed.0, &run.shown.0, &run.errors.0) {
        Verdict::Green(green) => (End::Passed(status(green)), "{\"verdict\":\"green\"}\n".to_string()),
        Verdict::Red(reasons) => (End::Failed, format!("{{\"verdict\":\"red\",\"reasons\":{}}}\n", reasons.iter().filter(|r| **r != Reason::NothingOwed).count())),
    };
    go(Phase::Result { end }, Request::Publish { dir: OUT, path: RelPath::fixed("result.json"), bytes: Bytes(text.into_bytes()) })
}
fn facts(run: Run, mut left: Work) -> Next {
    match left.0.pop() {
        Some(path) => go(Phase::Facts { run, left }, Request::Read { dir: OUT, path }),
        None => engine_from(run, Position(0)),
    }
}
fn engine_from(run: Run, at: Position) -> Next {
    match run.owed.0.get(at.0) {
        Some(o) => { let args = arguments(o); go(Phase::Engine { run, at }, Request::Run { program: ENGINE, args }) }
        None => { let path = run_dir(run.nonce).child("records").expect("a fixed name"); go(Phase::ListRecords { run }, Request::List { dir: OUT, path }) }
    }
}
fn records(run: Run, mut left: Work) -> Next {
    match left.0.pop() {
        Some(path) => go(Phase::Records { run, reading: path.clone(), left }, Request::Read { dir: OUT, path }),
        None => tree(run, false, Work(vec![RelPath::root()]), Work::default(), start_hash()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use sketch_proposed::mem::Mem;

    fn world(laws: &'static str, engine: &'static str) -> Mem {
        let mut w = Mem::default();
        for (path, text) in [("tree/Cargo.toml", "[workspace]"), ("tree/src/lib.rs", "pub fn f() {}"), ("tree/tauten.toml", "sampled 1000\npin 9\n")] { w.files.insert(path.into(), text.into()); }
        w.programs.insert("cargo", Box::new(move |_, files| { if !laws.is_empty() { files.insert("out/facts/f.facts".into(), laws.into()); } (Some(0), vec![]) }));
        w.programs.insert("engine", Box::new(move |_, _| (Some(0), engine.into())));
        w
    }
    fn test(w: &mut Mem) -> Option<Status> { run::<CargoTauten>(&RawArgs(["tauten", "test"].map(|s| Text(s.into())).to_vec()), &RawEnv(vec![]), w) }

    #[test]
    fn green_only_when_everything_owed_is_shown() {
        let mut w = world("law f\nlaw g", "held 1000");
        assert_eq!((test(&mut w), w.files["out/result.json"].as_slice()), (Some(Status(0)), &b"{\"verdict\":\"green\"}\n"[..]), "{}", w.err);
        assert_eq!(w.files.keys().filter(|k| k.ends_with(".rec")).count(), 2);
        for (laws, engine) in [("law f", "held 999"), ("law f", "refuted"), ("law f", "verdict: green"), ("", "held 1000"), ("what", "held 1000")] {
            assert_eq!(test(&mut world(laws, engine)), Some(Status(1)), "{laws} {engine}");
        }
    }
    #[test]
    fn a_record_of_another_run_does_not_count() {
        let mut first = world("law f", "held 1000");
        assert_eq!(test(&mut first), Some(Status(0)));
        let old = first.files.iter().find(|(k, _)| k.ends_with(".rec")).unwrap().1.clone();
        let mut w = world("law f", "nothing");
        w.random = 1;
        w.files.insert(format!("out/run/{}/records/0.rec", "02".repeat(16)), old);
        assert_eq!(test(&mut w), Some(Status(1)));
    }
    #[test]
    fn a_tree_that_changes_during_the_run_is_red() {
        let mut w = world("law f", "held 1000");
        w.programs.insert("engine", Box::new(|_, files| { files.insert("tree/src/lib.rs".into(), "changed".into()); (Some(0), b"held 1000".to_vec()) }));
        assert_eq!(test(&mut w), Some(Status(1)));
    }
    /// B-09. The page's progress claim has a constant number of steps; this program's steps grow with the tree.
    #[test]
    fn the_number_of_steps_grows_with_the_tree() {
        let steps = |files: usize| {
            let mut w = world("law f", "held 1000");
            for i in 0..files { w.files.insert(format!("tree/src/m{i}.rs"), vec![]); }
            assert_eq!(test(&mut w), Some(Status(0)));
            w.log.len()
        };
        assert_eq!((steps(0), steps(10), steps(1000)), (24, 44, 2024));
    }
}
