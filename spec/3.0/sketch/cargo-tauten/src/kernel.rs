//! The run plan: one request at a time, from the arguments to the status.
//!
//! clock, policy, tree, reader, facts, cached records, engines, tree again, clock, base, verdict, manifest, result.
use crate::claims::{Claim, derive};
use crate::ending::{Color, Ending, finish};
use crate::engines::Engines;
use crate::key::{Input as EngineInput, Seed, seed};
use crate::manifest::{Comparison, Manifest, Stored, across, manifest};
use crate::policy::{Policy, Tier};
use crate::{files, plan};
use sketch_facts::{UnitFacts, hash_of};
use std::collections::BTreeMap;
use std::marker::PhantomData;
use tauten::design::engine::Adapter;
use tauten::design::verdict::{Evidence, Found, Green, Hash256, Header, Obligation, RunError, Verdict, validate, verdict};
use tauten::design::*;
use tauten::text;

pub const TREE: Slot = Slot("tree");
pub const READER: Slot = Slot("reader");
pub const ENGINE: Slot = Slot("engine");
pub const HELP: &str = "usage: cargo tauten build | test | merge | qualify\n";
/// Set by the job of the build server.
pub const SERVER: &str = "TAUTEN_SERVER";
const ROOTS: &[Root] = &[Root::Dir { slot: TREE, from: From::Above { marker: "tauten.toml" }, rights: Rights::Write }, Root::Program { slot: READER, name: "tauten-rustc" }, Root::Program { slot: ENGINE, name: "tauten-engine" }];

/// Where the rules can be wrong. The program is [`Right`]; each of the others is a control of the trace.
pub trait Rules: Data {
    const KEY: fn(&EngineInput) -> Hash256 = EngineInput::key;
    const SEED: Seed = seed;
    /// Whether the manifest keeps what a fresh draw showed. Every run has another one, so each would be counted after it.
    const FRESH_IS_SHOWN: bool = false;
    fn cache(tier: Tier) -> bool { tier.reads_a_cache() }
    fn finish(in_time: bool, color: Color) -> Ending { finish(in_time, color) }
    fn base(read: Stored) -> Stored { read }
}
#[derive(Debug, PartialEq, Eq, Hash, Data)]
pub struct Right;
impl Rules for Right {}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Data)]
pub struct Check { pub tier: Tier }

/// Everything that the run knows. The trace reads it at the end.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Data)]
pub struct Work {
    pub tier: Tier,
    pub started: u64,
    pub late: bool,
    pub tree: Hash256,
    pub policy: Option<Policy>,
    pub facts: Option<UnitFacts>,
    pub claims: Vec<Claim>,
    pub plan: Option<verdict::Plan>,
    pub inputs: Vec<EngineInput>,
    /// What was found for the jobs: from the cache, or from an engine that this run started.
    pub found: Vec<(Found, bool)>,
    /// Records that a file held and that are not valid here. Printed.
    pub dropped: Vec<String>,
    pub errors: Vec<RunError>,
    pub base: Stored,
    pub manifest: Option<Manifest>,
    pub compared: Option<Comparison>,
    pub reasons: Vec<String>,
}
impl Work {
    pub fn owed(&self) -> Vec<Obligation> { self.claims.iter().map(|c| c.owed(self.tier)).collect() }
}

#[derive(Debug, PartialEq, Eq, Hash, Data)]
pub enum Phase {
    Ready,
    Clock,
    Policy,
    /// Listing and reading the whole tree, one entry a step, before and after.
    Tree { before: bool, dirs: Vec<RelPath>, files: Vec<RelPath>, reading: Option<RelPath>, got: BTreeMap<String, Hash256> },
    Directories { left: Vec<RelPath> },
    Reader,
    Facts,
    Cached { job: usize },
    Making { job: usize },
    Writing { job: usize, left: Vec<(RelPath, Vec<u8>)> },
    Engine { job: usize },
    Storing { job: usize },
    Stopped,
    Base,
    Manifest { end: Exit<Green> },
    Result { end: Exit<Green> },
    Say { end: Exit<Green> },
    Complaining,
}
#[derive(Debug, PartialEq, Eq, Hash, Data)]
pub struct State { pub run: Option<RunId>, pub at: Phase, pub work: Box<Work> }
#[derive(Debug, Clone, PartialEq, Eq, Hash, Data)]
pub enum Event { Ended(Ended), Late }

type Next = (State, Action<Green>);
impl State {
    fn ask(mut self, at: Phase, request: Request) -> Next { self.at = at; (self, Action::Do(request)) }
    fn complain(self, why: &str) -> Next { self.ask(Phase::Complaining, Request::Print { to: Stream::Err, text: format!("cargo tauten: {why}\n") }) }
    fn error(&mut self, why: String) { self.work.errors.push(RunError(why)); }
    /// The time that the tier allows, for one thing that may take all of it.
    fn wait(mut self, at: Phase) -> Next {
        let seconds = self.work.policy.as_ref().map_or(0, |p| p.seconds[&self.work.tier]);
        self.at = at;
        (self, Action::Wait(Wait::until(Ticks(seconds), &[Kind::ChildEnded])))
    }
}
fn below(path: &str) -> RelPath { RelPath::root().child("target").and_then(|t| path.split('/').try_fold(t, |p, e| p.child(e))).expect("names made here") }
fn run_dir(run: RunId) -> String { format!("tauten/run/{}", files::hex(&run.bytes())) }

#[derive(Debug, PartialEq, Eq, Hash, Data)]
pub struct CargoTauten<R: Rules = Right>(Marker<R>);
#[derive(Debug, PartialEq, Eq, Hash)]
pub struct Marker<R>(PhantomData<R>);
impl<R: Rules> Data for Marker<R> { fn copy(&self, _: &Explorer) -> Self { Marker(PhantomData) } }

impl<R: Rules> Kernel for CargoTauten<R> {
    type State = State;
    type Command = Check;
    type Event = Event;
    type Pass = Green;
    const ROOTS: &'static [Root] = ROOTS;
    const VARIABLES: &'static [&'static str] = &[SERVER];
    fn start(inv: &Invocation) -> Start<Check> {
        let words: Vec<&str> = inv.args.iter().map(String::as_str).collect();
        let usage = |why: &str| Start::End(End::Usage(format!("{why}\n{HELP}")));
        let check = |tier| Start::Run { command: Check { tier }, plan: Plan((0..ROOTS.len()).map(Open::root).collect()) };
        match words.strip_prefix(&["tauten"]).unwrap_or(&words) {
            ["--help"] => Start::End(End::Told(HELP.into())),
            ["--version"] => Start::End(End::Told("cargo-tauten 3.0.0-sketch\n".into())),
            ["build"] => check(Tier::A),
            ["test"] => check(Tier::B),
            ["merge"] => check(Tier::C),
            ["qualify"] if inv.vars.contains_key(SERVER) => check(Tier::D),
            ["qualify"] => usage("qualify runs in the job of the build server"),
            _ => usage("no such command"),
        }
    }
    fn owes(_: &Check) -> Owes { Owes::APass }
    fn decode(raw: RawEvent) -> Option<Event> {
        match raw { RawEvent::ChildEnded { ended, .. } => Some(Event::Ended(ended)), RawEvent::Deadline => Some(Event::Late), _ => None }
    }
    fn init(_: &mut Issuer) -> State {
        let work = Work { tier: Tier::A, started: 0, late: false, tree: Hash256([0; 32]), policy: None, facts: None, claims: vec![], plan: None, inputs: vec![], found: vec![], dropped: vec![], errors: vec![], base: None, manifest: None, compared: None, reasons: vec![] };
        State { run: None, at: Phase::Ready, work: Box::new(work) }
    }
    fn step(mut s: State, input: Input<Check, Event>) -> Next {
        let at = std::mem::replace(&mut s.at, Phase::Ready);
        match (at, input) {
            (Phase::Ready, Input::Start { command, run }) => {
                (s.run, s.work.tier) = (Some(run), command.tier);
                s.ask(Phase::Clock, Request::Now)
            }
            (Phase::Ready, Input::Unopened { slot, .. }) => s.complain(&format!("{}: not found", slot.0)),
            (Phase::Clock, Input::Answer(Answer::Time(now))) => { s.work.started = now; s.ask(Phase::Policy, Request::Read { dir: TREE, path: text!(RelPath, "tauten.toml") }) }
            (Phase::Policy, Input::Answer(Answer::Bytes(b))) => match Policy::read(&b) {
                Ok(policy) => { s.work.policy = Some(policy); tree::<R>(s, true, vec![RelPath::root()], vec![], BTreeMap::new()) }
                Err(why) => s.complain(&format!("tauten.toml: {why}")),
            },
            (Phase::Tree { before, mut dirs, mut files, got, reading: None }, Input::Answer(Answer::Entries(entries))) => {
                for e in entries {
                    match e.kind {
                        EntryKind::Dir if !["target", ".git"].contains(&e.path.get()) => dirs.push(e.path),
                        EntryKind::File => files.push(e.path),
                        EntryKind::Dir => {}
                        // What a link leads to, and what a device gives, is not in the hash of the tree.
                        EntryKind::Link | EntryKind::Other => s.error(format!("{}: neither a file nor a directory", e.path.get())),
                    }
                }
                tree::<R>(s, before, dirs, files, got)
            }
            (Phase::Tree { before, dirs, files, mut got, reading: Some(path) }, Input::Answer(Answer::Bytes(b))) => {
                got.insert(path.into_inner(), sketch_facts::hash(&b));
                tree::<R>(s, before, dirs, files, got)
            }
            (Phase::Directories { left }, Input::Answer(Answer::Done | Answer::Failed(Error::Exists))) => directories(s, left),
            (Phase::Reader, Input::Answer(Answer::Started(_))) => s.wait(Phase::Reader),
            (Phase::Reader, Input::Event(Event::Ended(ended))) => {
                if ended.code != Some(0) { s.error(format!("the reader failed: {}", String::from_utf8_lossy(&ended.out))); }
                let path = below(&format!("{}/facts.json", run_dir(s.run.expect("a run has started"))));
                s.ask(Phase::Facts, Request::Read { dir: TREE, path })
            }
            (Phase::Facts, Input::Answer(answer)) => {
                match answer { Answer::Bytes(b) => match UnitFacts::decode(&b) { Ok(facts) => s.work.facts = Some(facts), Err(why) => s.error(why) }, _ => s.error("no facts".into()) }
                planned::<R>(s)
            }
            (Phase::Cached { job }, Input::Answer(answer)) => {
                if let Answer::Bytes(b) = answer {
                    let plan = s.work.plan.as_ref().expect("the plan is made");
                    let read = files::read_record(&b).and_then(|f| validate(plan, f.clone()).map(|_| f).map_err(|why| format!("{why:?}")));
                    match read { Ok(found) => s.work.found.push((found, true)), Err(why) => s.work.dropped.push(why) }
                }
                cached::<R>(s, job + 1)
            }
            (Phase::Making { job }, Input::Answer(Answer::Done)) => {
                let plan = s.work.plan.as_ref().expect("the plan is made");
                let left = Engines::ask(&plan.jobs[job], &s.work.inputs[job]).files;
                write(s, job, left)
            }
            (Phase::Writing { job, left }, Input::Answer(Answer::Done)) => write(s, job, left),
            (Phase::Engine { job }, Input::Answer(Answer::Started(_))) => s.wait(Phase::Engine { job }),
            (Phase::Engine { job }, Input::Event(Event::Ended(ended))) => {
                let (run, planned) = (s.run.expect("a run has started"), &s.work.plan.as_ref().expect("the plan is made").jobs[job]);
                match Engines::read(planned, run, &ended) {
                    Ok(found) => {
                        let (path, bytes) = (below(&format!("tauten/cache/{}", files::cached_as(&planned.job, &planned.key))), files::write_record(&found));
                        let keep = R::cache(s.work.tier) && planned.job.purpose != verdict::Purpose::FreshDraw;
                        s.work.found.push((found, false));
                        if keep { s.ask(Phase::Storing { job }, Request::Publish(Publish { dir: TREE, path, bytes })) } else { engine::<R>(s, job + 1) }
                    }
                    Err(unread) => { s.error(unread.0); engine::<R>(s, job + 1) }
                }
            }
            // A record that could not be stored is made again by the next run.
            (Phase::Storing { job }, Input::Answer(_)) => engine::<R>(s, job + 1),
            (Phase::Reader | Phase::Engine { .. }, Input::Event(Event::Late)) => {
                s.work.late = true;
                tree::<R>(s, false, vec![RelPath::root()], vec![], BTreeMap::new())
            }
            (Phase::Stopped, Input::Answer(Answer::Time(now))) => {
                let allowed = s.work.policy.as_ref().map_or(0, |p| u64::from(p.seconds[&s.work.tier]));
                s.work.late |= now.saturating_sub(s.work.started) > allowed;
                s.ask(Phase::Base, Request::Read { dir: TREE, path: below("tauten/base.json") })
            }
            (Phase::Base, Input::Answer(answer)) => {
                s.work.base = R::base(match answer { Answer::Bytes(b) => Some(files::read_manifest(&b)), Answer::Failed(Error::NotFound) => None, _ => Some(Err("the base cannot be read".into())) });
                judge::<R>(s)
            }
            (Phase::Manifest { end }, Input::Answer(Answer::Done)) => {
                let bytes = (report(&s.work, &end) + "\n").into_bytes();
                s.ask(Phase::Result { end }, Request::Publish(Publish { dir: TREE, path: below("tauten/result.txt"), bytes }))
            }
            (Phase::Result { end }, Input::Answer(Answer::Done)) => { let text = report(&s.work, &end); s.ask(Phase::Say { end }, Request::Print { to: Stream::Out, text }) }
            // A green result that nobody could be told is not one.
            (Phase::Say { end }, Input::Answer(answer)) => { s.at = Phase::Complaining; (s, Action::Exit(if answer == Answer::Done { end } else { Exit::Failed(Failure::ERROR) })) }
            (Phase::Complaining, _) => { s.at = Phase::Complaining; (s, Action::Exit(Exit::Failed(Failure::ERROR))) }
            (at, _) => s.complain(&format!("the run could not go on: {}", format!("{at:?}").split([' ', '(', '{']).next().unwrap_or_default())),
        }
    }
}

fn tree<R: Rules>(mut s: State, before: bool, mut dirs: Vec<RelPath>, mut files: Vec<RelPath>, got: BTreeMap<String, Hash256>) -> Next {
    if let Some(path) = files.pop() { return s.ask(Phase::Tree { before, dirs, files, reading: Some(path.clone()), got }, Request::Read { dir: TREE, path }) }
    if let Some(path) = dirs.pop() { return s.ask(Phase::Tree { before, dirs, files, reading: None, got }, Request::List { dir: TREE, path }) }
    let tree = hash_of(&got.iter().map(|(path, hash)| (path, files::hex(&hash.0))).collect::<Vec<_>>());
    if before {
        s.work.tree = tree;
        let run = run_dir(s.run.expect("a run has started"));
        return directories(s, vec![below(&run), below("tauten/run"), below("tauten/cache"), below("tauten"), text!(RelPath, "target")]);
    }
    if s.work.tree != tree { s.error("the tree changed during the run".into()); }
    s.ask(Phase::Stopped, Request::Now)
}
fn directories(s: State, mut left: Vec<RelPath>) -> Next {
    let run = s.run.expect("a run has started");
    match left.pop() {
        Some(path) => s.ask(Phase::Directories { left }, Request::CreateDir { dir: TREE, path }),
        None => s.ask(Phase::Reader, Request::Spawn { program: READER, args: vec![format!("target/{}/facts.json", run_dir(run))] }),
    }
}
/// From the facts to the plan, in one step: no result is there yet.
fn planned<R: Rules>(mut s: State) -> Next {
    let (run, tier) = (s.run.expect("a run has started"), s.work.tier);
    if let (Some(facts), Some(policy)) = (&s.work.facts, &s.work.policy) {
        let header = Header { schema: files::SCHEMA, tree: s.work.tree, build: facts.build.clone(), run };
        let (claims, wrong) = derive(facts, policy, R::SEED);
        let (plan, inputs) = plan::plan(facts, policy, &claims, header, tier, plan::Made { key: R::KEY, seed: R::SEED, cache: R::cache(tier) });
        if facts.build.toolchain != policy.toolchain { s.work.errors.push(RunError(format!("the facts are of the toolchain {} and the policy pins {}", facts.build.toolchain, policy.toolchain))); }
        (s.work.claims, s.work.plan, s.work.inputs) = (claims, Some(plan), inputs);
        s.work.errors.extend(wrong);
    }
    cached::<R>(s, 0)
}
fn jobs(s: &State) -> &[verdict::Planned] { s.work.plan.as_ref().map_or(&[], |p| &p.jobs) }
fn cached<R: Rules>(s: State, job: usize) -> Next {
    if !R::cache(s.work.tier) { return engine::<R>(s, 0) }
    let at = (job..jobs(&s).len()).find(|n| jobs(&s)[*n].job.purpose != verdict::Purpose::FreshDraw);
    match at {
        Some(job) => { let path = below(&format!("tauten/cache/{}", files::cached_as(&jobs(&s)[job].job, &jobs(&s)[job].key))); s.ask(Phase::Cached { job }, Request::Read { dir: TREE, path }) }
        None => engine::<R>(s, 0),
    }
}
fn engine_dir(s: &State, job: usize) -> String { format!("{}/{job}", run_dir(s.run.expect("a run has started"))) }
fn engine<R: Rules>(s: State, job: usize) -> Next {
    let at = (job..jobs(&s).len()).find(|n| !s.work.found.iter().any(|(f, _)| f.record.job == jobs(&s)[*n].job));
    match at {
        Some(job) => { let path = below(&engine_dir(&s, job)); s.ask(Phase::Making { job }, Request::CreateDir { dir: TREE, path }) }
        None => tree::<R>(s, false, vec![RelPath::root()], vec![], BTreeMap::new()),
    }
}
fn write(s: State, job: usize, mut left: Vec<(RelPath, Vec<u8>)>) -> Next {
    let dir = engine_dir(&s, job);
    match left.pop() {
        Some((name, bytes)) => s.ask(Phase::Writing { job, left }, Request::Append { dir: TREE, path: below(&format!("{dir}/{}", name.get())), bytes }),
        None => s.ask(Phase::Engine { job }, Request::Spawn { program: ENGINE, args: vec![format!("target/{dir}")] }),
    }
}

/// The verdict, the manifest and the comparison, from values that the state holds.
fn judge<R: Rules>(mut s: State) -> Next {
    let work = &mut *s.work;
    let (valid, found): (Vec<_>, Vec<_>) = match &work.plan {
        Some(plan) => work.found.iter().filter_map(|(f, _)| Some((validate(plan, f.clone()).ok()?, f))).unzip(),
        None => (vec![], vec![]),
    };
    let owed = work.claims.iter().map(|c| c.owed(work.tier)).collect::<Vec<_>>();
    let verdict = match &work.plan { Some(plan) => verdict(plan, &owed, &valid, &work.errors), None => Verdict::Red(work.errors.iter().cloned().map(verdict::Reason::Error).collect()) };
    let mut shown: BTreeMap<String, Vec<Evidence>> = BTreeMap::new();
    let lasting = |f: &&&verdict::Found| R::FRESH_IS_SHOWN || f.record.job.purpose != verdict::Purpose::FreshDraw;
    for f in found.iter().filter(lasting) { for c in work.claims.iter().filter(|c| c.id == f.record.job.claim) { shown.entry(c.name.clone()).or_default().push(f.record.evidence.clone()); } }
    if let Some(policy) = &work.policy {
        let now = manifest(&work.claims, policy, &shown);
        // One tool is here, so what the tool of the base derives from this tree is the same manifest.
        work.compared = Some(across(Ok(&now), &now, &work.base, work.tier == Tier::D));
        work.manifest = Some(now);
    }
    let color = if matches!(verdict, Verdict::Green(_)) { Color::Green } else { Color::Red };
    if let Verdict::Red(reasons) = &verdict { work.reasons = reasons.iter().map(reason).collect(); }
    let end = match (R::finish(!work.late, color), verdict) {
        (Ending::Verdict(Color::Green), Verdict::Green(green)) => Exit::Passed(green),
        (Ending::Verdict(_), _) => Exit::Failed(Failure::NO),
        (Ending::OverBudget, _) => Exit::Failed(Failure::ERROR),
    };
    let bytes = work.manifest.as_ref().map(files::write_manifest).unwrap_or_default();
    s.ask(Phase::Manifest { end }, Request::Publish(Publish { dir: TREE, path: below("tauten/manifest.json"), bytes }))
}
fn reason(r: &verdict::Reason) -> String {
    use verdict::Reason::*;
    let claim = |c: &verdict::ClaimId| format!("{} {}", c.kind, c.subject);
    match r {
        Error(e) => e.0.clone(),
        NothingAskedFor => "nothing was asked for".into(),
        NotOfThisRun(j) => format!("{}: a record of another run", claim(&j.claim)),
        NotConcluded(j) => format!("{}: a job without a conclusion", claim(&j.claim)),
        Conflict(j) => format!("{}: two conclusions of one job", claim(&j.claim)),
        Refuted(c) => format!("{}: a counterexample", claim(c)),
        NotShown(c) => format!("{}: not shown at its minimum", claim(c)),
    }
}
fn report(work: &Work, end: &Exit<Green>) -> String {
    let word = match end { Exit::Passed(_) => "green", Exit::Failed(f) if *f == Failure::NO => "red", _ => "none, over budget" };
    let (qualified, started) = (if work.tier == Tier::D { "" } else { "   NOT a qualification" }, work.found.iter().filter(|(_, cached)| !cached).count());
    let compared = match &work.compared {
        Some(Comparison::NoBase(all)) => format!("no base, {} relaxations", all.len()),
        Some(Comparison::Counted(all)) => format!("count {}", all.len()),
        Some(Comparison::NotComparable(why)) => format!("not comparable: {why}"),
        None => "nothing to compare".into(),
    };
    let mut text = format!("verdict: {word}   tier: {}{qualified}\nclaims: {} owed; engines started {started}, records from the cache {}, dropped {}\nbase: {compared}\n", work.tier.letter(), work.claims.len(), work.found.len() - started, work.dropped.len());
    for r in &work.reasons { text += &format!("  {r}\n"); }
    text
}
