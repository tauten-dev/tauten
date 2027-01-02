//! The run plan: one request at a time, from the arguments to the status.
//!
//! clock, policy, tree, reader, facts, ledger, what is owed and not met yet, cached records, engines, tree again, clock, base, verdict, manifest, result.
use crate::claims::{Claim, derive};
use crate::ending::{Color, Ending, finish};
use crate::engines::Engines;
use crate::key::{Input as EngineInput, Seed, seed};
use crate::manifest::{Comparison, Manifest, Stored, compare, manifest};
use crate::policy::{Policy, Tier};
use crate::ledger::{self, Book, Failed, What};
use crate::{engines, files, plan};
use sketch_facts::{UnitFacts, hash_of};
use std::collections::BTreeMap;
use std::marker::PhantomData;
use tauten::design::engine::Adapter;
use tauten::design::verdict::{ClaimId, Evidence, Found, Green, Hash256, Header, Obligation, Purpose, Reason, RunError, ValidRecord, Verdict, validate, verdict};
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
    /// What a fresh draw is for. A plan that calls it a showing puts it into the manifest, and every run has another one.
    const FRESH: Purpose = Purpose::FreshDraw;
    /// What the server kept of earlier runs, as the run takes it.
    fn book(read: Book) -> Book { read }
    fn cache(tier: Tier) -> bool { tier.reads_a_cache() }
    fn finish(in_time: bool, color: Color) -> Ending { finish(in_time, color) }
    fn base(read: Stored) -> Stored { read }
    /// What the tool makes of the policy and of the facts, before it derives anything.
    fn policy(read: Policy) -> Policy { read }
    fn facts(read: UnitFacts) -> UnitFacts { read }
    /// What the tool says that the manifest is.
    fn says(manifest: Manifest) -> Manifest { manifest }
    /// Does an engine have the limit of its job, and not only that of the tier?
    const LIMITS: bool = true;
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
    pub header: Option<Header>,
    pub facts: Option<UnitFacts>,
    pub claims: Vec<Claim>,
    pub plan: Option<verdict::Plan>,
    pub inputs: Vec<EngineInput>,
    /// What was found for the jobs: from the cache, or from an engine that this run started.
    pub found: Vec<(Found, bool)>,
    /// The counterexamples that could not be read back, or that did not fail again.
    pub unresolved: Vec<(ClaimId, Vec<u8>)>,
    /// Records that a file held and that are not valid here. Printed.
    pub dropped: Vec<String>,
    pub errors: Vec<RunError>,
    /// What earlier runs of the server did not see met, and what this one did not.
    pub book: Book,
    pub failed: Vec<Failed>,
    /// The entries of the ledger that this tree parted from. Each counts 1.
    pub listed: Vec<What>,
    pub base: Stored,
    pub manifest: Option<Manifest>,
    pub compared: Option<Comparison>,
    pub reasons: Vec<String>,
}
impl Work {
    pub fn owed(&self) -> Vec<Obligation> { self.owed_at(self.tier) }
    fn owed_at(&self, tier: Tier) -> Vec<Obligation> { self.claims.iter().map(|c| c.owed(tier)).collect() }
    /// The jobs of a tier, in this run. `Judge.Tiers.runAt`: whatever the tier, the rest is that of the run.
    fn plan_at<R: Rules>(&self, tier: Tier) -> Option<(verdict::Plan, Vec<EngineInput>)> {
        let (facts, policy, header) = (self.facts.as_ref()?, self.policy.as_ref()?, self.header.clone()?);
        let again = if tier.has_a_ledger() { self.book.replays(ledger::Tree { facts, claims: &self.claims }) } else { vec![] };
        Some(plan::plan(facts, policy, &self.claims, &again, header, tier, plan::Made { key: R::KEY, seed: R::SEED, cache: R::cache(self.tier), fresh: R::FRESH }))
    }
    /// The records that this plan admits.
    pub fn valid(&self, plan: &verdict::Plan) -> Vec<ValidRecord> { self.found.iter().filter_map(|(f, _)| validate(plan, f.clone()).ok()).collect() }
    /// What the tree says, and what the lasting records of the run show.
    pub fn derived(&self) -> Option<Manifest> {
        let shown: Vec<_> = self.plan.iter().flat_map(|p| self.valid(p)).filter_map(|v| v.lasting()).collect();
        Some(manifest(&self.claims, self.policy.as_ref()?, &shown))
    }
    /// What another tool makes of the same tree and the same records, with the ledger and the base that the server hands it. It
    /// takes the facts and what was found, and nothing that this run derived.
    pub fn by_another_tool(&self, book: &Book, base: &Stored) -> Option<Work> {
        let mut work = Work { book: book.clone(), base: base.clone(), errors: vec![], reasons: vec![], ..self.clone() };
        work.claims = derive(work.facts.as_ref()?, work.policy.as_ref()?, seed).0;
        (work.plan, work.inputs) = { let (plan, inputs) = work.plan_at::<Right>(work.tier)?; (Some(plan), inputs) };
        let now = work.derived()?;
        work.listed = work.book.listed(ledger::Tree { facts: work.facts.as_ref()?, claims: &work.claims }, &now);
        work.manifest = Some(now);
        Some(work)
    }
    /// **What is not as an earlier tier wants it**, judged on the records of its own jobs. `Judge.Tiers.judgeAt`.
    pub fn earlier<R: Rules>(&self) -> Vec<(Tier, Reason)> {
        let before = Tier::ALL.into_iter().filter(|t| *t < self.tier);
        before.filter_map(|t| Some((t, self.plan_at::<R>(t)?.0))).flat_map(|(t, plan)| match verdict(&plan, &self.owed_at(t), &self.valid(&plan), &[]) { Verdict::Green(_) => vec![], Verdict::Red(why) => why.into_iter().map(|r| (t, r)).collect() }).collect()
    }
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
    Ledger,
    /// What is not met by now is written, for the server to keep.
    Kept { then: Then },
    Cached { job: usize },
    /// `of`: a counterexample of this job that was written down. It is read back and run again before it is admitted.
    Making { job: usize, of: Option<Box<Found>> },
    Writing { job: usize, of: Option<Box<Found>>, left: Vec<(RelPath, Vec<u8>)> },
    Engine { job: usize, of: Option<Box<Found>>, child: Option<Child> },
    /// The engine ran past the limit of its job: it is killed, and its end is waited for.
    Killing { job: usize, of: Option<Box<Found>> },
    Storing { job: usize },
    Stopped,
    Base,
    Manifest { end: Exit<Green> },
    Result { end: Exit<Green> },
    Say { end: Exit<Green> },
    Complaining,
}
/// Where the run goes on when that is written.
#[derive(Debug, PartialEq, Eq, Hash, Data)]
pub enum Then { Plan, After { job: usize }, End { end: Exit<Green> } }
#[derive(Debug, PartialEq, Eq, Hash, Data)]
pub struct State { pub run: Option<RunId>, pub at: Phase, pub work: Box<Work> }
#[derive(Debug, Clone, PartialEq, Eq, Hash, Data)]
pub enum Event { Ended(Ended), Late }

type Next = (State, Action<Green>);
impl State {
    fn ask(mut self, at: Phase, request: Request) -> Next { self.at = at; (self, Action::Do(request)) }
    fn complain(self, why: &str) -> Next { self.ask(Phase::Complaining, Request::Print { to: Stream::Err, text: format!("cargo tauten: {why}\n") }) }
    fn error(&mut self, why: String) { self.work.errors.push(RunError(why)); }
    /// The time that the tier allows.
    fn allowed(&self) -> u32 { self.work.policy.as_ref().map_or(0, |p| p.seconds[&self.work.tier]) }
    fn wait(mut self, at: Phase, limit: Ticks) -> Next { self.at = at; (self, Action::Wait(Wait::until(limit, &[Kind::ChildEnded]))) }
    /// The limit that the key of the job holds, and never more than the tier allows.
    fn limit<R: Rules>(&self, job: usize) -> Ticks {
        let of_the_job = Engines::ask(&jobs(self)[job], &self.work.inputs[job]).limit;
        Ticks(if R::LIMITS { of_the_job.0.min(self.allowed()) } else { self.allowed() })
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
        let work = Work { tier: Tier::A, started: 0, late: false, tree: Hash256([0; 32]), policy: None, header: None, facts: None, claims: vec![], plan: None, inputs: vec![], found: vec![], unresolved: vec![], dropped: vec![], errors: vec![], book: Book::default(), failed: vec![], listed: vec![], base: None, manifest: None, compared: None, reasons: vec![] };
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
                Ok(policy) => { s.work.policy = Some(R::policy(policy)); tree::<R>(s, true, vec![RelPath::root()], vec![], BTreeMap::new()) }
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
            (Phase::Reader, Input::Answer(Answer::Started(_))) => { let all = Ticks(s.allowed()); s.wait(Phase::Reader, all) }
            (Phase::Reader, Input::Event(Event::Ended(ended))) => {
                if ended.code != Some(0) { s.error(format!("the reader failed: {}", String::from_utf8_lossy(&ended.out))); }
                let path = below(&format!("{}/facts.json", run_dir(s.run.expect("a run has started"))));
                s.ask(Phase::Facts, Request::Read { dir: TREE, path })
            }
            (Phase::Facts, Input::Answer(answer)) => {
                match answer { Answer::Bytes(b) => match UnitFacts::decode(&b) { Ok(facts) => s.work.facts = Some(R::facts(facts)), Err(why) => s.error(why) }, _ => s.error("no facts".into()) }
                if s.work.tier.has_a_ledger() { s.ask(Phase::Ledger, Request::Read { dir: TREE, path: below("tauten/ledger.json") }) } else { planned::<R>(s) }
            }
            (Phase::Ledger, Input::Answer(answer)) => {
                match answer {
                    Answer::Bytes(b) => match files::read_book(&b) { Ok(book) => s.work.book = R::book(book), Err(why) => s.error(format!("the ledger: {why}")) },
                    // Only the server has it. At tier d nothing else will do.
                    Answer::Failed(Error::NotFound) if s.work.tier != Tier::D => {}
                    _ => s.error("no ledger".into()),
                }
                planned::<R>(s)
            }
            // What the server cannot keep is an error, and the run goes on to say so.
            (Phase::Kept { then }, Input::Answer(answer)) => {
                if answer != Answer::Done { s.error("what was not met could not be written".into()); }
                go_on::<R>(s, then)
            }
            (Phase::Cached { job }, Input::Answer(answer)) => {
                if let Answer::Bytes(b) = answer {
                    let plan = s.work.plan.as_ref().expect("the plan is made");
                    let read = files::read_record(&b).and_then(|f| validate(plan, f.clone()).map(|_| f).map_err(|why| format!("{why:?}")));
                    // A counterexample from the cache was not read back in this run: its job is done again.
                    match read { Ok(f) if matches!(f.record.evidence, Evidence::Refuted { .. }) => s.work.dropped.push("a counterexample, to be found again".into()), Ok(found) => s.work.found.push((found, true)), Err(why) => s.work.dropped.push(why) }
                }
                cached::<R>(s, job + 1)
            }
            (Phase::Making { job, of }, Input::Answer(Answer::Done)) => {
                let mut input = s.work.inputs[job].clone();
                if let Some(found) = &of { input.only = read_back(&input, found); }
                let left = Engines::ask(&jobs(&s)[job], &input).files;
                write(s, job, of, left)
            }
            (Phase::Writing { job, of, left }, Input::Answer(Answer::Done)) => write(s, job, of, left),
            (Phase::Engine { job, of, .. }, Input::Answer(Answer::Started(child))) => { let limit = s.limit::<R>(job); s.wait(Phase::Engine { job, of, child: Some(child) }, limit) }
            (Phase::Engine { job, of, .. }, Input::Event(Event::Ended(ended))) => {
                let answer = Engines::read(&jobs(&s)[job], s.run.expect("a run has started"), &ended);
                match (of, answer) {
                    (None, Ok(found)) if matches!(found.record.evidence, Evidence::Refuted { .. }) => {
                        // The input of a replay was read back a moment ago, and there is nothing else that it can have tried.
                        if s.work.inputs[job].only.is_some() { return admit::<R>(s, job, found, true) }
                        if read_back(&s.work.inputs[job], &found).is_none() { return admit::<R>(s, job, found, false) }
                        make(s, job, Some(Box::new(found)))
                    }
                    (None, Ok(found)) => { s.work.found.push((found, false)); go_on::<R>(s, Then::After { job }) }
                    (None, Err(unread)) => { s.error(unread.0); engine::<R>(s, job + 1) }
                    (Some(first), second) => { let same = second.is_ok_and(|f| f.record.evidence == first.record.evidence); admit::<R>(s, job, *first, same) }
                }
            }
            // The run is not over, for its tier has more time than this job had.
            (Phase::Engine { job, of, child: Some(child) }, Input::Event(Event::Late)) if s.limit::<R>(job).0 < s.allowed() => {
                let limit = s.limit::<R>(job).0;
                s.error(format!("an engine ran past the {limit} seconds of its job"));
                s.ask(Phase::Killing { job, of }, Request::Send { child, order: Order::Kill })
            }
            (Phase::Killing { job, of }, Input::Answer(_)) => { let all = Ticks(s.allowed()); s.wait(Phase::Killing { job, of }, all) }
            (Phase::Killing { job, of: None }, Input::Event(Event::Ended(_))) => engine::<R>(s, job + 1),
            (Phase::Killing { job, of: Some(first) }, Input::Event(Event::Ended(_))) => admit::<R>(s, job, *first, false),
            // A record that could not be stored is made again by the next run.
            (Phase::Storing { job }, Input::Answer(_)) => engine::<R>(s, job + 1),
            (Phase::Reader | Phase::Engine { .. } | Phase::Killing { .. }, Input::Event(Event::Late)) => {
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
        let (claims, wrong) = derive(facts, policy, R::SEED);
        s.work.header = Some(Header { schema: files::SCHEMA, tree: s.work.tree, build: facts.build.clone(), run });
        if facts.build.toolchain != policy.toolchain { s.work.errors.push(RunError(format!("the facts are of the toolchain {} and the policy pins {}", facts.build.toolchain, policy.toolchain))); }
        s.work.claims = claims;
        s.work.errors.extend(wrong);
        if let Some((plan, inputs)) = s.work.plan_at::<R>(tier) { (s.work.plan, s.work.inputs) = (Some(plan), inputs); }
    }
    keep::<R>(s, Then::Plan)
}
/// Writes what is not met by the records that there are. The first time that is everything that needs one, so a run that is
/// stopped later leaves no less than it should.
fn keep<R: Rules>(mut s: State, then: Then) -> Next {
    let (owed, work) = (s.work.owed(), &mut *s.work);
    let (Some(plan), Some(facts), true) = (&work.plan, &work.facts, work.tier.has_a_ledger()) else { return go_on::<R>(s, then) };
    let valid = work.valid(plan);
    work.failed = ledger::kept(&work.claims, &owed, facts, plan, &valid.iter().map(|v| v.record()).collect::<Vec<_>>(), &work.unresolved);
    let bytes = files::write_book(&Book { entries: work.failed.clone(), acks: vec![] });
    s.ask(Phase::Kept { then }, Request::Publish(Publish { dir: TREE, path: below("tauten/failed.json"), bytes }))
}
fn go_on<R: Rules>(s: State, then: Then) -> Next {
    match then {
        Then::Plan => cached::<R>(s, 0),
        Then::After { job } => {
            let planned = &jobs(&s)[job];
            if !R::cache(s.work.tier) || planned.job.purpose != Purpose::Show { return engine::<R>(s, job + 1) }
            let found = &s.work.found.last().expect("the engine of this job has answered").0;
            let (path, bytes) = (below(&format!("tauten/cache/{}", files::cached_as(&planned.job, &planned.key))), files::write_record(found));
            s.ask(Phase::Storing { job }, Request::Publish(Publish { dir: TREE, path, bytes }))
        }
        Then::End { end } => {
            let bytes = s.work.manifest.as_ref().map(files::write_manifest).unwrap_or_default();
            s.ask(Phase::Manifest { end }, Request::Publish(Publish { dir: TREE, path: below("tauten/manifest.json"), bytes }))
        }
    }
}
fn jobs(s: &State) -> &[verdict::Planned] { s.work.plan.as_ref().map_or(&[], |p| &p.jobs) }
fn cached<R: Rules>(s: State, job: usize) -> Next {
    if !R::cache(s.work.tier) { return engine::<R>(s, 0) }
    let at = (job..jobs(&s).len()).find(|n| jobs(&s)[*n].job.purpose == Purpose::Show);
    match at {
        Some(job) => { let path = below(&format!("tauten/cache/{}", files::cached_as(&jobs(&s)[job].job, &jobs(&s)[job].key))); s.ask(Phase::Cached { job }, Request::Read { dir: TREE, path }) }
        None => engine::<R>(s, 0),
    }
}
fn engine_dir(s: &State, job: usize, again: bool) -> String { format!("{}/{job}{}", run_dir(s.run.expect("a run has started")), if again { "-again" } else { "" }) }
fn engine<R: Rules>(s: State, job: usize) -> Next {
    let at = (job..jobs(&s).len()).find(|n| !s.work.found.iter().any(|(f, _)| f.record.job == jobs(&s)[*n].job));
    match at {
        Some(job) => make(s, job, None),
        None => tree::<R>(s, false, vec![RelPath::root()], vec![], BTreeMap::new()),
    }
}
fn make(s: State, job: usize, of: Option<Box<Found>>) -> Next {
    let path = below(&engine_dir(&s, job, of.is_some()));
    s.ask(Phase::Making { job, of }, Request::CreateDir { dir: TREE, path })
}
/// The input of a counterexample, read back from what was written down, as an expression.
fn read_back(input: &EngineInput, found: &Found) -> Option<String> {
    let Evidence::Refuted { witness } = &found.record.evidence else { return None };
    engines::input(&found.record.job.claim.subject, &input.table, witness)
}
/// A counterexample becomes a record, and its entry says whether it failed again.
fn admit<R: Rules>(mut s: State, job: usize, found: Found, again: bool) -> Next {
    if let (Evidence::Refuted { witness }, false) = (&found.record.evidence, again) { s.work.unresolved.push((found.record.job.claim.clone(), witness.clone())); }
    s.work.found.push((found, false));
    keep::<R>(s, Then::After { job })
}
fn write(s: State, job: usize, of: Option<Box<Found>>, mut left: Vec<(RelPath, Vec<u8>)>) -> Next {
    let dir = engine_dir(&s, job, of.is_some());
    match left.pop() {
        Some((name, bytes)) => s.ask(Phase::Writing { job, of, left }, Request::Append { dir: TREE, path: below(&format!("{dir}/{}", name.get())), bytes }),
        None => s.ask(Phase::Engine { job, of, child: None }, Request::Spawn { program: ENGINE, args: vec![format!("target/{dir}")] }),
    }
}

/// The verdict, the manifest and the comparison, from values that the state holds.
fn judge<R: Rules>(mut s: State) -> Next {
    let work = &mut *s.work;
    let verdict = match &work.plan { Some(plan) => verdict(plan, &work.owed(), &work.valid(plan), &work.errors), None => Verdict::Red(work.errors.iter().cloned().map(verdict::Reason::Error).collect()) };
    // An earlier tier that is not green makes this one red, whatever its own records show.
    let earlier = if matches!(verdict, Verdict::Green(_)) { work.earlier::<R>() } else { vec![] };
    if let Some(now) = work.derived().map(R::says) {
        if let Some(facts) = &work.facts { work.listed = work.book.listed(ledger::Tree { facts, claims: &work.claims }, &now); }
        // The number of this tool. The one that counts is made by the server, with the tool of the base: `server::across`.
        work.compared = Some(compare(&work.base, &now, work.tier == Tier::D));
        work.manifest = Some(now);
    }
    let color = if matches!(verdict, Verdict::Green(_)) && earlier.is_empty() { Color::Green } else { Color::Red };
    if let Verdict::Red(reasons) = &verdict { work.reasons = reasons.iter().map(reason).collect(); }
    work.reasons.extend(earlier.iter().map(|(t, r)| format!("at tier {}: {}", t.letter(), reason(r))));
    let end = match (R::finish(!work.late, color), verdict) {
        (Ending::Verdict(Color::Green), Verdict::Green(green)) => Exit::Passed(green),
        (Ending::Verdict(_), _) => Exit::Failed(Failure::NO),
        (Ending::OverBudget, _) => Exit::Failed(Failure::ERROR),
    };
    keep::<R>(s, Then::End { end })
}
fn reason(r: &Reason) -> String {
    use Reason::*;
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
/// The functions of the unit that state nothing themselves and owe nothing.
fn owe_nothing(work: &Work) -> Vec<&str> {
    let Some(facts) = &work.facts else { return vec![] };
    let functions = facts.items.iter().filter(|(name, item)| item.is_function() && !facts.statements.iter().any(|s| s.name == **name)).map(|(name, _)| name.as_str());
    verdict::unchecked(functions, &work.owed()).into_iter().collect()
}
pub fn report(work: &Work, end: &Exit<Green>) -> String {
    let word = match end { Exit::Passed(_) => "green", Exit::Failed(f) if *f == Failure::NO => "red", _ => "none, over budget" };
    let (qualified, started) = (if work.tier == Tier::D { "" } else { "   NOT a qualification" }, work.found.iter().filter(|(_, cached)| !cached).count());
    let compared = match &work.compared {
        Some(Comparison::NoBase(all)) => format!("no base, {} relaxations", all.len()),
        Some(Comparison::Counted(all)) => format!("count {}", all.len() + work.listed.len()),
        Some(Comparison::NotComparable(why)) => format!("not comparable: {why}"),
        None => "nothing to compare".into(),
    };
    let mut text = format!("verdict: {word}   tier: {}{qualified}\nclaims: {} owed; engines started {started}, records from the cache {}, dropped {}\nbase: {compared}\n", work.tier.letter(), work.claims.len(), work.found.len() - started, work.dropped.len());
    let nothing = owe_nothing(work);
    if !nothing.is_empty() { text += &format!("functions that owe nothing, {}: {}\n", nothing.len(), nothing.join(", ")); }
    for w in &work.listed { text += &format!("  from the ledger: {}: {}\n", w.claim.name(), match &w.failure {
        ledger::Failure::Refuted(x) => format!("a counterexample, {}", String::from_utf8_lossy(x)),
        ledger::Failure::Unresolved(x) => format!("a counterexample that cannot be run again, {}", String::from_utf8_lossy(x)),
        ledger::Failure::Unanswered(_) => "a job without an answer".into(),
        ledger::Failure::Unmet => "not met".into(),
    }); }
    for r in &work.reasons { text += &format!("  {r}\n"); }
    text
}
