//! The job of the build server, as one machine: what it holds, and what moves it. `Server.State` and `Server.step` in
//! `lean/Spec3/P07Server.lean`.
//!
//! **The server holds one baseline: a manifest as it computed it itself, with its commit.** Every run is counted against that, entry by
//! entry. One act moves it, [`Machine::merge`]. Nothing is asked about what is behind a commit, and nothing that the candidate chooses
//! has a part in it.
//!
//! **Who computed a value is in its type**, [`By`]. Only this module makes one, and each is made from what the machine holds: the commits
//! of the repository, its list of released versions, its own runs, and what it heard from the engines, which it starts itself. No
//! public function here takes bytes and gives a value of the server. So nothing that a run writes can become one:
//!
//! ```
//! use sketch_cargo_tauten::server::*;
//! fn number(baseline: &Baseline, read: &By<ToolOfTheBase, Reading>) -> Result<Vec<String>, String> { against(baseline, read) }
//! ```
//! The same with what the tool of the candidate says does not compile, nor does it to call one the other, to take a file for the ledger,
//! or to say that an engine answered:
//! ```compile_fail,E0308
//! use sketch_cargo_tauten::server::*;
//! fn number(baseline: &Baseline, read: &By<ToolOfTheCandidate, Reading>) -> Result<Vec<String>, String> { against(baseline, read) }
//! ```
//! ```compile_fail,E0624
//! use sketch_cargo_tauten::server::*;
//! fn launder(said: &By<ToolOfTheCandidate, u8>) -> By<ToolOfTheBase, u8> { By::made(*said.get()) }
//! ```
//! ```compile_fail,E0624
//! use sketch_cargo_tauten::{files, ledger::Book, server::*};
//! fn ledger(written_by_the_run: &[u8]) -> By<Server, Book> { By::made(files::read_book(written_by_the_run).unwrap()) }
//! ```
//! ```compile_fail,E0451
//! use sketch_cargo_tauten::server::*;
//! fn heard(at: String) -> Heard { Heard { at, program: vec![], ended: tauten::design::Ended { code: Some(0), out: b"held".to_vec() }, took: 0 } }
//! ```
use crate::claims::Claim;
use crate::engines::Engines;
use crate::kernel::{ENGINE, Right, Rules, Work, asked, engine_dir, read_again, tree_hash};
use crate::ledger::{Ack, Book, Failed, Row, Tree, What, code};
use crate::manifest::{Entry, Manifest, Pin, counted};
use crate::policy::{Engine, Policy, Tier};
use crate::{files, site::{Faults, Files, Ran, Site, build, sources, to_its_end}};
use sketch_facts::{UnitFacts, hash, hash_of};
use std::collections::BTreeMap;
use std::marker::PhantomData;
use tauten::design::{*, engine::Adapter, opening::Got, verdict::{ClaimId, Evidence, Found, Hash256, Planned, RunError}};

/// The server reads the repository and keeps its own store. The tool of the base is a released version that the server starts. The tool
/// of the candidate is the one that is under examination. `Server.Who`.
pub enum Server {}
pub enum ToolOfTheBase {}
pub enum ToolOfTheCandidate {}
/// A value, with who computed it. `Server.By`.
pub struct By<Who, T> { value: T, who: PhantomData<fn() -> Who> }
impl<Who, T> By<Who, T> {
    fn made(value: T) -> Self { By { value, who: PhantomData } }
    pub fn get(&self) -> &T { &self.value }
}

/// The pins of a tree. They are the two versions and the table of engines in `tauten.toml`, which a parser of TOML reads. An engine that the
/// server does not know is refused.
fn pinned(files: &Files) -> Result<BTreeMap<Pin, Hash256>, String> {
    let mut policy: toml::Table = files.get("tauten.toml").ok_or("no tauten.toml")?.parse().map_err(|e: toml::de::Error| e.message().to_owned())?;
    let mut pins = BTreeMap::new();
    let mut pin = |pin: Pin, value: Option<toml::Value>| match value {
        Some(toml::Value::String(text)) => { pins.insert(pin, hash_of(&text)); Ok(()) }
        _ => Err(format!("no pin for the {}", pin.name())),
    };
    pin(Pin::Tool, policy.remove("tauten"))?;
    pin(Pin::Toolchain, policy.remove("toolchain"))?;
    let Some(toml::Value::Table(mut engines)) = policy.remove("engines") else { return Err("no table of engines".into()) };
    for engine in Engine::ALL { pin(Pin::Engine(engine), engines.remove(engine.name()))?; }
    if let Some(name) = engines.keys().next() { return Err(format!("no engine is called `{name}`")) }
    Ok(pins)
}

/// What an engine was given, and how it ended: taken down by the server where it started the engine, and not read from a file.
pub struct Heard { at: String, program: Vec<u8>, ended: Ended, took: u32 }
/// The machine that a run is on. The run asks for its engines here.
struct Host { site: Site, heard: Vec<Heard>, clock: Vec<u64> }
impl World for Host {
    fn ask(&mut self, request: &Request) -> Answer {
        let n = self.site.engines.len();
        let answer = self.site.ask(request);
        match (request, &answer) {
            (Request::Spawn { program, args }, _) if *program == ENGINE => {
                let Some(RawEvent::ChildEnded { ended, .. }) = self.site.memory.events.back() else { unreachable!("an engine ends") };
                let took = self.site.faults.slow.filter(|(slow, _)| *slow == n).map_or(0, |(_, takes)| takes);
                self.heard.push(Heard { at: args[0].clone(), program: self.site.engines[n].clone().into_bytes(), ended: ended.clone(), took });
            }
            (Request::Now, Answer::Time(now)) => self.clock.push(*now),
            _ => {}
        }
        answer
    }
    fn publish(&mut self, step: &publication::Step) -> Result<(), Error> { self.site.publish(step) }
    fn open(&mut self, step: &opening::Step) -> Got { self.site.open(step) }
    fn next(&mut self, wait: &Wait) -> Option<RawEvent> { self.site.next(wait) }
}

/// What the tool of the base reads in the tree of the candidate, and what it makes of it. `Server.Reading`.
pub struct Reading {
    facts: UnitFacts,
    claims: Vec<Claim>,
    /// Of the files, and of what the records of the run showed.
    pub manifest: Manifest,
    /// What was not met, and the verdict. Both are of one function.
    pub rows: Vec<Row>,
    pub green: bool,
}
/// A run goes on, or it came to its end and was green or not, or the server stopped it. `Server.Phase`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Phase { Running, Passed, Failed, Stopped }
/// `Server.Going`.
pub struct Going {
    pub commit: usize,
    pub tier: Tier,
    /// The ledger when it began. What it asked for again follows from it.
    again: By<Server, Book>,
    /// The records, each from an engine that the server heard.
    pub found: By<Server, Vec<Found>>,
    /// The counterexamples that were run again and failed again.
    pub confirmed: By<Server, Vec<(ClaimId, Vec<u8>)>>,
    pub errors: Vec<RunError>,
    pub phase: Phase,
    pub read: Option<By<ToolOfTheBase, Reading>>,
    says: Option<By<ToolOfTheCandidate, Result<Manifest, String>>>,
}
/// The owner has read a report: of which commit, against which baseline, and what was in it. `Server.Read`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Read { pub commit: usize, pub base: Option<usize>, pub looser: Vec<String>, pub listed: Vec<Failed> }
/// What everything is counted against: the manifest in its written form, for a later version of the server may have to read it, with its
/// commit and the run that was merged. The first one is empty, and of no commit.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Baseline { pub run: Option<usize>, pub commit: Option<usize>, pub manifest: Vec<u8> }
impl Baseline {
    pub fn first() -> Baseline { Baseline { run: None, commit: None, manifest: files::write_manifest(&Manifest::new()) } }
}
/// All that the server keeps. The number of a run is its place in the list. `Server.State`.
pub struct State {
    pub runs: Vec<Going>,
    pub reads: Vec<Read>,
    pub baseline: Baseline,
    /// The runs whose commit was merged into the main line, the last one last, and those whose commit was released.
    pub merged: Vec<usize>,
    pub tagged: Vec<usize>,
}
/// What the owner reads: the entries that got looser or that cannot be compared, by name, and what the candidate parted from in the ledger.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Report { pub looser: Vec<String>, pub listed: Vec<What> }
impl Report { pub fn count(&self) -> usize { self.looser.len() + self.listed.len() } }

/// How a run goes that the server starts: its number, what goes wrong in it, and what the product writes into the tree that it runs in.
#[derive(Default)]
pub struct Way { pub id: u8, pub clock: Vec<u64>, pub faults: Faults, pub writes: Vec<(String, Vec<u8>)>,
    /// The server ends the run after so many engines.
    pub killed: Option<usize> }

/// **The comparison that counts**: what the tool of the server read, against the stored manifest, entry by entry. An entry of it that no tool
/// of today can compare is counted by its name, however many there are.
pub fn against(baseline: &Baseline, read: &By<ToolOfTheBase, Reading>) -> Result<Vec<String>, String> {
    let all = files::entries_by_name(&baseline.manifest).map_err(|why| format!("the store of the server: {why}"))?;
    let strange: Vec<String> = all.iter().filter(|(_, e)| e.is_none()).map(|(name, _)| format!("{name}: cannot be compared")).collect();
    let known: Manifest = all.into_iter().filter_map(|(_, e)| e).collect();
    Ok(counted(&known, &read.get().manifest).into_iter().map(|(k, _)| k.name()).chain(strange).collect())
}

pub struct Machine { commits: Vec<Files>, tools: Vec<Hash256>, state: State }
impl Machine {
    /// The versions of tauten that were released, the commits of the repository, and the baseline that the store of the server has.
    pub fn open(tools: &[&str], commits: Vec<Files>, baseline: Baseline) -> Machine {
        Machine { commits, tools: tools.iter().map(hash_of).collect(), state: State { runs: vec![], reads: vec![], baseline, merged: vec![], tagged: vec![] } }
    }
    pub fn state(&self) -> &State { &self.state }

    /// The ledger: what the runs of this server did not see met, and what the owner read. It is in no file that a run could write.
    pub fn ledger(&self) -> By<Server, Book> {
        let entries = self.state.runs.iter().filter_map(|g| g.read.as_ref()).flat_map(|r| r.get().rows.clone()).collect();
        let acks = self.state.reads.iter().map(|r| {
            let facts = self.facts(r.commit).expect("a run of it was read");
            Ack { code: r.listed.iter().filter_map(|f| Some((f.what.claim.name(), code(&facts, &f.what.claim)?))).collect(), list: r.listed.clone() }
        }).collect();
        By::made(Book { entries, acks })
    }
    fn files(&self, commit: usize) -> &Files { &self.commits[commit] }
    fn policy(&self, commit: usize) -> Result<Policy, String> { Policy::read(self.files(commit).get("tauten.toml").ok_or("no tauten.toml")?.as_bytes()) }
    fn facts(&self, commit: usize) -> Result<UnitFacts, String> { sketch_facts::read(&sources(self.files(commit)), build(&self.policy(commit)?.toolchain)) }

    /// **Only a released version is started, and only known engines.** Asked before anything is. Gives the number of the run.
    pub fn start(&mut self, commit: usize, tier: Tier) -> Result<usize, String> {
        if !tier.has_a_ledger() { return Err("the server does not run that tier".into()) }
        if !self.tools.contains(&pinned(self.files(commit))?[&Pin::Tool]) { return Err("a pinned tauten is no released version".into()) }
        self.state.runs.push(Going { commit, tier, again: self.ledger(), found: By::made(vec![]), confirmed: By::made(vec![]), errors: vec![], phase: Phase::Running, read: None, says: None });
        Ok(self.state.runs.len() - 1)
    }
    /// The run itself, with the tool that the candidate pins, and what the server makes of what it heard meanwhile. What the run wrote is
    /// what the tool of the candidate says, and nothing else is made of it.
    pub fn go<R: Rules>(&mut self, n: usize, way: Way) -> Ran {
        let (commit, tier) = (self.state.runs[n].commit, self.state.runs[n].tier);
        let mut kept = BTreeMap::from([("ledger.json".to_owned(), files::write_book(self.state.runs[n].again.get()))]);
        if let Some(base) = self.base_ref() { kept.insert("base.json".into(), base); }
        let mut site = Site::of(self.files(commit), &kept, way.id);
        (site.clock, site.faults) = (way.clock, way.faults);
        let mut host = Host { site, heard: vec![], clock: vec![] };
        let (status, ended) = to_its_end::<R>(tier, &mut host);
        host.heard.truncate(way.killed.unwrap_or(usize::MAX));
        host.site.memory.files.extend(way.writes.into_iter().map(|(path, bytes)| (format!("./{path}"), bytes)));
        let took = host.clock.last().zip(host.clock.first()).map_or(0, |(end, start)| end.saturating_sub(*start));
        // The name, from which the draws follow, is of the loop that the machine runs the tool in: only that makes a `RunId`.
        let run = ended.header.as_ref().map(|h| h.run);
        self.state.runs[n].says = host.site.written("manifest.json").map(|b| By::made(files::read_manifest(b)));
        let heard = By::made(host.heard);
        let work = run.ok_or("the run has no plan".to_owned()).and_then(|run| self.hear(n, run, &heard));
        let in_time = self.policy(commit).is_ok_and(|p| took <= u64::from(p.seconds[&tier]));
        if way.killed.is_some() || !in_time { self.stop(n, work) } else { self.complete(n, work, status) }
        Ran { status, site: host.site, work: ended }
    }
    /// What the engines answered, as events. **The tool of the base makes the plan itself**: the policy and the sources are from the files, and
    /// what is run again is from the ledger. An answer is that of a job if the engine was started for it, on the program that this tool makes
    /// for it, within the time of it.
    fn hear(&mut self, n: usize, run: RunId, heard: &By<Server, Vec<Heard>>) -> Result<Work, String> {
        let (commit, tier) = (self.state.runs[n].commit, self.state.runs[n].tier);
        let mut work = Work::new(tier);
        (work.policy, work.facts) = (Some(self.policy(commit)?), Some(self.facts(commit)?));
        work.tree = tree_hash(&self.files(commit).iter().map(|(path, text)| (path.clone(), hash(text.as_bytes()))).collect());
        work.book = self.state.runs[n].again.get().clone();
        work.plan::<Right>(run);
        let jobs: Vec<Planned> = work.plan.iter().flat_map(|p| p.jobs.clone()).collect();
        for (at, job) in jobs.iter().enumerate() {
            let input = work.inputs[at].clone();
            let answer = |alone: Option<String>| {
                let ask = Engines::ask(job, &crate::key::Input { only: alone.clone().or(input.only.clone()), ..input.clone() });
                let of = heard.get().iter().find(|h| h.at == format!("target/{}", engine_dir(run, at, alone.is_some())))?;
                (ask.files.iter().all(|(_, text)| *text == of.program) && of.took <= ask.limit.0).then(|| Engines::read(job, run, &of.ended))
            };
            let mut found = match answer(None) { None => continue, Some(Err(unread)) => { work.errors.push(RunError(unread.0)); continue } Some(Ok(found)) => found };
            let (was_asked, mut agrees) = asked(&input, &mut found);
            if !was_asked { agrees = read_again(&found, &input).and_then(|x| answer(Some(x))).is_some_and(|second| second.is_ok_and(|s| s.record.evidence == found.record.evidence)); }
            self.admit(n, found.clone());
            if let (true, Evidence::Refuted { witness }) = (agrees, found.record.evidence) { self.confirm(n, job.job.claim.clone(), witness); }
        }
        Ok(work)
    }
    fn admit(&mut self, n: usize, found: Found) { self.state.runs[n].found.value.push(found); }
    /// A counterexample was run again, and failed again. Until then it is unresolved.
    fn confirm(&mut self, n: usize, claim: ClaimId, input: Vec<u8>) { self.state.runs[n].confirmed.value.push((claim, input)); }
    /// The last engine has ended. Nothing but the phase of the run moves.
    fn complete(&mut self, n: usize, work: Result<Work, String>, status: u8) {
        let green = self.end(n, work) && status == 0;
        self.state.runs[n].phase = if green { Phase::Passed } else { Phase::Failed };
    }
    /// The time of the run is over, or the server ended it. What it found is kept.
    fn stop(&mut self, n: usize, work: Result<Work, String>) { self.end(n, work); self.state.runs[n].phase = Phase::Stopped; }
    /// What the tool of the base makes of the records that were admitted. Is it green?
    fn end(&mut self, n: usize, work: Result<Work, String>) -> bool {
        let g = &mut self.state.runs[n];
        let read = work.and_then(|mut work| {
            work.found = g.found.get().iter().map(|f| (f.clone(), false)).collect();
            work.unresolved = g.found.get().iter().filter_map(|f| match &f.record.evidence { Evidence::Refuted { witness } => Some((f.record.job.claim.clone(), witness.clone())), _ => None }).filter(|x| !g.confirmed.get().contains(x)).collect();
            let green = work.settle::<Right>().is_ok();
            let manifest = work.derived().ok_or("the tree has no manifest")?;
            g.errors = work.errors;
            Ok(Reading { facts: work.facts.ok_or("no facts")?, claims: work.claims, manifest, rows: work.failed, green })
        });
        match read {
            Ok(read) => { let green = read.green; g.read = Some(By::made(read)); green }
            Err(why) => { g.errors.push(RunError(why)); false }
        }
    }

    /// **The report of a run against the baseline of now**, or why there is none. The entry that the tool of the candidate says and the tool of
    /// the server does not, or the other way, is a reason for none.
    pub fn report(&self, n: usize) -> Result<Report, String> {
        let g = &self.state.runs[n];
        let (Some(read), Some(says)) = (&g.read, &g.says) else { return Err("the run has no manifest".into()) };
        let (old, new) = (&read.get().manifest, says.get().as_ref().map_err(String::clone)?);
        if let Some(k) = old.keys().chain(new.keys()).find(|k| old.get(k) != new.get(k)) { return Err(format!("the two tools differ at {}", k.name())) }
        if let Some((pin, _)) = pinned(self.files(g.commit))?.iter().find(|(pin, h)| old.get(&pin.key()) != Some(&Entry::Fixed(**h))) { return Err(format!("the server reads another pin of the {}", pin.name())) }
        let tree = Tree { facts: &read.get().facts, claims: &read.get().claims };
        Ok(Report { looser: against(&self.state.baseline, read)?, listed: self.ledger().get().listed(tree, old) })
    }
    /// What of it the owner has not read. What was read in the ledger is settled there, so it is not on the list.
    pub fn unread(&self, n: usize) -> Result<Report, String> {
        let Report { looser, listed } = self.report(n)?;
        let (commit, base) = (self.state.runs[n].commit, self.state.baseline.run);
        let known = |k: &String| self.state.reads.iter().any(|r| (r.commit, r.base) == (commit, base) && r.looser.contains(k));
        Ok(Report { looser: looser.into_iter().filter(|k| !known(k)).collect(), listed })
    }
    /// **What a merge and a release both ask of a run.** It was green. Each old input that the ledger asks for now was run in it. And its
    /// count, made here and now, is 0, or the owner has read what is in it. `Server.acceptable`.
    fn acceptable(&self, n: usize) -> Result<&Reading, String> {
        let g = &self.state.runs[n];
        let (Phase::Passed, Some(read)) = (g.phase, &g.read) else { return Err("the run did not pass".into()) };
        let asks = |book: &By<Server, Book>| book.get().replays(Tree { facts: &read.get().facts, claims: &read.get().claims });
        let ran = asks(&g.again);
        if !asks(&self.ledger()).iter().all(|job| ran.contains(job)) { return Err("the ledger asks for an input that this run did not have".into()) }
        match self.unread(n)?.count() { 0 => Ok(read.get()), left => Err(format!("{left} things that the owner has not read")) }
    }
    /// The owner has read the report of this run as it is now.
    pub fn acknowledge(&mut self, n: usize) -> Result<Report, String> {
        if self.state.runs[n].phase != Phase::Passed { return Err("the run did not pass".into()) }
        let (report, commit) = (self.report(n)?, self.state.runs[n].commit);
        let listed = self.ledger().get().entries.iter().filter(|r| report.listed.contains(&r.entry.what)).map(|r| r.entry.clone()).collect();
        self.state.reads.push(Read { commit, base: self.state.baseline.run, looser: report.looser.clone(), listed });
        Ok(report)
    }
    /// **The one act that moves the baseline**: the commit of this run, which is the merged result, is accepted on the main line. A run is merged
    /// once, so what the owner read of one merge is not taken for the next.
    pub fn merge(&mut self, n: usize) -> Result<(), String> {
        if self.state.merged.contains(&n) { return Err("the run was merged".into()) }
        let manifest = files::write_manifest(&self.acceptable(n)?.manifest);
        self.state.merged.push(n);
        self.state.baseline = Baseline { run: Some(n), commit: Some(self.state.runs[n].commit), manifest };
        Ok(())
    }
    /// A release is a tag on a commit that was the baseline, after a run of it at the last tier. It moves nothing.
    pub fn release(&mut self, n: usize) -> Result<(), String> {
        let (commit, tier) = (self.state.runs[n].commit, self.state.runs[n].tier);
        if tier != Tier::D { return Err("the run was not at the last tier".into()) }
        if !self.state.merged.iter().any(|m| self.state.runs[*m].commit == commit) { return Err("the commit was never the baseline".into()) }
        if self.state.tagged.contains(&n) { return Err("the run was released".into()) }
        self.acceptable(n)?;
        self.state.tagged.push(n);
        Ok(())
    }
    /// The ref that the server writes, which a run away from it fetches.
    pub fn base_ref(&self) -> Option<Vec<u8>> {
        let Baseline { commit, manifest, .. } = &self.state.baseline;
        commit.map(|of| files::write_base(&format!("commit {of}"), manifest))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::site::files_of;
    const TOOL: &str = "3.0.0-sketch";
    fn with(from: &str, to: &str) -> Files {
        let mut files = same();
        let text = files.get_mut("tauten.toml").unwrap();
        assert_eq!(text.matches(from).count(), 1, "{from}");
        *text = text.replace(from, to);
        files
    }
    fn same() -> Files { files_of("draft") }
    /// A test of the product is no part of the unit that is judged.
    #[test]
    fn the_sources_are_those_of_the_unit() {
        let mut files = same();
        files.insert("tests/more.rs".into(), "fn f() {}".into());
        assert_eq!(sources(&files).into_keys().collect::<Vec<_>>(), same().into_keys().filter(|p| p.ends_with(".rs")).collect::<Vec<_>>());
    }
    #[test]
    fn a_policy_without_each_pin_is_refused() {
        let why = |files: Files| pinned(&files).unwrap_err();
        assert_eq!(pinned(&same()).unwrap().len(), Pin::ALL.len());
        assert_eq!(why(Files::new()), "no tauten.toml");
        assert_eq!(why(with("tauten = \"3.0.0-sketch\"", "tauten = 3")), "no pin for the tool");
        assert_eq!(why(with("toolchain = \"1.98.0\"", "")), "no pin for the toolchain");
        assert_eq!(why(with("kernel = \"kernel-1\"", "")), "no pin for the engine kernel");
        assert_eq!(why(with("kernel = \"kernel-1\"", "kernel = 1")), "no pin for the engine kernel");
        assert_eq!(why(with("[engines]", "[motors]")), "no table of engines");
        assert_eq!(why(with("[engines]", "[engines]\ntoolchain = \"1.98.0\"")), "no engine is called `toolchain`");
    }
    #[test]
    fn what_is_started_is_a_released_tool_at_a_tier_of_the_server() {
        let mut m = Machine::open(&[TOOL], vec![same(), with(TOOL, "other")], Baseline::first());
        assert!(m.start(1, Tier::D).is_err());
        assert_eq!(Tier::ALL.map(|t| m.start(0, t).is_ok()), [false, false, true, true]);
    }
    /// A run of the machine, with these manifests in place of those that it made.
    fn ended(files: Files, read: Manifest, says: Manifest) -> Machine {
        let mut m = Machine::open(&[TOOL], vec![files], Baseline::first());
        let n = m.start(0, Tier::D).unwrap();
        let facts = m.facts(0).unwrap();
        let g = &mut m.state.runs[n];
        g.read = Some(By::made(Reading { facts, claims: vec![], manifest: read, rows: vec![], green: true }));
        (g.says, g.phase) = (Some(By::made(Ok(says))), Phase::Passed);
        m
    }
    fn pins() -> Manifest { pinned(&same()).unwrap().into_iter().map(|(p, h)| (p.key(), Entry::Fixed(h))).collect() }
    /// The tool of the server and the server itself read one file. Were they to read two pins, there is no number.
    #[test]
    fn the_server_and_its_tool_read_the_same_pins() {
        let report = |read: Manifest| ended(same(), read.clone(), read).report(0);
        assert_eq!(report(pins()).map(|r| r.count()), Ok(0));
        for pin in Pin::ALL {
            let mut read = pins();
            read.insert(pin.key(), Entry::Fixed(hash_of(&"other")));
            assert_eq!(report(read), Err(format!("the server reads another pin of the {}", pin.name())));
        }
    }
    /// What only one tool says is a difference, whichever of them says it.
    #[test]
    fn two_tools_say_the_same_entries() {
        let more = || { let mut m = pins(); m.insert(crate::manifest::key(crate::manifest::About::Seconds, "a"), Entry::Seconds(1)); m };
        let differ = |read: Manifest, says: Manifest| ended(same(), read, says).report(0).is_err();
        assert_eq!((differ(pins(), pins()), differ(pins(), more()), differ(more(), pins())), (false, true, true));
    }
}
