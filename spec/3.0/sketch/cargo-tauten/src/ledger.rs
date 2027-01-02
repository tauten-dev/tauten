//! What the build server keeps of a run that did not see everything met, and what a later run does with it, after
//! `Spec3.Ledger` in `lean/Spec3/P07Server.lean`.
use crate::claims::Claim;
use crate::engines;
use crate::manifest::{About, Entry, EntryKey, Manifest, at_least, no_higher, promised};
use crate::policy::Tier;
use sketch_facts::{UnitFacts, hash_of};
use std::collections::BTreeMap;
use tauten::design::{Data, verdict::{ClaimId, Evidence, Green, Hash256, Job, Minimum, Obligation, Plan, Reason, RunError, ValidRecord, Verdict, meets, verdict}};

/// `Judge.Failure`.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Data)]
pub enum Failure {
    /// The input, as `witness` writes it. It was read back and failed again.
    Refuted(Vec<u8>),
    /// The input could not be read back, or did not fail again.
    Unresolved(Vec<u8>),
    /// This job about the claim has no conclusion, or two that differ.
    Unanswered(Job),
    /// Every job has a conclusion, and too little was shown.
    Unmet,
}
/// What was not met: the claim by its name, all that was promised for it, its tasks, and the code that it is about.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Data)]
pub struct What { pub claim: ClaimId, pub promise: Entry, pub tasks: Entry, pub code: Hash256, pub failure: Failure }
/// `Ledger.Entry`: with the run that it is from.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Data)]
pub struct Failed { pub run: [u8; 16], pub what: What }
/// An entry with the tier that failed and the minimum that was asked for there. `Server.Row`.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Data)]
pub struct Row { pub tier: Tier, pub asked: Minimum, pub entry: Failed }
/// The owner acknowledged the list of a qualified commit. `code`: what each claim was about there.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Data)]
pub struct Ack { pub code: BTreeMap<String, Hash256>, pub list: Vec<Failed> }
/// `Ledger.Book`.
#[derive(Debug, Clone, Default, PartialEq, Eq, Hash, Data)]
pub struct Book { pub entries: Vec<Row>, pub acks: Vec<Ack> }

/// The function of a claim with everything that it reaches.
pub fn code(facts: &UnitFacts, claim: &ClaimId) -> Option<Hash256> { facts.items.contains_key(&claim.subject).then(|| hash_of(&facts.cone([claim.subject.as_str()]))) }
fn refuted_by(e: &Evidence) -> Option<&Vec<u8>> { match e { Evidence::Refuted { witness } => Some(witness), Evidence::Held { .. } => None } }

/// One tier of a run: what it owes, its jobs, and the records that they have.
pub struct Part { pub tier: Tier, pub owed: Vec<Obligation>, pub plan: Plan, pub records: Vec<ValidRecord> }
/// What a run did not see met: at which tier, the claim, the minimum that the tier asks for, and how it was not met. `Judge.Tiers.Missed`.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Data)]
pub struct Missed { pub tier: Tier, pub claim: ClaimId, pub asked: Minimum, pub failure: Failure }
/// Of one tier. `Judge.failures`.
fn failures(part: &Part) -> Vec<Missed> {
    let mut all = vec![];
    for owed in &part.owed {
        let of = || part.records.iter().map(ValidRecord::record).filter(|r| r.job.claim == owed.claim);
        let found = of().filter_map(|r| refuted_by(&r.evidence)).map(|w| Failure::Refuted(w.clone()));
        let answered = |job: &Job| {
            let mut of = of().filter(|r| r.job == *job);
            of.next().is_some_and(|first| of.all(|other| other == first))
        };
        let silent = part.plan.jobs.iter().filter(|p| p.job.claim == owed.claim && !answered(&p.job)).map(|p| Failure::Unanswered(p.job.clone()));
        let met = !matches!(owed.minimum, Minimum::Need { .. }) || of().any(|r| meets(&r.evidence, &owed.minimum));
        let mut failures: Vec<Failure> = found.chain(silent).collect();
        if failures.is_empty() && !met { failures.push(Failure::Unmet); }
        all.extend(failures.into_iter().map(|failure| Missed { tier: part.tier, claim: owed.claim.clone(), asked: owed.minimum.clone(), failure }));
    }
    all
}
/// **The verdict of a run, and what it leaves for the ledger.** One function gives both, and at each tier both are of the same obligations,
/// the same jobs and the same records. The parts are the tiers up to that of the run, which is the last. `Judge.Tiers.outcomeAt`.
pub fn outcome(parts: &[Part], errors: &[RunError]) -> (Result<Green, Vec<(Tier, Reason)>>, Vec<Missed>) {
    let (mut green, mut red) = (None, vec![]);
    for part in parts {
        match verdict(&part.plan, &part.owed, &part.records, errors) { Verdict::Green(of) => green = Some(of), Verdict::Red(why) => red.extend(why.into_iter().map(|r| (part.tier, r))) }
    }
    (green.filter(|_| red.is_empty()).ok_or(red), parts.iter().flat_map(failures).collect())
}
/// The entries for what a run did not see met. It is asked for when the run has a plan, after each counterexample and at the end;
/// nothing says how the run ended. `unresolved`: the inputs that did not fail again, or that were not run again yet. `Server.Going.rows`.
pub fn kept(run: [u8; 16], claims: &[Claim], facts: &UnitFacts, missed: Vec<Missed>, unresolved: &[(ClaimId, Vec<u8>)]) -> Vec<Row> {
    missed.into_iter().filter_map(|Missed { tier, claim, asked, failure }| {
        let (promise, tasks) = promised(claims.iter().find(|c| c.id == claim)?);
        let code = code(facts, &claim)?;
        let failure = match failure { Failure::Refuted(w) if unresolved.contains(&(claim.clone(), w.clone())) => Failure::Unresolved(w), other => other };
        Some(Row { tier, asked, entry: Failed { run, what: What { claim, promise, tasks, code, failure } } })
    }).collect()
}

/// The input as an expression of the claim's own types, if the claim of this tree can be asked about it. A claim about a case
/// is asked about the input of that case, so it accepts an older one only while it is the same claim. `Ledger.Tree.accepts`.
pub fn accepts(facts: &UnitFacts, claims: &[Claim], e: &What) -> Option<String> {
    let Failure::Refuted(witness) = &e.failure else { return None };
    let claim = claims.iter().find(|c| c.id == e.claim)?;
    if claim.id.kind != "law" && promised(claim).0 != e.promise { return None }
    engines::input(&claim.id.subject, &facts.table([claim.id.subject.as_str()]), witness)
}

/// What the candidate is, for the ledger.
#[derive(Clone, Copy)]
pub struct Tree<'a> { pub facts: &'a UnitFacts, pub claims: &'a [Claim] }
impl Book {
    /// `Ledger.settled`.
    fn settled(&self, tree: Tree, e: &Failed) -> bool {
        let now = code(tree.facts, &e.what.claim);
        self.acks.iter().any(|a| a.list.contains(e) && (now != Some(e.what.code) || a.code.get(&e.what.claim.name()) == Some(&e.what.code)))
    }
    /// `Ledger.Book.binding`. Nobody asks where the commit of an entry is.
    pub fn binding(&self, tree: Tree) -> Vec<&Row> { self.entries.iter().filter(|r| !self.settled(tree, &r.entry)).collect() }
    /// The counterexamples to run again, each once: the claim, the text of the input, and the input as an expression.
    /// `Ledger.Book.replays`.
    pub fn replays(&self, tree: Tree) -> Vec<(ClaimId, Vec<u8>, String)> {
        let mut all: Vec<(ClaimId, Vec<u8>, String)> = vec![];
        for Row { entry: e, .. } in self.binding(tree) {
            let (Failure::Refuted(witness), Some(input)) = (&e.what.failure, accepts(tree.facts, tree.claims, &e.what)) else { continue };
            let job = (e.what.claim.clone(), witness.clone(), input);
            if !all.contains(&job) { all.push(job); }
        }
        all
    }
    /// What the candidate parted from, or asks less for than the tier that failed, each once. `Ledger.Book.listed`. Nothing is excused: to run an input under the statement
    /// of its entry needs that statement built with this tree, and this skeleton does not.
    pub fn listed(&self, tree: Tree, now: &Manifest) -> Vec<What> {
        let mut all: Vec<What> = vec![];
        for Row { tier, asked, entry: e } in self.binding(tree) {
            let at = |about| now.get(&EntryKey { about, subject: e.what.claim.name() });
            let keeps = |about, old: &Entry| at(about).is_some_and(|c| at_least(c, old));
            // An input that nobody can run again excuses nobody.
            let accepted = match &e.what.failure { Failure::Refuted(_) => accepts(tree.facts, tree.claims, &e.what).is_some(), Failure::Unresolved(_) => false, Failure::Unanswered(_) | Failure::Unmet => true };
            let parted = !keeps(About::Promise, &e.what.promise) || !keeps(About::Tasks, &e.what.tasks) || !accepted || !tree.claims.iter().any(|c| c.id == e.what.claim && no_higher(asked, &c.minimum(*tier)));
            if parted && !all.contains(&e.what) { all.push(e.what.clone()); }
        }
        all
    }
}
