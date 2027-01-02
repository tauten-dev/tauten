//! What the build server keeps of a run that did not see everything met, and what a later run does with it, after
//! `Spec3.Ledger` in `lean/Spec3/P07Ledger.lean`.
use crate::claims::Claim;
use crate::engines;
use crate::manifest::{About, Entry, EntryKey, Manifest, at_least, promised};
use sketch_facts::{UnitFacts, hash_of};
use std::collections::BTreeMap;
use tauten::design::{Data, verdict::{ClaimId, Evidence, Hash256, Job, Plan, Record}};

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
/// The owner acknowledged the list of a qualified commit. `code`: what each claim was about there.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Data)]
pub struct Ack { pub code: BTreeMap<String, Hash256>, pub list: Vec<Failed> }
/// `Ledger.Book`.
#[derive(Debug, Clone, Default, PartialEq, Eq, Hash, Data)]
pub struct Book { pub entries: Vec<Failed>, pub acks: Vec<Ack> }

/// The function of a claim with everything that it reaches.
pub fn code(facts: &UnitFacts, claim: &ClaimId) -> Option<Hash256> { facts.items.contains_key(&claim.subject).then(|| hash_of(&facts.cone([claim.subject.as_str()]))) }
fn refuted_by(e: &Evidence) -> Option<&Vec<u8>> { match e { Evidence::Refuted { witness } => Some(witness), Evidence::Held { .. } => None } }

/// **What a run did not see met**: `Ledger.kept`. It is asked for when the run has a plan, after each counterexample and at
/// the end, with the records that there are; nothing says how the run ended. `unresolved`: the inputs that did not fail again.
pub fn kept(claims: &[Claim], owed: &[tauten::design::verdict::Obligation], facts: &UnitFacts, plan: &Plan, records: &[&Record], unresolved: &[(ClaimId, Vec<u8>)]) -> Vec<Failed> {
    let mut all = vec![];
    for (claim, owed) in claims.iter().zip(owed) {
        let of = || records.iter().filter(|r| r.job.claim == claim.id);
        let found: Vec<Failure> = of().filter_map(|r| refuted_by(&r.evidence)).map(|w| if unresolved.contains(&(claim.id.clone(), w.clone())) { Failure::Unresolved(w.clone()) } else { Failure::Refuted(w.clone()) }).collect();
        let answered = |job: &Job| {
            let mut of = of().filter(|r| r.job == *job);
            of.next().is_some_and(|first| of.all(|other| other == first))
        };
        let silent = plan.jobs.iter().filter(|p| p.job.claim == claim.id && !answered(&p.job)).map(|p| Failure::Unanswered(p.job.clone()));
        let met = !matches!(owed.minimum, tauten::design::verdict::Minimum::Need { .. }) || of().any(|r| tauten::design::verdict::meets(&r.evidence, &owed.minimum));
        let mut failures: Vec<Failure> = found.into_iter().chain(silent).collect();
        if failures.is_empty() && !met { failures.push(Failure::Unmet); }
        let Some(code) = code(facts, &claim.id) else { continue };
        let (promise, tasks) = promised(claim);
        all.extend(failures.into_iter().map(|failure| Failed { run: plan.header.run.bytes(), what: What { claim: claim.id.clone(), promise: promise.clone(), tasks: tasks.clone(), code, failure } }));
    }
    all
}

/// The input as an expression of the claim's own types, if the claim of this tree can be asked about it. A claim about a case
/// is asked about the input of that case, so it accepts an older one only while it is the same claim. `Ledger.Tree.accepts`.
pub fn accepts(facts: &UnitFacts, claims: &[Claim], e: &What) -> Option<String> {
    let Failure::Refuted(witness) = &e.failure else { return None };
    let claim = claims.iter().find(|c| c.id == e.claim)?;
    if claim.id.kind != "law" && promised(claim).0 != e.promise { return None }
    engines::input(&claim.id.subject, &facts.cone([claim.id.subject.as_str()]), witness)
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
    pub fn binding(&self, tree: Tree) -> Vec<&Failed> { self.entries.iter().filter(|e| !self.settled(tree, e)).collect() }
    /// The counterexamples to run again, each once: the claim, the text of the input, and the input as an expression.
    /// `Ledger.Book.replays`.
    pub fn replays(&self, tree: Tree) -> Vec<(ClaimId, Vec<u8>, String)> {
        let mut all: Vec<(ClaimId, Vec<u8>, String)> = vec![];
        for e in self.binding(tree) {
            let (Failure::Refuted(witness), Some(input)) = (&e.what.failure, accepts(tree.facts, tree.claims, &e.what)) else { continue };
            let job = (e.what.claim.clone(), witness.clone(), input);
            if !all.contains(&job) { all.push(job); }
        }
        all
    }
    /// What the candidate parted from, each once. `Ledger.Book.listed`. Nothing is excused: to run an input under the statement
    /// of its entry needs that statement built with this tree, and this skeleton does not.
    pub fn listed(&self, tree: Tree, now: &Manifest) -> Vec<What> {
        let mut all: Vec<What> = vec![];
        for e in self.binding(tree) {
            let at = |about| now.get(&EntryKey { about, subject: e.what.claim.name() });
            let keeps = |about, old: &Entry| at(about).is_some_and(|c| at_least(c, old));
            // An input that nobody can run again excuses nobody.
            let accepted = match &e.what.failure { Failure::Refuted(_) => accepts(tree.facts, tree.claims, &e.what).is_some(), Failure::Unresolved(_) => false, Failure::Unanswered(_) | Failure::Unmet => true };
            let parted = !keeps(About::Promise, &e.what.promise) || !keeps(About::Tasks, &e.what.tasks) || !accepted;
            if parted && !all.contains(&e.what) { all.push(e.what.clone()); }
        }
        all
    }
}
