//! The verdict kernel with the signatures of page 06 lines 29-38, and the definition of w06:47-62.
use std::collections::BTreeSet;
use tauten::{named_only::{Coverage, Digest}, page01::Header, page06::{ClaimId, Evidence, Obligation, Record}};

#[derive(Debug, Clone, PartialEq, Eq)]
#[tauten::plain("the digests a policy pins")]
pub struct Pins(pub BTreeSet<Digest>);
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Policy { pub minimum: Evidence, pub pinned: Pins, pub proved_meets_verified: bool }
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RunError { ReaderFailed, NoFacts, EngineFailed(ClaimId), BadRecord, TreeChanged }
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Reason { NothingOwed, Error(RunError), Refuted(ClaimId), NotShown(ClaimId) }
#[derive(Debug, PartialEq, Eq)]
pub enum Verdict { Green(Green), Red(Vec<Reason>) }
#[derive(Debug, PartialEq, Eq)]
pub struct Green(());

pub fn verdict(policy: &Policy, owed: &[Obligation], records: &[Record], errors: &[RunError]) -> Verdict {
    let mut reasons: Vec<Reason> = errors.iter().cloned().map(Reason::Error).collect();
    if owed.is_empty() { reasons.push(Reason::NothingOwed); }
    for o in owed {
        let shown = || records.iter().filter(|r| r.claim == o.claim).map(|r| &r.evidence);
        if shown().any(|e| matches!(e, Evidence::Refuted(_))) {
            reasons.push(Reason::Refuted(o.claim.clone()));
        } else if o.minimum != Evidence::Unchecked && !shown().any(|e| *e != Evidence::Unchecked && at_least(policy, &o.minimum, e)) {
            reasons.push(Reason::NotShown(o.claim.clone()));
        }
    }
    if reasons.is_empty() { Verdict::Green(Green(())) } else { Verdict::Red(reasons) }
}

pub fn at_least(policy: &Policy, minimum: &Evidence, shown: &Evidence) -> bool {
    use Evidence::*;
    let rank = |e: &Evidence| match e { Refuted(_) => 0, Unchecked => 1, Stated => 2, Held { .. } => 3 };
    let (Held { cover: m, assumes: a }, Held { cover: s, assumes: b }) = (minimum, shown) else { return rank(minimum) <= rank(shown) };
    let covers = match (m, s) {
        (_, Coverage::All) => true,
        (Coverage::Sampled { n, generator }, Coverage::Sampled { n: k, generator: g }) => n <= k && generator == g,
        // w04:57 needs the size of the generator, which `Coverage` cannot say.
        (Coverage::Sampled { .. }, Coverage::Bounded(_)) | (Coverage::All, _) | (Coverage::Bounded(_), Coverage::Sampled { .. }) => false,
        (Coverage::Bounded(x), Coverage::Bounded(y)) => x <= y,
    };
    let fewer = b.0.iter().all(|x| a.0.contains(x));
    covers && (fewer || (policy.proved_meets_verified && a.0 == ["verifier"] && b.0 == ["proof kernel"]))
}

/// w06:39, in three parts: the key, the pin, and this run's header. `Record` has no key (T-07), so the first part is
/// not here. `verdict` does not take the run's header, so this has to be called before it, by whoever remembers.
pub fn valid(run: &Header, policy: &Policy, record: &Record) -> bool { policy.pinned.0.contains(&record.engine) && record.header == *run }

#[cfg(test)]
mod tests {
    use super::*;
    use tauten::named_only::{AssumptionSet, ClaimKind, Hash256, SubjectKey};

    fn claim() -> ClaimId { ClaimId { kind: ClaimKind("law"), subject: SubjectKey("f".into()), statement: Hash256([0; 32]) } }
    fn header() -> Header { Header { schema: 1, tree: Hash256([1; 32]), toolchain: "t".into(), target: "x".into(), cfg: vec![], overflow_checks: true, nonce: [7; 16] } }
    fn policy() -> Policy { Policy { minimum: Evidence::Stated, pinned: Pins([Digest([9; 32])].into()), proved_meets_verified: true } }

    /// T-06. w04:75: a `stated` record "is written by tauten's derivation; no engine writes it". w06:39: a record is
    /// valid when its engine is a pinned digest. `Record.engine` is a `Digest`, so the derivation has to name one.
    #[test]
    fn a_stated_record_is_valid_only_if_it_names_an_engine_that_did_not_write_it() {
        let owed = [Obligation { claim: claim(), minimum: Evidence::Stated }];
        let by = |engine| Record { claim: claim(), evidence: Evidence::Stated, engine, header: header() };
        let (derivation, engine) = (by(Digest([0; 32])), by(Digest([9; 32])));
        let colour = |r: Record| { let all: Vec<_> = [r].into_iter().filter(|r| valid(&header(), &policy(), r)).collect(); verdict(&policy(), &owed, &all, &[]) };
        assert_eq!(colour(derivation), Verdict::Red(vec![Reason::NotShown(claim())]));
        assert!(matches!(colour(engine), Verdict::Green(_)));
    }
    #[test]
    fn the_ranked_pair_and_no_other() {
        let held = |who| Evidence::Held { cover: Coverage::All, assumes: AssumptionSet(vec![who]) };
        assert!(at_least(&policy(), &held("verifier"), &held("proof kernel")));
        assert!(!at_least(&policy(), &held("proof kernel"), &held("verifier")));
    }
}
