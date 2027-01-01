//! Claims, jobs, records and the verdict. This crate depends on nothing: the header and the hash are its own types, and
//! the facts use them. What the function has to satisfy is on wiki page 6; this is its shape, with a body so that the
//! skeletons run.
use super::program::RunId;
use std::collections::BTreeSet;
use tauten_iface_macros::Data;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Data)]
pub struct Hash256(pub [u8; 32]);
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Data)]
pub struct ClaimId { pub kind: String, pub subject: String, pub statement: Hash256 }

/// What one run is about. Every record is tied to it.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Data)]
pub struct Header { pub schema: u32, pub tree: Hash256, pub toolchain: String, pub target: String, pub cfg: Vec<String>, pub run: RunId }

/// An engine that the tree pins by its digest, or the running tool, which no tree can pin.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Data)]
pub enum Issuer { Engine(Hash256), Tool }
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Data)]
pub enum Base { Rule, Sampler, Explorer, Verifier, Kernel }
#[derive(Debug, Clone, PartialEq, Eq, Hash, Data)]
pub enum Coverage {
    /// At least one drawn input. Two draws compare only with one generator and one seed.
    Sampled { n: u64, generator: Hash256, seed: u64 },
    /// Every input up to a size, with the finite set of values used for each scalar type named, and printed.
    Bounded { size: u64, domain: Hash256 },
    /// These runs, by name.
    Replayed(BTreeSet<Hash256>),
    All,
}
impl Coverage {
    /// By inclusion of what was covered, never by a count over different things.
    pub fn includes(&self, asked: &Coverage) -> bool {
        use Coverage::*;
        match (self, asked) {
            (Sampled { n: 0, .. }, _) | (_, Sampled { n: 0, .. }) => false,
            (All, _) => true,
            (Sampled { n, generator, seed }, Sampled { n: m, generator: g, seed: s }) => (generator, seed) == (g, s) && n >= m,
            (Bounded { size, domain }, Bounded { size: s, domain: d }) => domain == d && size >= s,
            (Replayed(runs), Replayed(wanted)) => runs.is_superset(wanted),
            _ => false,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Data)]
pub enum Evidence { Refuted { witness: Vec<u8> }, Held { cover: Coverage, base: Base, assumes: BTreeSet<String> } }
/// A refutation is no minimum, by type.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Data)]
pub enum Minimum { Waived, Structural, Need { cover: Coverage, bases: BTreeSet<Base>, assumes: BTreeSet<String> } }
#[derive(Debug, Clone, PartialEq, Eq, Hash, Data)]
pub struct Obligation { pub claim: ClaimId, pub minimum: Minimum }

/// Two draws of one sampler for one claim are two jobs, and each has to end.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Data)]
pub struct Job { pub claim: ClaimId, pub issuer: Issuer, pub draw: u32, pub configuration: Hash256, pub purpose: Purpose }
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Data)]
pub enum Purpose { Show, FreshDraw, Replay }
/// A job with what its record may say: the hash of the engine's whole input, the one base, and a coverage that the record
/// may not exceed.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Data)]
pub struct Planned { pub job: Job, pub key: Hash256, pub base: Base, pub most: Coverage }
/// Fixed before any engine starts.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Data)]
pub struct Plan { pub header: Header, pub jobs: Vec<Planned> }

/// What an adapter read from an engine, or what a file held. It counts for nothing.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Data)]
pub struct Record { pub job: Job, pub key: Hash256, pub header: Header, pub evidence: Evidence }
/// A record that fits a job of this run. Only [`validate`] makes one.
#[derive(Debug, PartialEq, Eq, Hash, Data)]
pub struct ValidRecord(Record);
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Data)]
pub enum Invalid { AnotherRun, NoSuchJob, AnotherKey, AnotherBase, TooMuch }

pub fn validate(plan: &Plan, record: Record) -> Result<ValidRecord, Invalid> {
    if record.header != plan.header { return Err(Invalid::AnotherRun) }
    let job = plan.jobs.iter().find(|p| p.job == record.job).ok_or(Invalid::NoSuchJob)?;
    if job.key != record.key { return Err(Invalid::AnotherKey) }
    if let Evidence::Held { cover, base, .. } = &record.evidence {
        if *base != job.base { return Err(Invalid::AnotherBase) }
        if !job.most.includes(cover) { return Err(Invalid::TooMuch) }
    }
    Ok(ValidRecord(record))
}

/// The right to end a check with status 0, for one run over one tree.
#[derive(Debug, PartialEq, Eq, Hash, Data)]
pub struct Green { run: RunId, tree: Hash256 }
impl Green {
    pub(super) fn of(&self) -> RunId { self.run }
    pub fn tree(&self) -> Hash256 { self.tree }
}
#[derive(Debug, PartialEq, Eq)]
pub enum Verdict { Green(Green), Red(Vec<Reason>) }
/// An engine that crashed or ran out of its budget is one of these, and not a record.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Data)]
pub struct RunError(pub String);
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Reason { Error(RunError), NothingAskedFor, NotOfThisRun(Job), NotConcluded(Job), Conflict(Job), Refuted(ClaimId), NotShown(ClaimId) }

pub fn verdict(plan: &Plan, owed: &[Obligation], records: &[ValidRecord], errors: &[RunError]) -> Verdict {
    let mut red: Vec<Reason> = errors.iter().cloned().map(Reason::Error).collect();
    red.extend(records.iter().filter(|r| r.0.header != plan.header).map(|r| Reason::NotOfThisRun(r.0.job.clone())));
    for p in &plan.jobs {
        let mut of = records.iter().filter(|r| r.0.job == p.job);
        match of.next() {
            None => red.push(Reason::NotConcluded(p.job.clone())),
            Some(first) => if of.any(|other| other != first) { red.push(Reason::Conflict(p.job.clone())) },
        }
    }
    if owed.iter().all(|o| o.minimum == Minimum::Waived) { red.push(Reason::NothingAskedFor); }
    for o in owed {
        let shown = || records.iter().filter(|r| r.0.job.claim == o.claim).map(|r| &r.0.evidence);
        if shown().any(|e| matches!(e, Evidence::Refuted { .. })) { red.push(Reason::Refuted(o.claim.clone())); }
        else if !matches!(o.minimum, Minimum::Waived | Minimum::Structural) && !shown().any(|e| meets(e, &o.minimum)) { red.push(Reason::NotShown(o.claim.clone())); }
    }
    if red.is_empty() { Verdict::Green(Green { run: plan.header.run, tree: plan.header.tree }) } else { Verdict::Red(red) }
}
pub fn meets(shown: &Evidence, asked: &Minimum) -> bool {
    match (shown, asked) {
        (Evidence::Held { cover, base, assumes }, Minimum::Need { cover: wanted, bases, assumes: allowed }) => cover.includes(wanted) && bases.contains(base) && assumes.is_subset(allowed),
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::design::program::RunId;

    fn claim() -> ClaimId { ClaimId { kind: "law".into(), subject: "f".into(), statement: Hash256([0; 32]) } }
    fn header(run: u8) -> Header { Header { schema: 1, tree: Hash256([1; 32]), toolchain: "t".into(), target: "x".into(), cfg: vec![], run: RunId::numbered(run) } }
    fn sampled(n: u64) -> Coverage { Coverage::Sampled { n, generator: Hash256([2; 32]), seed: 7 } }
    fn held(n: u64) -> Evidence { Evidence::Held { cover: sampled(n), base: Base::Sampler, assumes: BTreeSet::new() } }
    fn planned(draw: u32) -> Planned {
        let job = Job { claim: claim(), issuer: Issuer::Engine(Hash256([9; 32])), draw, configuration: Hash256([3; 32]), purpose: Purpose::Show };
        Planned { job, key: Hash256([4; 32]), base: Base::Sampler, most: sampled(1000) }
    }
    fn plan(draws: u32) -> Plan { Plan { header: header(1), jobs: (0..draws).map(planned).collect() } }
    fn need(n: u64) -> Vec<Obligation> { vec![Obligation { claim: claim(), minimum: Minimum::Need { cover: sampled(n), bases: [Base::Sampler].into(), assumes: BTreeSet::new() } }] }
    fn record(draw: u32, evidence: Evidence) -> Record { let p = planned(draw); Record { job: p.job, key: p.key, header: header(1), evidence } }
    fn judge(draws: u32, owed: &[Obligation], read: Vec<Record>) -> Verdict {
        let records: Vec<_> = read.into_iter().map(|r| validate(&plan(draws), r).unwrap()).collect();
        verdict(&plan(draws), owed, &records, &[])
    }

    #[test]
    fn green_when_every_job_ended_and_everything_owed_is_shown() {
        assert!(matches!(judge(1, &need(1000), vec![record(0, held(1000))]), Verdict::Green(_)));
        assert_eq!(judge(1, &need(1000), vec![record(0, held(999))]), Verdict::Red(vec![Reason::NotShown(claim())]));
        let refuted = Evidence::Refuted { witness: vec![1] };
        assert_eq!(judge(2, &need(10), vec![record(0, held(1000)), record(1, refuted.clone())]), Verdict::Red(vec![Reason::Refuted(claim())]));
        let two = judge(1, &need(10), vec![record(0, held(1000)), record(0, refuted)]);
        assert!(matches!(two, Verdict::Red(r) if r.contains(&Reason::Conflict(planned(0).job))));
    }
    /// Two draws of one sampler are two jobs, so the one that did not run is missed.
    #[test]
    fn a_second_draw_is_a_job_of_its_own() {
        assert_eq!(judge(2, &need(10), vec![record(0, held(1000))]), Verdict::Red(vec![Reason::NotConcluded(planned(1).job)]));
    }
    #[test]
    fn nothing_asked_for_is_red() {
        for owed in [vec![], vec![Obligation { claim: claim(), minimum: Minimum::Waived }]] {
            assert_eq!(judge(0, &owed, vec![]), Verdict::Red(vec![Reason::NothingAskedFor]));
        }
        assert!(matches!(judge(0, &[Obligation { claim: claim(), minimum: Minimum::Structural }], vec![]), Verdict::Green(_)));
    }
    #[test]
    fn a_record_has_to_fit_its_job() {
        let with = |change: fn(&mut Record)| { let mut r = record(0, held(10)); change(&mut r); validate(&plan(1), r).err() };
        assert_eq!(with(|_| {}), None);
        assert_eq!(with(|r| r.header = header(2)), Some(Invalid::AnotherRun));
        assert_eq!(with(|r| r.job.draw = 5), Some(Invalid::NoSuchJob));
        assert_eq!(with(|r| r.key = Hash256([5; 32])), Some(Invalid::AnotherKey));
        assert_eq!(with(|r| r.evidence = Evidence::Held { cover: sampled(10), base: Base::Kernel, assumes: BTreeSet::new() }), Some(Invalid::AnotherBase));
        assert_eq!(with(|r| r.evidence = held(1001)), Some(Invalid::TooMuch));
        // A valid record of one run, given to the verdict of the next.
        let valid = validate(&plan(1), record(0, held(1000))).unwrap();
        let next = Plan { header: header(2), ..plan(1) };
        assert_eq!(verdict(&next, &need(10), &[valid], &[]), Verdict::Red(vec![Reason::NotOfThisRun(planned(0).job)]));
    }
    #[test]
    fn what_was_covered_and_not_how_much() {
        let bounded = |size, domain| Coverage::Bounded { size, domain: Hash256([domain; 32]) };
        assert!(bounded(4, 1).includes(&bounded(3, 1)) && !bounded(4, 1).includes(&bounded(1, 2)));
        let runs = |n: &[u8]| Coverage::Replayed(n.iter().map(|n| Hash256([*n; 32])).collect());
        assert!(runs(&[1, 2]).includes(&runs(&[2])) && !runs(&[1, 2, 3]).includes(&runs(&[4])));
        assert!(!sampled(0).includes(&sampled(0)) && !Coverage::All.includes(&sampled(0)));
    }
}
