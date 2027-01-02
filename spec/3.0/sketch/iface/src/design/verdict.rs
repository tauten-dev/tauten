//! Claims, jobs, records and the verdict. This crate depends on nothing: the header and the hash are its own types, and
//! the facts use them. What the functions have to satisfy is on wiki page 6, and the definitions are `Spec3.Judge` in
//! `lean/Spec3/P06Interface.lean`; each item here names the one that it follows.
use super::program::RunId;
use std::collections::BTreeSet;
use tauten_iface_macros::Data;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Data)]
pub struct Hash256(pub [u8; 32]);
/// A claim is known by its name, and `statement` is the name of what states it. The hash of the statement is in the key of a
/// record and in the manifest. Were it here, a law in other words would be another claim, and nothing that failed would be
/// run again for it.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Data)]
pub struct ClaimId { pub kind: String, pub subject: String, pub statement: String }
impl ClaimId { pub fn name(&self) -> String { format!("{} {} {}", self.kind, self.subject, self.statement) } }

/// What one run is about.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Data)]
pub struct Header { pub schema: u32, pub tree: Hash256, pub build: Build, pub run: RunId }
/// The inputs of the build beside the tree. Two runs on one tree with one of these see one program.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Data)]
pub struct Build {
    pub toolchain: String,
    pub target: String,
    pub features: Vec<String>,
    pub cfg: Vec<String>,
    pub overflow_checks: bool,
    pub panic: Panic,
    pub profile: String,
    /// The variables that the compiler read, each with its value. `None`: it asked, and the variable was not set.
    pub env: Vec<(String, Option<String>)>,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Data)]
pub enum Panic { Unwind, Abort }

/// An engine that the tree pins by its digest, or the running tool, which no tree can pin.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Data)]
pub enum Issuer { Engine(Hash256), Tool }
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Data)]
pub enum Base {
    Rule,
    Sampler,
    Explorer,
    /// Replays explored runs on the built artifact.
    Replayer,
    Verifier,
    Kernel,
}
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
    /// No draw, or no run that was replayed: this is no coverage, so it includes nothing and nothing includes it.
    fn is_empty(&self) -> bool { matches!(self, Coverage::Sampled { n: 0, .. }) || matches!(self, Coverage::Replayed(runs) if runs.is_empty()) }
    /// By inclusion of what was covered, never by a count over different things.
    pub fn includes(&self, asked: &Coverage) -> bool {
        use Coverage::*;
        match (self, asked) {
            (a, b) if a.is_empty() || b.is_empty() => false,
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

/// The functions that owe nothing, by name. A result says so of each: a number does not tell a reader which one was left
/// unchecked. `Judge.unchecked`.
pub fn unchecked<'a>(functions: impl IntoIterator<Item = &'a str>, owed: &[Obligation]) -> BTreeSet<&'a str> {
    functions.into_iter().filter(|f| owed.iter().all(|o| o.claim.subject != *f || o.minimum == Minimum::Waived)).collect()
}

/// Two draws of one sampler for one claim are two jobs, and each has to end.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Data)]
pub struct Job { pub claim: ClaimId, pub issuer: Issuer, pub draw: u32, pub configuration: Hash256, pub purpose: Purpose }
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Data)]
pub enum Purpose {
    Show,
    /// To look where no earlier run looked.
    FreshDraw,
    /// To run one input again, on which an earlier run of the server saw the claim fail. It is named by its hash.
    Replay(Hash256),
}
/// The most that a job can show when it succeeds: what it was configured to cover, the one base its engine has, and the
/// assumptions that its result carries in any case.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Data)]
pub struct Grant { pub cover: Coverage, pub base: Base, pub assumes: BTreeSet<String> }
/// A job with the hash of the engine's whole input.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Data)]
pub struct Planned { pub job: Job, pub key: Hash256, pub grant: Grant }
/// Fixed before any engine starts. `cache`: does this tier read a cache?
#[derive(Debug, Clone, PartialEq, Eq, Hash, Data)]
pub struct Plan { pub header: Header, pub cache: bool, pub jobs: Vec<Planned> }

/// The conclusion of a job.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Data)]
pub struct Record { pub job: Job, pub evidence: Evidence }
/// A record as an adapter or a file gives it, before anybody trusts it. The run that wrote it is plain bytes, because
/// nobody but the loop can make a [`RunId`].
#[derive(Debug, Clone, PartialEq, Eq, Hash, Data)]
pub struct Found { pub record: Record, pub key: Hash256, pub run: [u8; 16] }
/// A record that fits a job of a run, and the run that admitted it. Only [`validate`] makes one.
#[derive(Debug, PartialEq, Eq, Hash, Data)]
pub struct ValidRecord { found: Found, by: RunId }
impl ValidRecord {
    pub fn record(&self) -> &Record { &self.found.record }
    /// Nothing for a fresh draw or a replay.
    pub fn lasting(&self) -> Option<Lasting> {
        let Record { job, evidence } = self.record();
        (job.purpose == Purpose::Show).then(|| Lasting { claim: job.claim.clone(), evidence: evidence.clone() })
    }
}
/// What a valid record showed, if it lasts: what a fresh draw showed is another thing in each run. The manifest takes these and
/// nothing else, and only [`ValidRecord::lasting`] makes one. `Ratchet.Lasting`.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Data)]
pub struct Lasting { claim: ClaimId, evidence: Evidence }
impl Lasting {
    pub fn claim(&self) -> &ClaimId { &self.claim }
    pub fn evidence(&self) -> &Evidence { &self.evidence }
}
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Data)]
pub enum Invalid { NoSuchJob, AnotherKey, AnotherRun, AnotherBase, TooMuch, HidesAnAssumption }

/// `Run.valid`. The header is not compared as a whole: what an engine's answer depends on is in the key.
pub fn validate(plan: &Plan, found: Found) -> Result<ValidRecord, Invalid> {
    let job = plan.jobs.iter().find(|p| p.job == found.record.job).ok_or(Invalid::NoSuchJob)?;
    if job.key != found.key { return Err(Invalid::AnotherKey) }
    let cached = plan.cache && job.job.purpose == Purpose::Show;
    if found.run != plan.header.run.bytes() && !cached { return Err(Invalid::AnotherRun) }
    if let Evidence::Held { cover, base, assumes } = &found.record.evidence {
        if *base != job.grant.base { return Err(Invalid::AnotherBase) }
        if !job.grant.cover.includes(cover) { return Err(Invalid::TooMuch) }
        if !job.grant.assumes.is_subset(assumes) { return Err(Invalid::HidesAnAssumption) }
    }
    Ok(ValidRecord { found, by: plan.header.run })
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

/// `judge`, with the reasons for red.
pub fn verdict(plan: &Plan, owed: &[Obligation], records: &[ValidRecord], errors: &[RunError]) -> Verdict {
    let mut red: Vec<Reason> = errors.iter().cloned().map(Reason::Error).collect();
    red.extend(records.iter().filter(|r| r.by != plan.header.run || !plan.jobs.iter().any(|p| p.job == r.record().job && p.key == r.found.key)).map(|r| Reason::NotOfThisRun(r.record().job.clone())));
    for p in &plan.jobs {
        let mut of = records.iter().map(ValidRecord::record).filter(|r| r.job == p.job);
        match of.next() {
            None => red.push(Reason::NotConcluded(p.job.clone())),
            Some(first) => if of.any(|other| other != first) { red.push(Reason::Conflict(p.job.clone())) },
        }
    }
    if owed.iter().all(|o| o.minimum == Minimum::Waived) { red.push(Reason::NothingAskedFor); }
    for o in owed {
        let shown = || records.iter().map(ValidRecord::record).filter(|r| r.job.claim == o.claim).map(|r| &r.evidence);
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

    fn claim() -> ClaimId { ClaimId { kind: "law".into(), subject: "f".into(), statement: "l".into() } }
    fn build() -> Build { Build { toolchain: "t".into(), target: "x".into(), features: vec![], cfg: vec![], overflow_checks: true, panic: Panic::Abort, profile: "dev".into(), env: vec![] } }
    fn header(run: u8) -> Header { Header { schema: 1, tree: Hash256([1; 32]), build: build(), run: RunId::numbered(run) } }
    fn sampled(n: u64) -> Coverage { Coverage::Sampled { n, generator: Hash256([2; 32]), seed: 7 } }
    fn held(n: u64) -> Evidence { Evidence::Held { cover: sampled(n), base: Base::Sampler, assumes: BTreeSet::new() } }
    fn planned(draw: u32) -> Planned {
        let job = Job { claim: claim(), issuer: Issuer::Engine(Hash256([9; 32])), draw, configuration: Hash256([3; 32]), purpose: Purpose::Show };
        Planned { job, key: Hash256([4; 32]), grant: Grant { cover: sampled(1000), base: Base::Sampler, assumes: BTreeSet::new() } }
    }
    fn plan(draws: u32) -> Plan { Plan { header: header(1), cache: false, jobs: (0..draws).map(planned).collect() } }
    fn need(n: u64) -> Vec<Obligation> { vec![Obligation { claim: claim(), minimum: Minimum::Need { cover: sampled(n), bases: [Base::Sampler].into(), assumes: BTreeSet::new() } }] }
    fn record(draw: u32, evidence: Evidence) -> Found { let p = planned(draw); Found { record: Record { job: p.job, evidence }, key: p.key, run: [1; 16] } }
    fn judge(draws: u32, owed: &[Obligation], read: Vec<Found>) -> Verdict {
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
        let with = |change: fn(&mut Found)| { let mut r = record(0, held(10)); change(&mut r); validate(&plan(1), r).err() };
        assert_eq!(with(|_| {}), None);
        assert_eq!(with(|r| r.run = [2; 16]), Some(Invalid::AnotherRun));
        assert_eq!(with(|r| r.record.job.draw = 5), Some(Invalid::NoSuchJob));
        assert_eq!(with(|r| r.key = Hash256([5; 32])), Some(Invalid::AnotherKey));
        assert_eq!(with(|r| r.record.evidence = Evidence::Held { cover: sampled(10), base: Base::Kernel, assumes: BTreeSet::new() }), Some(Invalid::AnotherBase));
        assert_eq!(with(|r| r.record.evidence = held(1001)), Some(Invalid::TooMuch));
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
    /// A cache that this run reads gives a record of an earlier run. A fresh draw is never read from one, and nor is a replay.
    #[test]
    fn a_cached_record_counts_where_the_tier_reads_a_cache() {
        let earlier = || Found { run: [7; 16], ..record(0, held(1000)) };
        let cached = || Plan { cache: true, ..plan(1) };
        assert_eq!(validate(&plan(1), earlier()).err(), Some(Invalid::AnotherRun));
        let valid = validate(&cached(), earlier()).expect("the key is the same");
        assert!(matches!(verdict(&cached(), &need(1000), &[valid], &[]), Verdict::Green(_)));
        for purpose in [Purpose::FreshDraw, Purpose::Replay(Hash256([8; 32]))] {
            let mut plan = cached();
            plan.jobs[0].job.purpose = purpose;
            let mut found = earlier();
            found.record.job.purpose = purpose;
            assert_eq!(validate(&plan, found.clone()).err(), Some(Invalid::AnotherRun));
            assert_eq!(validate(&plan, Found { run: [1; 16], ..found }).unwrap().lasting(), None);
        }
    }
    /// What the job's result rests on in any case cannot be left out by its record.
    #[test]
    fn a_record_says_what_its_job_assumes() {
        let mut plan = plan(1);
        plan.jobs[0].grant.assumes = ["solver".to_owned()].into();
        assert_eq!(validate(&plan, record(0, held(10))).err(), Some(Invalid::HidesAnAssumption));
        let assumes = |all: &[&str]| Evidence::Held { cover: sampled(10), base: Base::Sampler, assumes: all.iter().map(|a| (*a).into()).collect() };
        assert!(validate(&plan, record(0, assumes(&["solver"]))).is_ok());
        assert!(validate(&plan, record(0, assumes(&["solver", "clock"]))).is_ok());
    }
    /// A replay of no run shows nothing, and no minimum can ask for it.
    #[test]
    fn no_run_replayed_is_no_coverage() {
        let (none, one) = (Coverage::Replayed(BTreeSet::new()), Coverage::Replayed([Hash256([1; 32])].into()));
        assert!(!one.includes(&none) && !none.includes(&none) && !Coverage::All.includes(&none) && one.includes(&one));
        let asked = Minimum::Need { cover: none.clone(), bases: [Base::Replayer].into(), assumes: BTreeSet::new() };
        assert!(!meets(&Evidence::Held { cover: none, base: Base::Replayer, assumes: BTreeSet::new() }, &asked));
    }
}
