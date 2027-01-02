//! Claims, jobs, records and the verdict. This crate depends on nothing: the header and the hash are its own types, and
//! the facts use them. What the functions have to satisfy is on wiki page 6, and the definitions are `Spec3.Judge` in
//! `lean/Spec3/P06Interface.lean`; each item here names the one that it follows.
use crate::program::RunId;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Hash256(pub [u8; 32]);
/// A text, by its hash. Who makes one keeps the text beside it, for the reader.
pub type Name = Hash256;
/// A set of hashes as a list that rises strictly, so equal sets are equal lists. Only [`Hashes::checked`] makes one.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Hashes(Vec<Hash256>);
impl Hashes {
    pub fn checked(list: Vec<Hash256>) -> Option<Hashes> { if rising(&list) { Some(Hashes(list)) } else { None } }
}
fn rising(list: &[Hash256]) -> bool {
    let mut i = 1;
    while i < list.len() { if !before(&list[i - 1], &list[i]) { return false } i += 1; }
    true
}
/// The first byte that differs decides.
fn before(a: &Hash256, b: &Hash256) -> bool {
    let mut i = 0;
    while i < 32 { if a.0[i] < b.0[i] { return true } if b.0[i] < a.0[i] { return false } i += 1; }
    false
}
/// Is every member of `a` a member of `b`?
fn within(a: &[Hash256], b: &[Hash256]) -> bool {
    for x in a { if !holds(b, x) { return false } }
    true
}
fn holds(list: &[Hash256], x: &Hash256) -> bool {
    for y in list { if *y == *x { return true } }
    false
}
/// A claim is known by its name, and `statement` is the name of what states it. The hash of the statement is in the key of a
/// record and in the manifest. Were it here, a law in other words would be another claim, and nothing that failed would be
/// run again for it.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct ClaimId { pub kind: Name, pub subject: Name, pub statement: Name }

/// What one run is about.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Header { pub schema: u32, pub tree: Hash256, pub build: Build, pub run: RunId }
/// The inputs of the build beside the tree. Two runs on one tree with one of these see one program.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Build {
    pub toolchain: Name,
    pub target: Name,
    pub features: Vec<Name>,
    pub cfg: Vec<Name>,
    pub overflow_checks: bool,
    pub panic: Panic,
    pub profile: Name,
    /// The variables that the compiler read, each with its value. `None`: it asked, and the variable was not set.
    pub env: Vec<(Name, Option<Name>)>,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Panic { Unwind, Abort }

/// An engine that the tree pins by its digest, or the running tool, which no tree can pin.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Issuer { Engine(Hash256), Tool }
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Base {
    Rule,
    Sampler,
    Explorer,
    /// Replays explored runs on the built artifact.
    Replayer,
    Verifier,
    Kernel,
}
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Coverage {
    /// At least one drawn input. Two draws compare only with one generator and one seed.
    Sampled { n: u64, generator: Hash256, seed: u64 },
    /// Every input up to a size, with the finite set of values used for each scalar type named, and printed.
    Bounded { size: u64, domain: Hash256 },
    /// These runs, by name.
    Replayed(Hashes),
    All,
}
impl Coverage {
    /// No draw, or no run that was replayed: this is no coverage, so it includes nothing and nothing includes it.
    fn is_empty(&self) -> bool { matches!(self, Coverage::Sampled { n: 0, .. }) || matches!(self, Coverage::Replayed(runs) if runs.0.is_empty()) }
    /// By inclusion of what was covered, never by a count over different things.
    pub fn includes(&self, asked: &Coverage) -> bool {
        use Coverage::*;
        match (self, asked) {
            (a, b) if a.is_empty() || b.is_empty() => false,
            (All, _) => true,
            (Sampled { n, generator, seed }, Sampled { n: m, generator: g, seed: s }) => *generator == *g && *seed == *s && *n >= *m,
            (Bounded { size, domain }, Bounded { size: s, domain: d }) => *domain == *d && *size >= *s,
            (Replayed(runs), Replayed(wanted)) => within(&wanted.0, &runs.0),
            _ => false,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Evidence { Refuted { witness: Vec<u8> }, Held { cover: Coverage, base: Base, assumes: Hashes } }
/// A refutation is no minimum, by type.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Minimum { Waived, Structural, Need { cover: Coverage, bases: Vec<Base>, assumes: Hashes } }
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Obligation { pub claim: ClaimId, pub minimum: Minimum }

/// The functions that owe nothing, by name. A result says so of each: a number does not tell a reader which one was left
/// unchecked. `Judge.unchecked`. The answer keeps the order of `functions`.
pub fn unchecked(functions: &[Name], owed: &[Obligation]) -> Vec<Name> {
    let mut out = Vec::new();
    for f in functions { if owes_nothing(f, owed) { out.push(*f); } }
    out
}
fn owes_nothing(f: &Name, owed: &[Obligation]) -> bool {
    for o in owed { if o.claim.subject == *f && o.minimum != Minimum::Waived { return false } }
    true
}

/// Two draws of one sampler for one claim are two jobs, and each has to end.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Job { pub claim: ClaimId, pub issuer: Issuer, pub draw: u32, pub configuration: Hash256, pub purpose: Purpose }
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Purpose {
    Show,
    /// To look where no earlier run looked.
    FreshDraw,
    /// To run one input again, on which an earlier run of the server saw the claim fail. It is named by its hash.
    Replay(Hash256),
}
/// The most that a job can show when it succeeds: what it was configured to cover, the one base its engine has, and the
/// assumptions that its result carries in any case.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Grant { pub cover: Coverage, pub base: Base, pub assumes: Hashes }
/// A job with the hash of the engine's whole input.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Planned { pub job: Job, pub key: Hash256, pub grant: Grant }
/// Fixed before any engine starts. `cache`: does this tier read a cache?
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Plan { pub header: Header, pub cache: bool, pub jobs: Vec<Planned> }

/// The conclusion of a job.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Record { pub job: Job, pub evidence: Evidence }
/// A record as an adapter or a file gives it, before anybody trusts it. The run that wrote it is plain bytes, because
/// nobody but the loop can make a [`RunId`].
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Found { pub record: Record, pub key: Hash256, pub run: [u8; 16] }
/// A record that fits a job of a run, and the run that admitted it. Only [`validate`] makes one.
#[derive(Debug, PartialEq, Eq, Hash)]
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
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Lasting { claim: ClaimId, evidence: Evidence }
impl Lasting {
    pub fn claim(&self) -> &ClaimId { &self.claim }
    pub fn evidence(&self) -> &Evidence { &self.evidence }
}
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Invalid { NoSuchJob, AnotherKey, AnotherRun, AnotherBase, TooMuch, HidesAnAssumption }

/// `Run.valid`. The header is not compared as a whole: what an engine's answer depends on is in the key.
pub fn validate(plan: &Plan, found: Found) -> Result<ValidRecord, Invalid> {
    let Some(job) = planned_job(&plan.jobs, &found.record.job) else { return Err(Invalid::NoSuchJob) };
    if job.key != found.key { return Err(Invalid::AnotherKey) }
    let cached = plan.cache && job.job.purpose == Purpose::Show;
    if found.run != plan.header.run.bytes() && !cached { return Err(Invalid::AnotherRun) }
    if let Evidence::Held { cover, base, assumes } = &found.record.evidence {
        if *base != job.grant.base { return Err(Invalid::AnotherBase) }
        if !job.grant.cover.includes(cover) { return Err(Invalid::TooMuch) }
        if !within(&job.grant.assumes.0, &assumes.0) { return Err(Invalid::HidesAnAssumption) }
    }
    Ok(ValidRecord { found, by: plan.header.run })
}

fn planned_job<'a>(jobs: &'a [Planned], job: &Job) -> Option<&'a Planned> {
    for p in jobs { if p.job == *job { return Some(p) } }
    None
}

/// The right to end a check with status 0, for one run over one tree.
#[derive(Debug, PartialEq, Eq, Hash)]
pub struct Green { run: RunId, tree: Hash256 }
impl Green {
    pub(super) fn of(&self) -> RunId { self.run }
    pub fn tree(&self) -> Hash256 { self.tree }
}
#[derive(Debug, PartialEq, Eq)]
pub enum Verdict { Green(Green), Red(Vec<Reason>) }
/// An engine that crashed or ran out of its budget is one of these, and not a record.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct RunError(pub Name);
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Reason { Error(RunError), NothingAskedFor, NotOfThisRun(Job), NotConcluded(Job), Conflict(Job), Refuted(ClaimId), NotShown(ClaimId) }

/// `judge`, with the reasons for red.
pub fn verdict(plan: &Plan, owed: &[Obligation], records: &[ValidRecord], errors: &[RunError]) -> Verdict {
    let mut red: Vec<Reason> = Vec::new();
    for e in errors { red.push(Reason::Error(e.clone())); }
    for r in records { if r.by != plan.header.run || !planned(&plan.jobs, r) { red.push(Reason::NotOfThisRun(r.found.record.job.clone())); } }
    let jobs: &[Planned] = &plan.jobs;
    for p in jobs {
        match first_of(records, &p.job) {
            None => red.push(Reason::NotConcluded(p.job.clone())),
            Some(first) => if differs(records, &p.job, first) { red.push(Reason::Conflict(p.job.clone())) },
        }
    }
    if nothing_asked(owed) { red.push(Reason::NothingAskedFor); }
    for o in owed {
        if refuted(records, &o.claim) { red.push(Reason::Refuted(o.claim.clone())); }
        else if !matches!(o.minimum, Minimum::Waived | Minimum::Structural) && !shown(records, o) { red.push(Reason::NotShown(o.claim.clone())); }
    }
    if red.is_empty() { Verdict::Green(Green { run: plan.header.run, tree: plan.header.tree }) } else { Verdict::Red(red) }
}
fn planned(jobs: &[Planned], r: &ValidRecord) -> bool {
    for p in jobs { if p.job == r.found.record.job && p.key == r.found.key { return true } }
    false
}
fn first_of<'a>(records: &'a [ValidRecord], job: &Job) -> Option<&'a Record> {
    for r in records { if r.found.record.job == *job { return Some(&r.found.record) } }
    None
}
fn differs(records: &[ValidRecord], job: &Job, first: &Record) -> bool {
    for r in records { if r.found.record.job == *job && r.found.record != *first { return true } }
    false
}
fn nothing_asked(owed: &[Obligation]) -> bool {
    for o in owed { if o.minimum != Minimum::Waived { return false } }
    true
}
fn refuted(records: &[ValidRecord], claim: &ClaimId) -> bool {
    for r in records { if r.found.record.job.claim == *claim && matches!(r.found.record.evidence, Evidence::Refuted { .. }) { return true } }
    false
}
fn shown(records: &[ValidRecord], o: &Obligation) -> bool {
    for r in records { if r.found.record.job.claim == o.claim && meets(&r.found.record.evidence, &o.minimum) { return true } }
    false
}
fn admits(bases: &[Base], base: &Base) -> bool {
    for b in bases { if *b == *base { return true } }
    false
}
pub fn meets(shown: &Evidence, asked: &Minimum) -> bool {
    match (shown, asked) {
        (Evidence::Held { cover, base, assumes }, Minimum::Need { cover: wanted, bases, assumes: allowed }) => cover.includes(wanted) && admits(bases, base) && within(&assumes.0, &allowed.0),
        _ => false,
    }
}
