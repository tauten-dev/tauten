//! Claims, jobs, records and the verdict. What the functions have to satisfy is on wiki page 6, and the definitions are
//! `Spec3.Judge` in `spec/3.0/lean/Spec3/P06Interface.lean`; each item here names the one that it follows.
use crate::coverage::{Asked, Coverage};
use crate::hashes::{Hash256, Hashes, Name, within};
use crate::run::RunId;

/// A claim is known by its name, and `statement` is the name of what states it. The hash of the statement is in the key of a
/// record and in the manifest. Were it here, a law in other words would be another claim, and nothing that failed would be
/// run again for it.
#[derive(Clone, PartialEq, Eq)]
pub struct ClaimId {
    pub kind: Name,
    pub subject: Name,
    pub statement: Name,
}

/// What one run is about.
#[derive(Clone, PartialEq, Eq)]
pub struct Header {
    pub schema: u32,
    pub tree: Hash256,
    pub build: Build,
    pub run: RunId,
}
/// The inputs of the build beside the tree. Two runs on one tree with one of these see one program.
#[derive(Clone, PartialEq, Eq)]
pub struct Build {
    pub toolchain: Name,
    pub target: Name,
    pub features: Vec<Name>,
    pub cfg: Vec<Name>,
    pub overflow_checks: bool,
    pub panic: Panic,
    pub profile: Name,
    pub env: Vec<Variable>,
}
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Panic {
    Unwind,
    Abort,
}
/// A variable of the environment that the compiler read.
#[derive(Clone, PartialEq, Eq)]
pub struct Variable {
    pub name: Name,
    pub value: Setting,
}
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Setting {
    /// The compiler asked, and the variable was not set.
    Unset,
    Set(Name),
}

/// An engine that the tree pins by its digest, or the running tool, which no tree can pin.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Issuer {
    Engine(Hash256),
    Tool,
}
/// The class of the engine that a result rests on. `Judge.Base`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Base {
    Rule,
    Sampler,
    Explorer,
    /// Replays explored runs on the built artifact.
    Replayer,
    Verifier,
    Kernel,
}

/// `Judge.Ev`.
#[derive(Clone, PartialEq, Eq)]
pub enum Evidence {
    Refuted { witness: Vec<u8> },
    Held { cover: Coverage, base: Base, assumes: Hashes },
}
/// What is owed for a claim. A refutation is no minimum, by type. `Judge.Min`.
#[derive(Clone, PartialEq, Eq)]
pub enum Minimum {
    Waived,
    Structural,
    Need { cover: Asked, bases: Vec<Base>, assumes: Hashes },
}
#[derive(Clone, PartialEq, Eq)]
pub struct Obligation {
    pub claim: ClaimId,
    pub minimum: Minimum,
}

/// The functions that owe nothing, by name. A result says so of each: a number does not tell a reader which one was left
/// unchecked. The answer keeps the order of `functions`. `Judge.unchecked`.
pub fn unchecked(functions: &[Name], owed: &[Obligation]) -> Vec<Name> {
    let mut out = Vec::new();
    for f in functions {
        if owes_nothing(f, owed) {
            out.push(*f);
        }
    }
    out
}
fn owes_nothing(f: &Name, owed: &[Obligation]) -> bool {
    for o in owed {
        if o.claim.subject == *f && o.minimum != Minimum::Waived {
            return false;
        }
    }
    true
}

/// Two draws of one sampler for one claim are two jobs, and each has to end. `Judge.Job`.
#[derive(Clone, PartialEq, Eq)]
pub struct Job {
    pub claim: ClaimId,
    pub issuer: Issuer,
    pub draw: u32,
    pub configuration: Hash256,
    pub purpose: Purpose,
}
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Purpose {
    Show,
    /// To look where no earlier run looked.
    FreshDraw,
    /// To run one input again, on which an earlier run of the server saw the claim fail. It is named by its hash.
    Replay(Hash256),
}
/// The most that a job can show when it succeeds: what it was configured to cover, the one base its engine has, and the
/// assumptions that its result carries in any case. `Judge.Grant`.
#[derive(Clone, PartialEq, Eq)]
pub struct Grant {
    pub cover: Coverage,
    pub base: Base,
    pub assumes: Hashes,
}
/// A job with the hash of the engine's whole input.
#[derive(Clone, PartialEq, Eq)]
pub struct Planned {
    pub job: Job,
    pub key: Hash256,
    pub grant: Grant,
}
/// Fixed before any engine starts. `cache`: does this tier read a cache? `Judge.Run`.
#[derive(Clone, PartialEq, Eq)]
pub struct Plan {
    pub header: Header,
    pub cache: bool,
    pub jobs: Vec<Planned>,
}

/// The conclusion of a job. `Judge.Record`.
#[derive(Clone, PartialEq, Eq)]
pub struct Record {
    pub job: Job,
    pub evidence: Evidence,
}
/// A record as an adapter or a file gives it, before anybody trusts it. `run`: the run that wrote it. `Judge.Found`.
#[derive(Clone, PartialEq, Eq)]
pub struct Found {
    pub record: Record,
    pub key: Hash256,
    pub run: [u8; 16],
}
/// A record that fits a job of a run, and the run that admitted it. Only [`validate`] makes one.
#[derive(PartialEq, Eq)]
pub struct ValidRecord {
    found: Found,
    by: RunId,
}
impl ValidRecord {
    pub fn record(&self) -> &Record {
        &self.found.record
    }
    /// Nothing for a fresh draw or a replay.
    pub fn lasting(&self) -> Option<Lasting> {
        let record = &self.found.record;
        if record.job.purpose == Purpose::Show {
            Some(Lasting { claim: record.job.claim.clone(), evidence: record.evidence.clone() })
        } else {
            None
        }
    }
}
/// What a valid record showed, if it lasts: what a fresh draw showed is another thing in each run. The manifest takes these and
/// nothing else, and only [`ValidRecord::lasting`] makes one. `Ratchet.Lasting`.
#[derive(Clone, PartialEq, Eq)]
pub struct Lasting {
    claim: ClaimId,
    evidence: Evidence,
}
impl Lasting {
    pub fn claim(&self) -> &ClaimId {
        &self.claim
    }
    pub fn evidence(&self) -> &Evidence {
        &self.evidence
    }
}
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Invalid {
    NoSuchJob,
    AnotherKey,
    AnotherRun,
    AnotherBase,
    TooMuch,
    HidesAnAssumption,
}

/// The only way from a file to the judge. The header is not compared as a whole: what an engine's answer depends on is in the
/// key. `Judge.Run.valid`.
pub fn validate(plan: &Plan, found: Found) -> Result<ValidRecord, Invalid> {
    let Some(job) = planned_job(&plan.jobs, &found.record.job) else { return Err(Invalid::NoSuchJob) };
    if job.key != found.key {
        return Err(Invalid::AnotherKey);
    }
    let cached = plan.cache && job.job.purpose == Purpose::Show;
    if RunId::drawn(found.run) != plan.header.run && !cached {
        return Err(Invalid::AnotherRun);
    }
    if let Evidence::Held { cover, base, assumes } = &found.record.evidence {
        if *base != job.grant.base {
            return Err(Invalid::AnotherBase);
        }
        if !job.grant.cover.includes(cover) {
            return Err(Invalid::TooMuch);
        }
        if !within(job.grant.assumes.list(), assumes.list()) {
            return Err(Invalid::HidesAnAssumption);
        }
    }
    Ok(ValidRecord { found, by: plan.header.run })
}
fn planned_job<'a>(jobs: &'a [Planned], job: &Job) -> Option<&'a Planned> {
    for p in jobs {
        if p.job == *job {
            return Some(p);
        }
    }
    None
}

/// The right to end a check with status 0, for one run over one tree. Only [`verdict`] makes one.
#[derive(PartialEq, Eq)]
pub struct Green {
    run: RunId,
    tree: Hash256,
}
impl Green {
    pub fn run(&self) -> RunId {
        self.run
    }
    pub fn tree(&self) -> Hash256 {
        self.tree
    }
}
#[derive(PartialEq, Eq)]
pub enum Verdict {
    Green(Green),
    Red(Vec<Reason>),
}
/// An engine that crashed or ran out of its budget is one of these, and not a record.
#[derive(Clone, PartialEq, Eq)]
pub struct RunError(pub Name);
#[derive(Clone, PartialEq, Eq)]
pub enum Reason {
    Error(RunError),
    NothingAskedFor,
    NotOfThisRun(Job),
    NotConcluded(Job),
    Conflict(Job),
    Refuted(ClaimId),
    NotShown(ClaimId),
}

/// `Judge.judge`, with the reasons for red: all of them, and none that is not so.
///
/// Each member of the four lists holds a hash, so it has at least 16 bytes, and the number of reasons fits `usize`: the test
/// `no_list_is_too_long` holds the sizes, and `lengths_fit` in Lean takes it from there.
pub fn verdict(plan: &Plan, owed: &[Obligation], records: &[ValidRecord], errors: &[RunError]) -> Verdict {
    let mut red: Vec<Reason> = Vec::new();
    for e in errors {
        red.push(Reason::Error(e.clone()));
    }
    for r in records {
        if r.by != plan.header.run || !planned(&plan.jobs, r) {
            red.push(Reason::NotOfThisRun(r.found.record.job.clone()));
        }
    }
    let jobs: &[Planned] = &plan.jobs;
    for p in jobs {
        match first_of(records, &p.job) {
            None => red.push(Reason::NotConcluded(p.job.clone())),
            Some(first) => {
                if differs(records, &p.job, first) {
                    red.push(Reason::Conflict(p.job.clone()))
                }
            }
        }
    }
    if nothing_asked(owed) {
        red.push(Reason::NothingAskedFor);
    }
    for o in owed {
        if refuted(records, &o.claim) {
            red.push(Reason::Refuted(o.claim.clone()));
        } else if !matches!(o.minimum, Minimum::Waived | Minimum::Structural) && !shown(records, o) {
            red.push(Reason::NotShown(o.claim.clone()));
        }
    }
    if red.is_empty() { Verdict::Green(Green { run: plan.header.run, tree: plan.header.tree }) } else { Verdict::Red(red) }
}
fn planned(jobs: &[Planned], r: &ValidRecord) -> bool {
    for p in jobs {
        if p.job == r.found.record.job && p.key == r.found.key {
            return true;
        }
    }
    false
}
fn first_of<'a>(records: &'a [ValidRecord], job: &Job) -> Option<&'a Record> {
    for r in records {
        if r.found.record.job == *job {
            return Some(&r.found.record);
        }
    }
    None
}
fn differs(records: &[ValidRecord], job: &Job, first: &Record) -> bool {
    for r in records {
        if r.found.record.job == *job && r.found.record != *first {
            return true;
        }
    }
    false
}
fn nothing_asked(owed: &[Obligation]) -> bool {
    for o in owed {
        if o.minimum != Minimum::Waived {
            return false;
        }
    }
    true
}
fn refuted(records: &[ValidRecord], claim: &ClaimId) -> bool {
    for r in records {
        if r.found.record.job.claim == *claim && matches!(r.found.record.evidence, Evidence::Refuted { .. }) {
            return true;
        }
    }
    false
}
fn shown(records: &[ValidRecord], o: &Obligation) -> bool {
    for r in records {
        if r.found.record.job.claim == o.claim && meets(&r.found.record.evidence, &o.minimum) {
            return true;
        }
    }
    false
}
fn admits(bases: &[Base], base: &Base) -> bool {
    for b in bases {
        if *b == *base {
            return true;
        }
    }
    false
}
/// Is the evidence enough for the minimum? Only a `Need` is met, and only by evidence that held. `Judge.meets`.
pub fn meets(shown: &Evidence, asked: &Minimum) -> bool {
    match (shown, asked) {
        (Evidence::Held { cover, base, assumes }, Minimum::Need { cover: wanted, bases, assumes: allowed }) => {
            cover.includes(wanted.cover()) && admits(bases, base) && within(assumes.list(), allowed.list())
        }
        _ => false,
    }
}
