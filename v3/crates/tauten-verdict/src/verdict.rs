//! Claims, jobs, records and the verdict. What the functions have to satisfy is on wiki page 6, and the definitions are
//! `Spec3.Judge` in `spec/3.0/lean/Spec3/P06Interface.lean`; each item here names the one that it follows.
use crate::coverage::Coverage;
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
    Need { cover: Coverage, bases: Vec<Base>, assumes: Hashes },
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
/// Fixed before any engine starts, and not changed after that. It has one entry for each job, so the key and the grant are functions of
/// the job, as they are in `Judge.Run`. Only [`Plan::checked`] makes one.
#[derive(Clone, PartialEq, Eq)]
pub struct Plan {
    header: Header,
    cache: bool,
    jobs: Vec<Planned>,
}
impl Plan {
    /// Nothing if two entries are for one job. `cache`: does this tier read a cache?
    pub fn checked(header: Header, cache: bool, jobs: Vec<Planned>) -> Option<Plan> {
        if distinct(&jobs) { Some(Plan { header, cache, jobs }) } else { None }
    }
    pub fn header(&self) -> &Header {
        &self.header
    }
    pub fn cache(&self) -> bool {
        self.cache
    }
    pub fn jobs(&self) -> &[Planned] {
        &self.jobs
    }
}
fn distinct(jobs: &[Planned]) -> bool {
    for p in jobs {
        if twice(jobs, &p.job) {
            return false;
        }
    }
    true
}
fn twice(jobs: &[Planned], job: &Job) -> bool {
    let mut once = false;
    for p in jobs {
        if p.job == *job {
            if once {
                return true;
            }
            once = true;
        }
    }
    false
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
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Invalid {
    NoSuchJob,
    AnotherKey,
    AnotherRun,
    AnotherBase,
    TooMuch,
    HidesAnAssumption,
}

/// May the record be believed in a run of this plan? [`verdict`] asks it of each record and leaves the others out; this is for the
/// reader, who wants to know which, and why. What an engine's answer depends on is in the key, so the header is not compared as a
/// whole. `Judge.Run.valid`.
pub fn validate(plan: &Plan, found: &Found) -> Result<(), Invalid> {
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
    Ok(())
}
fn planned_job<'a>(jobs: &'a [Planned], job: &Job) -> Option<&'a Planned> {
    for p in jobs {
        if p.job == *job {
            return Some(p);
        }
    }
    None
}

/// What a green run showed for a claim, by a job whose purpose is to show: what a fresh draw or a replay showed is another thing in
/// each run. It is lent by the [`Green`] that has it, and cannot be copied out of it. `Ratchet.Lasting`.
#[derive(PartialEq, Eq)]
pub struct Lasting {
    claim: ClaimId,
    evidence: Evidence,
}
impl Lasting {
    pub fn claim(&self) -> &ClaimId {
        &self.claim
    }
    /// It held: a run with a counterexample is red.
    pub fn evidence(&self) -> &Evidence {
        &self.evidence
    }
}
/// The right to end a check with status 0, for one run over one tree, and all that lasts of the run. Only [`verdict`] makes one.
#[derive(PartialEq, Eq)]
pub struct Green {
    run: RunId,
    tree: Hash256,
    lasting: Vec<Lasting>,
}
impl Green {
    pub fn run(&self) -> RunId {
        self.run
    }
    pub fn tree(&self) -> Hash256 {
        self.tree
    }
    pub fn lasting(&self) -> &[Lasting] {
        &self.lasting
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
    /// A job of the plan is about a claim that nobody owes, so nothing would ask for its answer.
    NotOwed(Job),
    NotConcluded(Job),
    Conflict(Job),
    Refuted(ClaimId),
    NotShown(ClaimId),
}

/// The judge of a run: `Judge.Run.judge`, with the reasons for red, all of them, and none that is not so. A record that is not valid
/// for this plan is left out, and [`validate`] says why. One condition more than there: each job is about a claim that is owed.
///
/// Each member of the lists holds a hash, so it has at least 16 bytes, and the number of reasons fits `usize`: the test
/// `no_list_is_too_long` holds the sizes, and `lengths_fit` in Lean takes it from there.
pub fn verdict(plan: &Plan, owed: &[Obligation], found: &[Found], errors: &[RunError]) -> Verdict {
    let admitted = admit(plan, found);
    let records: &[Record] = &admitted;
    let mut red: Vec<Reason> = Vec::new();
    for e in errors {
        red.push(Reason::Error(e.clone()));
    }
    let planned: &[Planned] = &plan.jobs;
    for p in planned {
        if !owes(owed, &p.job.claim) {
            red.push(Reason::NotOwed(p.job.clone()));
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
    if red.is_empty() { Verdict::Green(Green { run: plan.header.run, tree: plan.header.tree, lasting: lasting(records) }) } else { Verdict::Red(red) }
}
/// `Judge.Run.admit`.
fn admit(plan: &Plan, found: &[Found]) -> Vec<Record> {
    let mut out = Vec::new();
    for f in found {
        if matches!(validate(plan, f), Ok(())) {
            out.push(f.record.clone());
        }
    }
    out
}
/// `Ratchet.lasting`.
fn lasting(records: &[Record]) -> Vec<Lasting> {
    let mut out = Vec::new();
    for r in records {
        if r.job.purpose == Purpose::Show {
            out.push(Lasting { claim: r.job.claim.clone(), evidence: r.evidence.clone() });
        }
    }
    out
}
fn owes(owed: &[Obligation], claim: &ClaimId) -> bool {
    for o in owed {
        if o.claim == *claim {
            return true;
        }
    }
    false
}
fn first_of<'a>(records: &'a [Record], job: &Job) -> Option<&'a Record> {
    for r in records {
        if r.job == *job {
            return Some(r);
        }
    }
    None
}
fn differs(records: &[Record], job: &Job, first: &Record) -> bool {
    for r in records {
        if r.job == *job && *r != *first {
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
fn refuted(records: &[Record], claim: &ClaimId) -> bool {
    for r in records {
        if r.job.claim == *claim && matches!(r.evidence, Evidence::Refuted { .. }) {
            return true;
        }
    }
    false
}
fn shown(records: &[Record], o: &Obligation) -> bool {
    for r in records {
        if r.job.claim == o.claim && meets(&r.evidence, &o.minimum) {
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
            cover.includes(wanted) && admits(bases, base) && within(assumes.list(), allowed.list())
        }
        _ => false,
    }
}
