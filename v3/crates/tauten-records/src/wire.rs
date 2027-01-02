//! The shapes of the files, and the ways between them and the types of the judge.
use crate::{Outcome, SCHEMA, Unreadable};
use serde::{Deserialize, Serialize, de::DeserializeOwned};
use tauten_verdict::coverage::{Coverage, Points};
use tauten_verdict::hashes::{Hash256, Hashes};
use tauten_verdict::verdict::{Base, ClaimId, Evidence, Found, Issuer, Job, Purpose, Reason, Record, RunError};

pub type Hex = String;
pub type Read<T> = Result<T, Unreadable>;

#[derive(Deserialize)]
struct Head { schema: u32 }
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RecordFile { schema: u32, run: Hex, key: Hex, job: WireJob, evidence: WireEvidence }
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ResultFile { schema: u32, run: Hex, tree: Hex, verdict: WireVerdict, unchecked: Vec<Hex> }
#[derive(Serialize, Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
enum WireVerdict { Green, Red(Vec<WireReason>) }
#[derive(Serialize, Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
enum WireReason { Error(Hex), NothingAskedFor, NotOwed(WireJob), NotConcluded(WireJob), Conflict(WireJob), Refuted(WireClaim), NotShown(WireClaim) }
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct WireClaim { kind: Hex, subject: Hex, statement: Hex }
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct WireJob { claim: WireClaim, issuer: WireIssuer, draw: u32, configuration: Hex, purpose: WirePurpose }
#[derive(Serialize, Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
enum WireIssuer { Engine(Hex), Tool }
#[derive(Serialize, Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
enum WirePurpose { Show, FreshDraw, Replay(Hex) }
#[derive(Serialize, Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
enum WireEvidence { Refuted { witness: Vec<u8> }, Held { cover: WireCoverage, base: WireBase, assumes: Vec<Hex> } }
#[derive(Serialize, Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
pub enum WireCoverage { Sampled { n: u64, generator: Hex, seed: u64 }, Bounded { size: u64, domain: Hex }, Replayed(Vec<Hex>), All }
#[derive(Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum WireBase { Rule, Sampler, Explorer, Replayer, Verifier, Kernel }

pub fn write(file: &impl Serialize) -> Vec<u8> {
    let mut out = serde_json::to_vec(file).expect("these shapes have text for keys, and nothing else that JSON refuses");
    out.push(b'\n');
    out
}
/// The schema is looked at first, so that a later form is called that, and not a file with unknown fields.
pub fn read<T: DeserializeOwned>(bytes: &[u8]) -> Read<T> {
    let form = |e: serde_json::Error| Unreadable::Form(e.to_string());
    let Head { schema } = serde_json::from_slice(bytes).map_err(form)?;
    if schema != SCHEMA { return Err(Unreadable::Schema(schema)) }
    serde_json::from_slice(bytes).map_err(form)
}

pub fn hex(bytes: &[u8]) -> Hex { bytes.iter().map(|b| format!("{b:02x}")).collect() }
pub fn unhex<const N: usize>(s: &str) -> Read<[u8; N]> {
    let digits: Option<Vec<u8>> = s.as_bytes().chunks(2).map(|c| u8::from_str_radix(std::str::from_utf8(c).ok()?, 16).ok()).collect();
    digits.and_then(|d| d.try_into().ok()).ok_or(Unreadable::Value("a hash that is none"))
}
pub fn hash(s: &str) -> Read<Hash256> { unhex(s).map(Hash256) }
pub fn all_out(list: &[Hash256]) -> Vec<Hex> { list.iter().map(|h| hex(&h.0)).collect() }
fn all_in(list: &[Hex]) -> Read<Vec<Hash256>> { list.iter().map(|h| hash(h)).collect() }
pub fn set_in(list: &[Hex]) -> Read<Hashes> { Hashes::checked(all_in(list)?).ok_or(Unreadable::Value("a set that does not rise")) }

pub fn claim_out(c: &ClaimId) -> WireClaim { WireClaim { kind: hex(&c.kind.0), subject: hex(&c.subject.0), statement: hex(&c.statement.0) } }
pub fn claim_in(c: &WireClaim) -> Read<ClaimId> { Ok(ClaimId { kind: hash(&c.kind)?, subject: hash(&c.subject)?, statement: hash(&c.statement)? }) }
fn job_out(j: &Job) -> WireJob {
    let issuer = match j.issuer { Issuer::Engine(digest) => WireIssuer::Engine(hex(&digest.0)), Issuer::Tool => WireIssuer::Tool };
    let purpose = match j.purpose { Purpose::Show => WirePurpose::Show, Purpose::FreshDraw => WirePurpose::FreshDraw, Purpose::Replay(of) => WirePurpose::Replay(hex(&of.0)) };
    WireJob { claim: claim_out(&j.claim), issuer, draw: j.draw, configuration: hex(&j.configuration.0), purpose }
}
fn job_in(j: &WireJob) -> Read<Job> {
    let issuer = match &j.issuer { WireIssuer::Engine(digest) => Issuer::Engine(hash(digest)?), WireIssuer::Tool => Issuer::Tool };
    let purpose = match &j.purpose { WirePurpose::Show => Purpose::Show, WirePurpose::FreshDraw => Purpose::FreshDraw, WirePurpose::Replay(of) => Purpose::Replay(hash(of)?) };
    Ok(Job { claim: claim_in(&j.claim)?, issuer, draw: j.draw, configuration: hash(&j.configuration)?, purpose })
}
pub fn cover_out(c: &Coverage) -> WireCoverage {
    match c.points() {
        Points::Sampled { n, generator, seed } => WireCoverage::Sampled { n: *n, generator: hex(&generator.0), seed: *seed },
        Points::Bounded { size, domain } => WireCoverage::Bounded { size: *size, domain: hex(&domain.0) },
        Points::Replayed(runs) => WireCoverage::Replayed(all_out(runs.list())),
        Points::All => WireCoverage::All,
    }
}
pub fn cover_in(c: &WireCoverage) -> Read<Coverage> {
    let points = match c {
        WireCoverage::Sampled { n, generator, seed } => Points::Sampled { n: *n, generator: hash(generator)?, seed: *seed },
        WireCoverage::Bounded { size, domain } => Points::Bounded { size: *size, domain: hash(domain)? },
        WireCoverage::Replayed(runs) => Points::Replayed(set_in(runs)?),
        WireCoverage::All => Points::All,
    };
    Coverage::checked(points).ok_or(Unreadable::Value("a coverage of nothing"))
}
pub fn base_out(b: Base) -> WireBase {
    match b { Base::Rule => WireBase::Rule, Base::Sampler => WireBase::Sampler, Base::Explorer => WireBase::Explorer, Base::Replayer => WireBase::Replayer, Base::Verifier => WireBase::Verifier, Base::Kernel => WireBase::Kernel }
}
pub fn base_in(b: &WireBase) -> Base {
    match b { WireBase::Rule => Base::Rule, WireBase::Sampler => Base::Sampler, WireBase::Explorer => Base::Explorer, WireBase::Replayer => Base::Replayer, WireBase::Verifier => Base::Verifier, WireBase::Kernel => Base::Kernel }
}
fn reason_out(r: &Reason) -> WireReason {
    match r {
        Reason::Error(e) => WireReason::Error(hex(&e.0.0)),
        Reason::NothingAskedFor => WireReason::NothingAskedFor,
        Reason::NotOwed(j) => WireReason::NotOwed(job_out(j)),
        Reason::NotConcluded(j) => WireReason::NotConcluded(job_out(j)),
        Reason::Conflict(j) => WireReason::Conflict(job_out(j)),
        Reason::Refuted(c) => WireReason::Refuted(claim_out(c)),
        Reason::NotShown(c) => WireReason::NotShown(claim_out(c)),
    }
}
fn reason_in(r: &WireReason) -> Read<Reason> {
    Ok(match r {
        WireReason::Error(e) => Reason::Error(RunError(hash(e)?)),
        WireReason::NothingAskedFor => Reason::NothingAskedFor,
        WireReason::NotOwed(j) => Reason::NotOwed(job_in(j)?),
        WireReason::NotConcluded(j) => Reason::NotConcluded(job_in(j)?),
        WireReason::Conflict(j) => Reason::Conflict(job_in(j)?),
        WireReason::Refuted(c) => Reason::Refuted(claim_in(c)?),
        WireReason::NotShown(c) => Reason::NotShown(claim_in(c)?),
    })
}

impl From<&Found> for RecordFile {
    fn from(f: &Found) -> RecordFile {
        let evidence = match &f.record.evidence {
            Evidence::Refuted { witness } => WireEvidence::Refuted { witness: witness.clone() },
            Evidence::Held { cover, base, assumes } => WireEvidence::Held { cover: cover_out(cover), base: base_out(*base), assumes: all_out(assumes.list()) },
        };
        RecordFile { schema: SCHEMA, run: hex(&f.run), key: hex(&f.key.0), job: job_out(&f.record.job), evidence }
    }
}
impl RecordFile {
    pub fn found(&self) -> Read<Found> {
        let evidence = match &self.evidence {
            WireEvidence::Refuted { witness } => Evidence::Refuted { witness: witness.clone() },
            WireEvidence::Held { cover, base, assumes } => Evidence::Held { cover: cover_in(cover)?, base: base_in(base), assumes: set_in(assumes)? },
        };
        Ok(Found { record: Record { job: job_in(&self.job)?, evidence }, key: hash(&self.key)?, run: unhex(&self.run)? })
    }
}
impl From<&Outcome> for ResultFile {
    fn from(o: &Outcome) -> ResultFile {
        let verdict = match &o.red { None => WireVerdict::Green, Some(reasons) => WireVerdict::Red(reasons.iter().map(reason_out).collect()) };
        ResultFile { schema: SCHEMA, run: hex(&o.run), tree: hex(&o.tree.0), verdict, unchecked: all_out(&o.unchecked) }
    }
}
impl ResultFile {
    pub fn outcome(&self) -> Read<Outcome> {
        let red = match &self.verdict {
            WireVerdict::Green => None,
            WireVerdict::Red(reasons) if reasons.is_empty() => return Err(Unreadable::Value("a red without a reason")),
            WireVerdict::Red(reasons) => Some(reasons.iter().map(reason_in).collect::<Read<_>>()?),
        };
        Ok(Outcome { run: unhex(&self.run)?, tree: hash(&self.tree)?, red, unchecked: all_in(&self.unchecked)? })
    }
}
