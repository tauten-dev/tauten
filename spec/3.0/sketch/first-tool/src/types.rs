//! What Rule B asks of the run plan's state, and the toy formats.
use crate::verdict::{Pins, Policy, RunError};
use sketch_proposed::{Args, RelPath, Text};
use std::collections::BTreeSet;
use tauten::{named_only::*, page01::Header, page06::{ClaimId, Evidence, Obligation, Record}};

#[derive(Debug, Clone, PartialEq, Eq, Default)]
#[tauten::plain("a work list")]
pub struct Work(pub Vec<RelPath>);
#[derive(Debug, Clone, PartialEq, Eq, Default)]
#[tauten::plain("what is owed, in the order of the facts")]
pub struct Owed(pub Vec<Obligation>);
#[derive(Debug, Clone, PartialEq, Eq, Default)]
#[tauten::plain("the records read so far")]
pub struct Shown(pub Vec<Record>);
#[derive(Debug, Clone, PartialEq, Eq, Default)]
#[tauten::plain("the errors so far")]
pub struct Errors(pub Vec<RunError>);
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default)]
#[tauten::plain("sixteen bytes of the system's entropy")]
pub struct Nonce(pub [u8; 16]);
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[tauten::plain("a running hash")]
pub struct Hashing(pub u64);
#[derive(Debug, Clone, PartialEq, Eq)]
#[tauten::plain("a file before it is parsed")]
pub struct Raw(pub Vec<u8>);

pub fn hash(h: Hashing, bytes: &Raw) -> Hashing { Hashing(bytes.0.iter().fold(h.0, |h, b| (h ^ u64::from(*b)).wrapping_mul(0x0100_0000_01b3))) }
pub fn start_hash() -> Hashing { Hashing(0xcbf2_9ce4_8422_2325) }
fn wide(h: Hashing) -> [u8; 32] { let mut b = [0; 32]; b[..8].copy_from_slice(&h.0.to_le_bytes()); b }

pub fn header(tree: Hashing, nonce: Nonce) -> Header {
    Header { schema: 1, tree: Hash256(wide(tree)), toolchain: "1.98.0".into(), target: "x86_64".into(), cfg: vec![], overflow_checks: true, nonce: nonce.0 }
}
pub fn run_dir(n: Nonce) -> RelPath { RelPath::fixed("run").child(&n.0.iter().map(|b| format!("{b:02x}")).collect::<String>()).expect("hex digits are a name") }

/// `sampled N`, then one pinned engine: `pin BYTE`.
pub fn read_policy(raw: &Raw) -> Option<Policy> {
    let text = std::str::from_utf8(&raw.0).ok()?;
    let value = |k: &str| text.lines().find_map(|l| l.strip_prefix(k)).and_then(|v| v.trim().parse::<u64>().ok());
    let minimum = Evidence::Held { cover: Coverage::Sampled { n: value("sampled ")?, generator: Hash256([0; 32]) }, assumes: AssumptionSet(vec![]) };
    Some(Policy { minimum, pinned: Pins(BTreeSet::from([Digest([value("pin ")? as u8; 32])])), proved_meets_verified: true })
}
/// `law SUBJECT` a line.
pub fn derive_owed(raw: &Raw, policy: &Policy) -> Option<Owed> {
    std::str::from_utf8(&raw.0).ok()?.lines().map(|l| {
        let subject = SubjectKey(l.strip_prefix("law ")?.into());
        let statement = Hash256(wide(hash(start_hash(), &Raw(l.into()))));
        Some(Obligation { claim: ClaimId { kind: ClaimKind("law"), subject, statement }, minimum: policy.minimum.clone() })
    }).collect::<Option<Vec<_>>>().map(Owed)
}
/// What an engine printed is never a record. The adapter reads exactly `held N` or `refuted` and nothing else.
pub fn adapt(out: &Raw, claim: &ClaimId, engine: Digest, header: &Header) -> Option<Record> {
    let evidence = match std::str::from_utf8(&out.0).ok()?.trim() {
        "refuted" => Evidence::Refuted(Witness),
        other => Evidence::Held { cover: Coverage::Sampled { n: other.strip_prefix("held ")?.parse().ok()?, generator: Hash256([0; 32]) }, assumes: AssumptionSet(vec![]) },
    };
    Some(Record { claim: claim.clone(), evidence, engine, header: header.clone() })
}
fn hex(b: &[u8]) -> String { b.iter().map(|b| format!("{b:02x}")).collect() }
fn unhex<const N: usize>(s: &str) -> Option<[u8; N]> {
    let v: Option<Vec<u8>> = (0..s.len() / 2).map(|i| u8::from_str_radix(s.get(2 * i..2 * i + 2)?, 16).ok()).collect();
    v?.try_into().ok()
}
pub fn encode(r: &Record) -> Raw {
    let e = match &r.evidence { Evidence::Held { cover: Coverage::Sampled { n, .. }, .. } => format!("held {n}"), Evidence::Refuted(_) => "refuted".into(), _ => "none".into() };
    Raw(format!("{}\n{}\n{}\n{}\n{}\n{e}\n", hex(&r.header.nonce), hex(&r.header.tree.0), r.claim.subject.0, hex(&r.claim.statement.0), hex(&r.engine.0)).into_bytes())
}
pub fn decode(raw: &Raw, like: &Header) -> Option<Record> {
    let text = std::str::from_utf8(&raw.0).ok()?;
    let [nonce, tree, subject, statement, engine, e] = text.lines().collect::<Vec<_>>().try_into().ok()?;
    let header = Header { nonce: unhex(nonce)?, tree: Hash256(unhex(tree)?), ..like.clone() };
    let claim = ClaimId { kind: ClaimKind("law"), subject: SubjectKey(subject.into()), statement: Hash256(unhex(statement)?) };
    adapt(&Raw(e.into()), &claim, Digest(unhex(engine)?), &header)
}
pub fn arguments(o: &Obligation) -> Args { Args(vec![Text("check".into()), Text(o.claim.subject.0.clone())]) }
