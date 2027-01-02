//! The written forms: a record, a manifest, and the ledger. Each says its schema, and a file with another one, or with anything in it
//! that is not known here, is not read. What is read back is what was written: the test below goes through both.
use crate::ledger::{Ack, Book, Failed, Failure, Row, What};
use crate::policy::{Amount, Floor, Tier};
use crate::manifest::{About, Entry, EntryKey, Manifest, Pin};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use tauten::design::verdict::{Base, ClaimId, Coverage, Evidence, Found, Hash256, Issuer, Job, Minimum, Purpose, Record};

pub const SCHEMA: u32 = 1;
type Hex = String;

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct RecordFile { schema: u32, kind: String, subject: String, statement: String, issuer: Option<Hex>, draw: u32, configuration: Hex, purpose: WirePurpose, key: Hex, run: Hex, evidence: WireEvidence }
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct ManifestFile { schema: u32, entries: Vec<(String, String, WireEntry)> }
/// The manifest that a run is compared with, and the commit that it is of.
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct BaseFile { commit: String, manifest: serde_json::Value }
#[derive(Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
enum WirePurpose { Show, FreshDraw, Replay(Hex) }
#[derive(Serialize, Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
enum WireFloor { Waived, Structural, Need { amount: WireAmount, bases: BTreeSet<u8> } }
#[derive(Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
enum WireAmount { Draws(u64), Bound(u8), All }
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct BookFile { schema: u32, entries: Vec<WireRow>, acks: Vec<WireAck> }
#[derive(Serialize, Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
enum WireFailure { Refuted(Vec<u8>), Unresolved(Vec<u8>), Unanswered { issuer: Option<Hex>, draw: u32, configuration: Hex, purpose: WirePurpose }, Unmet }
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct WireFailed { run: Hex, kind: String, subject: String, statement: String, promise: WireEntry, tasks: WireEntry, code: Hex, failure: WireFailure }
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct WireRow { tier: Tier, asked: WireMinimum, entry: WireFailed }
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct WireAck { code: BTreeMap<String, Hex>, list: Vec<WireFailed> }
#[derive(Serialize, Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
enum WireCoverage { Sampled { n: u64, generator: Hex, seed: u64 }, Bounded { size: u64, domain: Hex }, Replayed(Vec<Hex>), All }
#[derive(Serialize, Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
enum WireEvidence { Refuted(Vec<u8>), Held { cover: WireCoverage, base: u8, assumes: BTreeSet<String> } }
#[derive(Serialize, Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
enum WireMinimum { Waived, Structural, Need { cover: WireCoverage, bases: BTreeSet<u8>, assumes: BTreeSet<String> } }
#[derive(Serialize, Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
enum WireEntry {
    Promise { meaning: Hex, domain: Hex, generator: Hex, min: WireMinimum },
    Floor(WireFloor),
    Admits(BTreeSet<u8>),
    Tasks(BTreeSet<String>),
    Shown(Vec<WireEvidence>),
    Seconds(u32),
    Fixed(Hex),
    Relaxation(Hex),
}

const BASES: [Base; 6] = [Base::Rule, Base::Sampler, Base::Explorer, Base::Replayer, Base::Verifier, Base::Kernel];
const ABOUT: [(About, &str); 8] = [(About::Promise, "promise"), (About::Floor, "floor"), (About::Admits, "admits"), (About::Tasks, "tasks"), (About::Shown, "shown"),
    (About::Seconds, "seconds"), (About::Rest, "rest"), (About::Relaxation, "relaxation")];
/// The number of a base in the written form, as in `Judge.Base`.
pub fn base(b: Base) -> u8 { b as u8 }

pub fn hex(bytes: &[u8]) -> Hex { bytes.iter().map(|b| format!("{b:02x}")).collect() }
fn unhex<const N: usize>(s: &str) -> Result<[u8; N], String> {
    let digits: Option<Vec<u8>> = s.as_bytes().chunks(2).map(|c| u8::from_str_radix(std::str::from_utf8(c).ok()?, 16).ok()).collect();
    digits.and_then(|d| d.try_into().ok()).ok_or_else(|| format!("`{s}` is no name of {N} bytes"))
}
fn hash(s: &str) -> Result<Hash256, String> { Ok(Hash256(unhex(s)?)) }

fn cover_out(c: &Coverage) -> WireCoverage {
    match c {
        Coverage::Sampled { n, generator, seed } => WireCoverage::Sampled { n: *n, generator: hex(&generator.0), seed: *seed },
        Coverage::Bounded { size, domain } => WireCoverage::Bounded { size: *size, domain: hex(&domain.0) },
        Coverage::Replayed(runs) => WireCoverage::Replayed(runs.iter().map(|r| hex(&r.0)).collect()),
        Coverage::All => WireCoverage::All,
    }
}
fn cover_in(c: WireCoverage) -> Result<Coverage, String> {
    Ok(match c {
        WireCoverage::Sampled { n, generator, seed } => Coverage::Sampled { n, generator: hash(&generator)?, seed },
        WireCoverage::Bounded { size, domain } => Coverage::Bounded { size, domain: hash(&domain)? },
        WireCoverage::Replayed(runs) => Coverage::Replayed(runs.iter().map(|r| hash(r)).collect::<Result<_, _>>()?),
        WireCoverage::All => Coverage::All,
    })
}
fn base_in(b: u8) -> Result<Base, String> { BASES.get(usize::from(b)).copied().ok_or_else(|| format!("{b} is no base")) }
fn evidence_out(e: &Evidence) -> WireEvidence {
    match e {
        Evidence::Refuted { witness } => WireEvidence::Refuted(witness.clone()),
        Evidence::Held { cover, base: b, assumes } => WireEvidence::Held { cover: cover_out(cover), base: base(*b), assumes: assumes.clone() },
    }
}
fn evidence_in(e: WireEvidence) -> Result<Evidence, String> {
    Ok(match e {
        WireEvidence::Refuted(witness) => Evidence::Refuted { witness },
        WireEvidence::Held { cover, base, assumes } => Evidence::Held { cover: cover_in(cover)?, base: base_in(base)?, assumes },
    })
}
fn min_out(m: &Minimum) -> WireMinimum {
    match m {
        Minimum::Waived => WireMinimum::Waived,
        Minimum::Structural => WireMinimum::Structural,
        Minimum::Need { cover, bases, assumes } => WireMinimum::Need { cover: cover_out(cover), bases: bases.iter().map(|b| base(*b)).collect(), assumes: assumes.clone() },
    }
}
fn min_in(m: WireMinimum) -> Result<Minimum, String> {
    Ok(match m {
        WireMinimum::Waived => Minimum::Waived,
        WireMinimum::Structural => Minimum::Structural,
        WireMinimum::Need { cover, bases, assumes } => Minimum::Need { cover: cover_in(cover)?, bases: bases.into_iter().map(base_in).collect::<Result<_, _>>()?, assumes },
    })
}
fn purpose_out(p: Purpose) -> WirePurpose { match p { Purpose::Show => WirePurpose::Show, Purpose::FreshDraw => WirePurpose::FreshDraw, Purpose::Replay(of) => WirePurpose::Replay(hex(&of.0)) } }
fn purpose_in(p: WirePurpose) -> Result<Purpose, String> { Ok(match p { WirePurpose::Show => Purpose::Show, WirePurpose::FreshDraw => Purpose::FreshDraw, WirePurpose::Replay(of) => Purpose::Replay(hash(&of)?) }) }
fn issuer_out(i: &Issuer) -> Option<Hex> { match i { Issuer::Engine(digest) => Some(hex(&digest.0)), Issuer::Tool => None } }
fn issuer_in(i: Option<Hex>) -> Result<Issuer, String> { Ok(match i { Some(digest) => Issuer::Engine(hash(&digest)?), None => Issuer::Tool }) }
fn floor_out(f: &Floor) -> WireFloor {
    match f {
        Floor::Waived => WireFloor::Waived,
        Floor::Structural => WireFloor::Structural,
        Floor::Need { amount, bases } => WireFloor::Need { amount: match amount { Amount::Draws(n) => WireAmount::Draws(*n), Amount::Bound(k) => WireAmount::Bound(*k), Amount::All => WireAmount::All }, bases: bases.iter().map(|b| base(*b)).collect() },
    }
}
fn floor_in(f: WireFloor) -> Result<Floor, String> {
    Ok(match f {
        WireFloor::Waived => Floor::Waived,
        WireFloor::Structural => Floor::Structural,
        WireFloor::Need { amount, bases } => Floor::Need { amount: match amount { WireAmount::Draws(n) => Amount::Draws(n), WireAmount::Bound(k) => Amount::Bound(k), WireAmount::All => Amount::All }, bases: bases.into_iter().map(base_in).collect::<Result<_, _>>()? },
    })
}
fn entry_out(e: &Entry) -> WireEntry {
    match e {
        Entry::Promise { meaning, domain, generator, min } => WireEntry::Promise { meaning: hex(&meaning.0), domain: hex(&domain.0), generator: hex(&generator.0), min: min_out(min) },
        Entry::Floor(m) => WireEntry::Floor(floor_out(m)),
        Entry::Admits(all) => WireEntry::Admits(all.iter().map(|b| base(*b)).collect()),
        Entry::Tasks(all) => WireEntry::Tasks(all.clone()),
        Entry::Shown(all) => WireEntry::Shown(all.iter().map(evidence_out).collect()),
        Entry::Seconds(n) => WireEntry::Seconds(*n),
        Entry::Fixed(h) => WireEntry::Fixed(hex(&h.0)),
        Entry::Relaxation(h) => WireEntry::Relaxation(hex(&h.0)),
    }
}
fn entry_in(e: WireEntry) -> Result<Entry, String> {
    Ok(match e {
        WireEntry::Promise { meaning, domain, generator, min } => Entry::Promise { meaning: hash(&meaning)?, domain: hash(&domain)?, generator: hash(&generator)?, min: min_in(min)? },
        WireEntry::Floor(m) => Entry::Floor(floor_in(m)?),
        WireEntry::Admits(all) => Entry::Admits(all.into_iter().map(base_in).collect::<Result<_, _>>()?),
        WireEntry::Tasks(all) => Entry::Tasks(all),
        WireEntry::Shown(all) => Entry::Shown(all.into_iter().map(evidence_in).collect::<Result<_, _>>()?),
        WireEntry::Seconds(n) => Entry::Seconds(n),
        WireEntry::Fixed(h) => Entry::Fixed(hash(&h)?),
        WireEntry::Relaxation(h) => Entry::Relaxation(hash(&h)?),
    })
}

fn parse<T: for<'a> Deserialize<'a>>(bytes: &[u8]) -> Result<T, String> {
    #[derive(Deserialize)]
    struct Any { schema: u32 }
    let found: Any = serde_json::from_slice(bytes).map_err(|e| format!("no schema: {e}"))?;
    if found.schema != SCHEMA { return Err(format!("schema {}, and this tool reads {SCHEMA}", found.schema)) }
    serde_json::from_slice(bytes).map_err(|e| e.to_string())
}

pub fn write_record(f: &Found) -> Vec<u8> {
    let Job { claim, issuer, draw, configuration, purpose } = &f.record.job;
    let file = RecordFile {
        schema: SCHEMA, kind: claim.kind.clone(), subject: claim.subject.clone(), statement: claim.statement.clone(),
        issuer: issuer_out(issuer),
        draw: *draw, configuration: hex(&configuration.0), purpose: purpose_out(*purpose), key: hex(&f.key.0), run: hex(&f.run), evidence: evidence_out(&f.record.evidence),
    };
    serde_json::to_vec_pretty(&file).expect("plain data")
}
pub fn read_record(bytes: &[u8]) -> Result<Found, String> {
    let f: RecordFile = parse(bytes)?;
    let job = Job {
        claim: ClaimId { kind: f.kind, subject: f.subject, statement: f.statement },
        issuer: issuer_in(f.issuer)?,
        draw: f.draw,
        configuration: hash(&f.configuration)?,
        purpose: purpose_in(f.purpose)?,
    };
    Ok(Found { record: Record { job, evidence: evidence_in(f.evidence)? }, key: hash(&f.key)?, run: unhex(&f.run)? })
}
pub fn write_manifest(m: &Manifest) -> Vec<u8> {
    let name = |a: About| match a { About::Pin(pin) => pin.name(), a => ABOUT.iter().find(|(b, _)| *b == a).expect("the list has every kind").1.to_owned() };
    serde_json::to_vec_pretty(&ManifestFile { schema: SCHEMA, entries: m.iter().map(|(k, e)| (name(k.about), k.subject.clone(), entry_out(e))).collect() }).expect("plain data")
}
pub fn read_manifest(bytes: &[u8]) -> Result<Manifest, String> {
    let f: ManifestFile = parse(bytes)?;
    let mut all = Manifest::new();
    for (about, subject, entry) in f.entries {
        let of = match Pin::ALL.into_iter().find(|p| p.name() == about) {
            Some(pin) if subject.is_empty() => pin.key(),
            Some(_) => return Err(format!("the pin of the {about} is about nothing else")),
            None => EntryKey { about: ABOUT.iter().find(|(_, n)| *n == about).ok_or_else(|| format!("no entry is about `{about}`"))?.0, subject },
        };
        if all.insert(of, entry_in(entry)?).is_some() { return Err(format!("two entries for one key, about `{about}`")) }
    }
    Ok(all)
}
/// What the server hands to a run, and writes as a ref of the repository. What the manifest is, is read apart from it.
pub fn write_base(commit: &str, manifest: &[u8]) -> Vec<u8> {
    serde_json::to_vec_pretty(&BaseFile { commit: commit.into(), manifest: serde_json::from_slice(manifest).expect("a manifest is JSON") }).expect("plain data")
}
pub fn read_base(bytes: &[u8]) -> Result<(String, Result<Manifest, String>), String> {
    let BaseFile { commit, manifest } = serde_json::from_slice(bytes).map_err(|e| format!("no base: {e}"))?;
    Ok((commit, read_manifest(&serde_json::to_vec(&manifest).expect("plain data"))))
}
/// **The entries of a stored manifest, each by its name.** One that this tool cannot read has no value, and so has every one of a file with
/// another schema, where the same words may mean another thing. A file that does not even list its entries is an error.
pub fn entries_by_name(bytes: &[u8]) -> Result<Vec<(String, Option<(EntryKey, Entry)>)>, String> {
    #[derive(Deserialize)]
    struct Any { schema: u32, entries: Vec<(String, String, serde_json::Value)> }
    let file: Any = serde_json::from_slice(bytes).map_err(|e| e.to_string())?;
    Ok(file.entries.into_iter().map(|(about, subject, entry)| {
        let name = format!("{about} {subject}").trim_end().to_owned();
        let one = serde_json::json!({ "schema": file.schema, "entries": [(about, subject, entry)] });
        (name, read_manifest(&serde_json::to_vec(&one).expect("plain data")).ok().and_then(|mut one| one.pop_first()))
    }).collect())
}
fn failed_out(Failed { run, what }: &Failed) -> WireFailed {
    let What { claim, promise, tasks, code, failure } = what;
    WireFailed { run: hex(run), kind: claim.kind.clone(), subject: claim.subject.clone(), statement: claim.statement.clone(), promise: entry_out(promise), tasks: entry_out(tasks), code: hex(&code.0), failure: match failure {
        Failure::Refuted(w) => WireFailure::Refuted(w.clone()),
        Failure::Unresolved(w) => WireFailure::Unresolved(w.clone()),
        Failure::Unanswered(job) => WireFailure::Unanswered { issuer: issuer_out(&job.issuer), draw: job.draw, configuration: hex(&job.configuration.0), purpose: purpose_out(job.purpose) },
        Failure::Unmet => WireFailure::Unmet,
    } }
}
fn failed_in(f: WireFailed) -> Result<Failed, String> {
    let claim = ClaimId { kind: f.kind, subject: f.subject, statement: f.statement };
    let failure = match f.failure {
        WireFailure::Refuted(w) => Failure::Refuted(w),
        WireFailure::Unresolved(w) => Failure::Unresolved(w),
        WireFailure::Unanswered { issuer, draw, configuration, purpose } => Failure::Unanswered(Job { claim: claim.clone(), issuer: issuer_in(issuer)?, draw, configuration: hash(&configuration)?, purpose: purpose_in(purpose)? }),
        WireFailure::Unmet => Failure::Unmet,
    };
    Ok(Failed { run: unhex(&f.run)?, what: What { claim, promise: entry_in(f.promise)?, tasks: entry_in(f.tasks)?, code: hash(&f.code)?, failure } })
}
pub fn write_book(b: &Book) -> Vec<u8> {
    let acks = b.acks.iter().map(|a| WireAck { code: a.code.iter().map(|(name, code)| (name.clone(), hex(&code.0))).collect(), list: a.list.iter().map(failed_out).collect() }).collect();
    serde_json::to_vec_pretty(&BookFile { schema: SCHEMA, entries: b.entries.iter().map(|r| WireRow { tier: r.tier, asked: min_out(&r.asked), entry: failed_out(&r.entry) }).collect(), acks }).expect("plain data")
}
pub fn read_book(bytes: &[u8]) -> Result<Book, String> {
    let f: BookFile = parse(bytes)?;
    let all = |list: Vec<WireFailed>| list.into_iter().map(failed_in).collect::<Result<Vec<_>, _>>();
    let acks = f.acks.into_iter().map(|a| Ok(Ack { code: a.code.into_iter().map(|(name, code)| Ok((name, hash(&code)?))).collect::<Result<_, String>>()?, list: all(a.list)? })).collect::<Result<_, String>>()?;
    Ok(Book { entries: f.entries.into_iter().map(|r| Ok(Row { tier: r.tier, asked: min_in(r.asked)?, entry: failed_in(r.entry)? })).collect::<Result<_, String>>()?, acks })
}
/// The file of the cache that holds the record of a job for an input.
pub fn cached_as(job: &Job, key: &Hash256) -> String {
    let of = serde_json::json!([job.claim.kind, job.claim.subject, job.claim.statement, match job.issuer { Issuer::Engine(d) => hex(&d.0), Issuer::Tool => "tool".into() }, job.draw, hex(&job.configuration.0), purpose_out(job.purpose), hex(&key.0)]);
    format!("{}.json", hex(&sketch_facts::hash_of(&of).0[..16]))
}

#[cfg(test)]
mod tests {
    use super::*;
    fn h(n: u8) -> Hash256 { Hash256([n; 32]) }
    fn coverages() -> Vec<Coverage> { vec![Coverage::Sampled { n: 3, generator: h(1), seed: u64::MAX }, Coverage::Bounded { size: 2, domain: h(2) }, Coverage::Replayed([h(3), h(4)].into()), Coverage::All] }

    #[test]
    fn what_was_written_is_read_back() {
        let held = |cover| Evidence::Held { cover, base: Base::Replayer, assumes: ["a".into()].into() };
        let job = |issuer, purpose| Job { claim: ClaimId { kind: "law".into(), subject: "f".into(), statement: "l".into() }, issuer, draw: 7, configuration: h(6), purpose };
        for evidence in coverages().into_iter().map(held).chain([Evidence::Refuted { witness: vec![0, 255] }]) {
            for (issuer, purpose) in [(Issuer::Tool, Purpose::Show), (Issuer::Engine(h(9)), Purpose::FreshDraw), (Issuer::Tool, Purpose::Replay(h(7)))] {
                let found = Found { record: Record { job: job(issuer, purpose), evidence: evidence.clone() }, key: h(8), run: [1; 16] };
                assert_eq!(read_record(&write_record(&found)), Ok(found));
            }
        }
        let needs = coverages().into_iter().map(|cover| Minimum::Need { cover, bases: BASES.into(), assumes: ["b".into()].into() });
        let mut m: Manifest = needs.chain([Minimum::Waived, Minimum::Structural]).enumerate().flat_map(|(n, min)| {
            [(EntryKey { about: About::Promise, subject: n.to_string() }, Entry::Promise { meaning: h(1), domain: h(2), generator: h(3), min })]
        }).collect();
        for (n, entry) in [Entry::Admits(BASES.into()), Entry::Tasks(["t".into()].into()), Entry::Shown(coverages().into_iter().map(held).collect()), Entry::Seconds(9), Entry::Fixed(h(1)), Entry::Relaxation(h(2))].into_iter().enumerate() {
            m.insert(EntryKey { about: ABOUT[n].0, subject: "x".into() }, entry);
        }
        for (n, amount) in [Amount::Draws(3), Amount::Bound(2), Amount::All].into_iter().enumerate() {
            m.insert(EntryKey { about: About::Floor, subject: n.to_string() }, Entry::Floor(Floor::Need { amount, bases: BASES.into() }));
        }
        for pin in Pin::ALL { m.insert(pin.key(), Entry::Fixed(h(pin.name().len() as u8))); }
        assert_eq!(read_manifest(&write_manifest(&m)).as_ref(), Ok(&m));
        let promise = m.values().find(|e| matches!(e, Entry::Promise { .. })).unwrap().clone();
        let failed = |failure| Failed { run: [3; 16], what: What { claim: ClaimId { kind: "law".into(), subject: "f".into(), statement: "l".into() }, promise: promise.clone(), tasks: Entry::Tasks(["t".into()].into()), code: h(4), failure } };
        let book = Book { entries: [failed(Failure::Refuted(vec![0, 255])), failed(Failure::Unresolved(vec![1])), failed(Failure::Unanswered(job(Issuer::Engine(h(9)), Purpose::Replay(h(7))))), failed(Failure::Unmet)].into_iter().zip(Tier::ALL).map(|(entry, tier)| Row { tier, asked: Minimum::Need { cover: Coverage::All, bases: BASES.into(), assumes: ["b".into()].into() }, entry }).collect(), acks: vec![Ack { code: [("law f l".into(), h(4))].into(), list: vec![failed(Failure::Unmet)] }] };
        assert_eq!(read_book(&write_book(&book)), Ok(book));
    }
    #[test]
    fn a_file_with_anything_unknown_is_not_read() {
        let manifest = String::from_utf8(write_manifest(&Manifest::new())).unwrap();
        assert!(read_manifest(manifest.replace("\"schema\": 1", "\"schema\": 2").as_bytes()).unwrap_err().contains("schema 2"));
        assert!(read_manifest(manifest.replace("\"schema\": 1", "\"schema\": 1, \"waived\": 3").as_bytes()).is_err());
        assert!(read_manifest(b"").is_err());
        let with = |all: &str| read_manifest(format!("{{\"schema\": 1, \"entries\": [{all}]}}").as_bytes());
        let of = |about: &str, subject: &str| format!("[\"{about}\", \"{subject}\", {{\"seconds\": 1}}]");
        assert!(with(&of("tool", "")).is_ok());
        for bad in [of("pin", "tauten"), of("engine tauten", ""), of("tool", "x"), [of("tool", ""), of("tool", "")].join(",")] { assert!(with(&bad).is_err(), "{bad}"); }
    }
    #[test]
    fn an_entry_that_is_not_known_has_its_name_and_no_value() {
        let text = |schema: u32| format!("{{\"schema\": {schema}, \"entries\": [[\"seconds\", \"a\", {{\"seconds\": 1}}], [\"tool\", \"\", {{\"later\": 1}}], [\"later\", \"x\", {{\"seconds\": 1}}]]}}").into_bytes();
        let names = |schema| entries_by_name(&text(schema)).unwrap().into_iter().map(|(name, e)| format!("{name}: {}", e.is_some())).collect::<Vec<_>>();
        assert_eq!(names(SCHEMA), ["seconds a: true", "tool: false", "later x: false"]);
        assert_eq!(names(SCHEMA + 1), ["seconds a: false", "tool: false", "later x: false"]);
        assert!(entries_by_name(b"{}").is_err());
    }
}
