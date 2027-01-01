//! The written forms: a record, and a manifest. Each says its schema, and a file with another one, or with anything in it
//! that is not known here, is not read. What is read back is what was written: the test below goes through both.
use crate::manifest::{About, Entry, EntryKey, Manifest};
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;
use tauten::design::verdict::{Base, ClaimId, Coverage, Evidence, Found, Hash256, Issuer, Job, Minimum, Purpose, Record};

pub const SCHEMA: u32 = 1;
type Hex = String;

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct RecordFile { schema: u32, kind: String, subject: String, statement: Hex, issuer: Option<Hex>, draw: u32, configuration: Hex, purpose: u8, key: Hex, run: Hex, evidence: WireEvidence }
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct ManifestFile { schema: u32, entries: Vec<(String, String, WireEntry)> }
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
    Floor(WireMinimum),
    Admits(BTreeSet<u8>),
    Tasks(BTreeSet<String>),
    Shown(Vec<WireEvidence>),
    Seconds(u32),
    Fixed(Hex),
    Relaxation(Hex),
}

const BASES: [Base; 6] = [Base::Rule, Base::Sampler, Base::Explorer, Base::Replayer, Base::Verifier, Base::Kernel];
const PURPOSES: [Purpose; 3] = [Purpose::Show, Purpose::FreshDraw, Purpose::Replay];
const ABOUT: [(About, &str); 9] = [(About::Promise, "promise"), (About::Floor, "floor"), (About::Admits, "admits"), (About::Tasks, "tasks"), (About::Shown, "shown"),
    (About::Seconds, "seconds"), (About::Pin, "pin"), (About::Rest, "rest"), (About::Relaxation, "relaxation")];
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
fn entry_out(e: &Entry) -> WireEntry {
    match e {
        Entry::Promise { meaning, domain, generator, min } => WireEntry::Promise { meaning: hex(&meaning.0), domain: hex(&domain.0), generator: hex(&generator.0), min: min_out(min) },
        Entry::Floor(m) => WireEntry::Floor(min_out(m)),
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
        WireEntry::Floor(m) => Entry::Floor(min_in(m)?),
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
        schema: SCHEMA, kind: claim.kind.clone(), subject: claim.subject.clone(), statement: hex(&claim.statement.0),
        issuer: match issuer { Issuer::Engine(digest) => Some(hex(&digest.0)), Issuer::Tool => None },
        draw: *draw, configuration: hex(&configuration.0), purpose: *purpose as u8, key: hex(&f.key.0), run: hex(&f.run), evidence: evidence_out(&f.record.evidence),
    };
    serde_json::to_vec_pretty(&file).expect("plain data")
}
pub fn read_record(bytes: &[u8]) -> Result<Found, String> {
    let f: RecordFile = parse(bytes)?;
    let job = Job {
        claim: ClaimId { kind: f.kind, subject: f.subject, statement: hash(&f.statement)? },
        issuer: match f.issuer { Some(digest) => Issuer::Engine(hash(&digest)?), None => Issuer::Tool },
        draw: f.draw,
        configuration: hash(&f.configuration)?,
        purpose: PURPOSES.get(usize::from(f.purpose)).copied().ok_or("no such purpose")?,
    };
    Ok(Found { record: Record { job, evidence: evidence_in(f.evidence)? }, key: hash(&f.key)?, run: unhex(&f.run)? })
}
pub fn write_manifest(m: &Manifest) -> Vec<u8> {
    let name = |a: About| ABOUT.iter().find(|(b, _)| *b == a).expect("the list has every kind").1.to_owned();
    serde_json::to_vec_pretty(&ManifestFile { schema: SCHEMA, entries: m.iter().map(|(k, e)| (name(k.about), k.subject.clone(), entry_out(e))).collect() }).expect("plain data")
}
pub fn read_manifest(bytes: &[u8]) -> Result<Manifest, String> {
    let f: ManifestFile = parse(bytes)?;
    f.entries.into_iter().map(|(about, subject, entry)| {
        let about = ABOUT.iter().find(|(_, n)| *n == about).ok_or_else(|| format!("no entry is about `{about}`"))?.0;
        Ok((EntryKey { about, subject }, entry_in(entry)?))
    }).collect()
}
/// The file of the cache that holds the record of a job for an input.
pub fn cached_as(job: &Job, key: &Hash256) -> String {
    let of = serde_json::json!([job.claim.kind, job.claim.subject, hex(&job.claim.statement.0), match job.issuer { Issuer::Engine(d) => hex(&d.0), Issuer::Tool => "tool".into() }, job.draw, hex(&job.configuration.0), job.purpose as u8, hex(&key.0)]);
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
        let job = |issuer, purpose| Job { claim: ClaimId { kind: "law".into(), subject: "f".into(), statement: h(5) }, issuer, draw: 7, configuration: h(6), purpose };
        for evidence in coverages().into_iter().map(held).chain([Evidence::Refuted { witness: vec![0, 255] }]) {
            for (issuer, purpose) in [(Issuer::Tool, Purpose::Show), (Issuer::Engine(h(9)), Purpose::FreshDraw), (Issuer::Tool, Purpose::Replay)] {
                let found = Found { record: Record { job: job(issuer, purpose), evidence: evidence.clone() }, key: h(8), run: [1; 16] };
                assert_eq!(read_record(&write_record(&found)), Ok(found));
            }
        }
        let needs = coverages().into_iter().map(|cover| Minimum::Need { cover, bases: BASES.into(), assumes: ["b".into()].into() });
        let mut m: Manifest = needs.chain([Minimum::Waived, Minimum::Structural]).enumerate().flat_map(|(n, min)| {
            [(EntryKey { about: About::Floor, subject: n.to_string() }, Entry::Floor(min.clone())), (EntryKey { about: About::Promise, subject: n.to_string() }, Entry::Promise { meaning: h(1), domain: h(2), generator: h(3), min })]
        }).collect();
        for (n, entry) in [Entry::Admits(BASES.into()), Entry::Tasks(["t".into()].into()), Entry::Shown(coverages().into_iter().map(held).collect()), Entry::Seconds(9), Entry::Fixed(h(1)), Entry::Relaxation(h(2))].into_iter().enumerate() {
            m.insert(EntryKey { about: ABOUT[n].0, subject: "x".into() }, entry);
        }
        assert_eq!(read_manifest(&write_manifest(&m)), Ok(m));
    }
    #[test]
    fn a_file_with_anything_unknown_is_not_read() {
        let manifest = String::from_utf8(write_manifest(&Manifest::new())).unwrap();
        assert!(read_manifest(manifest.replace("\"schema\": 1", "\"schema\": 2").as_bytes()).unwrap_err().contains("schema 2"));
        assert!(read_manifest(manifest.replace("\"schema\": 1", "\"schema\": 1, \"waived\": 3").as_bytes()).is_err());
        assert!(read_manifest(b"").is_err());
    }
}
