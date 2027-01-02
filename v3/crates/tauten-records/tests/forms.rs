//! What is written is read back as it was, and nothing else is read.
use tauten_records::*;
use tauten_verdict::coverage::{Coverage, Points};
use tauten_verdict::hashes::{Hash256, Hashes};
use tauten_verdict::run::RunId;
use tauten_verdict::verdict::*;

fn hash(n: u8) -> Hash256 { Hash256([n; 32]) }
fn set(list: &[u8]) -> Hashes { Hashes::checked(list.iter().map(|n| hash(*n)).collect()).expect("it rises") }
fn claim() -> ClaimId { ClaimId { kind: hash(1), subject: hash(2), statement: hash(3) } }
fn job(issuer: Issuer, purpose: Purpose) -> Job { Job { claim: claim(), issuer, draw: 4, configuration: hash(5), purpose } }
fn held(points: Points, base: Base) -> Evidence { Evidence::Held { cover: Coverage::checked(points).expect("it covers something"), base, assumes: set(&[7, 8]) } }
/// Each variant of each type is in one of these.
fn records() -> Vec<Found> {
    let evidence = [
        Evidence::Refuted { witness: vec![0, 255] },
        held(Points::Sampled { n: u64::MAX, generator: hash(6), seed: 9 }, Base::Sampler),
        held(Points::Bounded { size: 3, domain: hash(6) }, Base::Explorer),
        held(Points::Replayed(set(&[1, 2])), Base::Replayer),
        held(Points::All, Base::Verifier),
        held(Points::All, Base::Kernel),
        held(Points::All, Base::Rule),
    ];
    let jobs = [job(Issuer::Tool, Purpose::Show), job(Issuer::Engine(hash(9)), Purpose::FreshDraw), job(Issuer::Tool, Purpose::Replay(hash(10)))];
    evidence.iter().flat_map(|e| jobs.iter().map(|j| Found { record: Record { job: j.clone(), evidence: e.clone() }, key: hash(11), run: [12; 16] })).collect()
}
fn outcome(red: Option<Vec<Reason>>) -> Outcome { Outcome { run: [1; 16], tree: hash(2), red, unchecked: vec![hash(4), hash(3)] } }

#[test]
fn what_is_written_is_read_back() {
    for r in records() {
        assert!(read_record(&write_record(&r)).is_ok_and(|back| back == r));
    }
    let j = job(Issuer::Tool, Purpose::Show);
    let all = vec![Reason::Error(RunError(hash(1))), Reason::NothingAskedFor, Reason::NotOwed(j.clone()), Reason::NotConcluded(j.clone()), Reason::Conflict(j), Reason::Refuted(claim()), Reason::NotShown(claim())];
    for o in [outcome(None), outcome(Some(all))] {
        assert!(read_result(&write_result(&o)).is_ok_and(|back| back == o));
    }
}
/// The forms of schema 1, byte for byte. A change here is another number.
#[test]
fn the_forms_of_schema_1() {
    let h = |n: u8| format!("{n:02x}").repeat(32);
    let (a, b, c, run) = (h(1), h(2), h(3), "0c".repeat(16));
    let job = format!(r#"{{"claim":{{"kind":"{a}","subject":"{b}","statement":"{c}"}},"issuer":{{"engine":"{}"}},"draw":4,"configuration":"{}","purpose":"fresh_draw"}}"#, h(9), h(5));
    let evidence = format!(r#"{{"held":{{"cover":{{"bounded":{{"size":3,"domain":"{}"}}}},"base":"explorer","assumes":["{}","{}"]}}}}"#, h(6), h(7), h(8));
    let found = Found { record: Record { job: self::job(Issuer::Engine(hash(9)), Purpose::FreshDraw), evidence: held(Points::Bounded { size: 3, domain: hash(6) }, Base::Explorer) }, key: hash(11), run: [12; 16] };
    assert_eq!(String::from_utf8(write_record(&found)).unwrap(), format!("{{\"schema\":1,\"run\":\"{run}\",\"key\":\"{}\",\"job\":{job},\"evidence\":{evidence}}}\n", h(11)));
    let red = write_result(&outcome(Some(vec![Reason::NothingAskedFor, Reason::NotConcluded(found.record.job)])));
    assert_eq!(String::from_utf8(red).unwrap(), format!("{{\"schema\":1,\"run\":\"{}\",\"tree\":\"{b}\",\"verdict\":{{\"red\":[\"nothing_asked_for\",{{\"not_concluded\":{job}}}]}},\"unchecked\":[\"{}\",\"{c}\"]}}\n", "01".repeat(16), h(4)));
}
/// The control of #536, and #400: another schema, an unknown field, a byte too many, a byte that does not decode.
#[test]
fn nothing_else_is_read() {
    let good = String::from_utf8(write_record(&records()[9])).unwrap();
    assert!(read_record(good.as_bytes()).is_ok());
    let with = |from: &str, to: &str| {
        assert!(good.contains(from), "{from}");
        read_record(good.replacen(from, to, 1).as_bytes()).err().unwrap_or_else(|| panic!("read with {to}"))
    };
    assert_eq!(with("\"schema\":1", "\"schema\":2"), Unreadable::Schema(2));
    // A later form is called that, whatever else is in it.
    assert_eq!(with("\"schema\":1", "\"schema\":2,\"new\":0"), Unreadable::Schema(2));
    assert!(matches!(with("\"schema\":1", "\"schema\":1,\"new\":0"), Unreadable::Form(_)));
    assert!(matches!(with("\"draw\":4", "\"draw\":4,\"draw\":5"), Unreadable::Form(_)));
    assert!(matches!(with("\"draw\":4", "\"draw\":4,\"extra\":5"), Unreadable::Form(_)));
    assert!(matches!(with("\"draw\":4,", ""), Unreadable::Form(_)));
    assert!(matches!(with("}\n", "}\n}"), Unreadable::Form(_)));
    assert_eq!(with("\"draw\":4", "\"draw\": 4"), Unreadable::NotAsWritten);
    assert_eq!(with("}\n", "}\n\n"), Unreadable::NotAsWritten);
    assert_eq!(with("0b0b", "0B0b"), Unreadable::NotAsWritten);
    assert!(matches!(with("0b0b", "0b"), Unreadable::Value(_)));
    assert!(matches!(with("0b0b", "0x0b"), Unreadable::Value(_)));
    let (one, two) = ("01".repeat(32), "02".repeat(32));
    let set = format!("[\"{one}\",\"{two}\"]");
    for no_set in [format!("[\"{two}\",\"{one}\"]"), format!("[\"{one}\",\"{one}\"]")] {
        assert_eq!(with(&set, &no_set), Unreadable::Value("a set that does not rise"));
    }
    assert_eq!(with(&format!("\"replayed\":{set}"), "\"replayed\":[]"), Unreadable::Value("a coverage of nothing"));
    let mut bytes = good.clone().into_bytes();
    bytes[20] = 0xff;
    assert!(read_record(&bytes).is_err() && read_record(b"").is_err());
    assert!(read_result(good.as_bytes()).is_err());
}
#[test]
fn a_result_is_of_its_run() {
    let build = Build { toolchain: hash(0), target: hash(0), features: vec![], cfg: vec![], overflow_checks: true, panic: Panic::Abort, profile: hash(0), env: vec![] };
    let header = |run: u8, tree: u8| Header { schema: SCHEMA, tree: hash(tree), build: build.clone(), run: RunId::drawn([run; 16]) };
    let owed = [Obligation { claim: claim(), minimum: Minimum::Structural }];
    let plan = Plan::checked(header(1, 2), false, vec![]).expect("no job is there twice");
    let green = verdict(&plan, &owed, &[], &[]);
    assert!(Outcome::of(plan.header(), &green, &[hash(4), hash(3)]).is_some_and(|o| o == outcome(None)));
    assert!(Outcome::of(&header(2, 2), &green, &[]).is_none() && Outcome::of(&header(1, 3), &green, &[]).is_none());
    let red = verdict(&plan, &[], &[], &[]);
    assert!(Outcome::of(plan.header(), &red, &[hash(4), hash(3)]).is_some_and(|o| o == outcome(Some(vec![Reason::NothingAskedFor]))));
    let empty = write_result(&outcome(Some(vec![])));
    assert!(read_result(&empty).err() == Some(Unreadable::Value("a red without a reason")));
}
