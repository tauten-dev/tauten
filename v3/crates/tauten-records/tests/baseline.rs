//! The stored form of the baseline and of an acknowledgement: read back as it was with the id that the caller kept, and not otherwise.
use tauten_ratchet::*;
use tauten_records::*;
use tauten_verdict::coverage::{Coverage, Points};
use tauten_verdict::hashes::{Hash256, Hashes};
use tauten_verdict::run::RunId;
use tauten_verdict::verdict::*;

fn hash(n: u8) -> Hash256 { Hash256([n; 32]) }
fn set(list: &[u8]) -> Hashes { Hashes::checked(list.iter().map(|n| hash(*n)).collect()).expect("it rises") }
fn claim(n: u8) -> ClaimId { ClaimId { kind: hash(1), subject: hash(2), statement: hash(n) } }
fn cover(points: Points) -> Coverage { Coverage::checked(points).expect("it covers something") }

struct Run { header: Header, green: Green, files: Stated }
fn run(n: u8, entries: Vec<(Key, Entry)>, shown: &[(ClaimId, Evidence)]) -> Run {
    let build = Build { toolchain: hash(0), target: hash(0), features: vec![], cfg: vec![], overflow_checks: true, panic: Panic::Abort, profile: hash(0), env: vec![] };
    let header = Header { schema: SCHEMA, tree: hash(n), build, run: RunId::drawn([n; 16]) };
    let (mut jobs, mut found, mut owed) = (vec![], vec![], vec![Obligation { claim: claim(0), minimum: Minimum::Structural }]);
    for (i, (claim, evidence)) in shown.iter().enumerate() {
        let Evidence::Held { base, .. } = evidence else { panic!("it held") };
        let job = Job { claim: claim.clone(), issuer: Issuer::Tool, draw: i as u32, configuration: hash(0), purpose: Purpose::Show };
        jobs.push(Planned { job: job.clone(), key: hash(0), grant: Grant { cover: cover(Points::All), base: *base, assumes: set(&[]) } });
        found.push(Found { record: Record { job, evidence: evidence.clone() }, key: hash(0), run: [n; 16] });
        owed.push(Obligation { claim: claim.clone(), minimum: Minimum::Structural });
    }
    let Verdict::Green(green) = verdict(&Plan::checked(header.clone(), false, jobs).expect("each job once"), &owed, &found, &[]) else { panic!("a red run") };
    Run { files: Stated::checked(hash(n), entries).unwrap_or_else(|_| panic!("a flaw")), header, green }
}
fn count(b: &Baseline, r: &Run) -> Count { b.count(&r.header, &r.green, &r.files, &[]).unwrap_or_else(|_| panic!("no number")) }
fn merge(b: &mut Baseline, r: &Run) {
    let reads: Vec<Read> = count(b, r).unread().iter().map(Loss::acknowledge).collect();
    assert!(b.merge(&r.header, &r.green, &r.files, &reads).is_ok());
}
fn promise(n: u8, minimum: Minimum) -> (Key, Entry) {
    (Key::Promise(claim(n)), Entry::Promise(Promise { meaning: hash(3), domain: hash(4), generator: hash(5), minimum: Least::of(minimum), bounds: Bounds { names: 6, commands: 7, steps: 8 } }))
}
/// Each variant of each type is in one of its two merges.
fn full() -> Baseline {
    let all = |b: Base| Evidence::Held { cover: cover(Points::All), base: b, assumes: set(&[1, 2]) };
    let bases = || vec![Base::Kernel, Base::Rule, Base::Sampler, Base::Explorer, Base::Replayer, Base::Verifier];
    let need = Minimum::Need { cover: cover(Points::Bounded { size: 2, domain: hash(1) }), bases: bases(), assumes: set(&[1, 2]) };
    let more = vec![
        promise(1, need), promise(2, Minimum::Structural), promise(3, Minimum::Waived), (Key::Waiver(claim(3)), Entry::Waiver { meaning: hash(3), content: hash(1) }),
        (Key::Tasks(claim(1)), Entry::Tasks(set(&[1, 2]))), (Key::Pin(hash(1)), Entry::Fixed(hash(2))), (Key::Gate(hash(1)), Entry::Fixed(hash(2))),
        (Key::Objective(hash(1)), Entry::Fixed(hash(2))), (Key::Rest, Entry::Fixed(hash(3))), (Key::Budget(hash(1)), Entry::Budget(set(&[1, 2]))), (Key::Relaxation(hash(1)), Entry::Relaxation { of: None, content: hash(2) }),
        (Key::Relaxation(hash(2)), Entry::Relaxation { of: Some(Promised { claim: claim(1), meaning: hash(3) }), content: hash(2) }),
    ];
    let shown = [(claim(1), all(Base::Verifier)), (claim(1), all(Base::Kernel)), (claim(2), Evidence::Held { cover: cover(Points::Sampled { n: 9, generator: hash(1), seed: u64::MAX }), base: Base::Sampler, assumes: set(&[]) }),
        (claim(2), Evidence::Held { cover: cover(Points::Replayed(set(&[1]))), base: Base::Replayer, assumes: set(&[]) })];
    let mut b = Baseline::first();
    merge(&mut b, &run(1, built_in().into_iter().chain(more).collect(), &shown));
    // Nothing is stated, so each entry of the built-in policy is taken out, and then each is there again.
    merge(&mut b, &run(2, vec![(Key::Floor(ClaimKind::Law, Tier::A), Entry::Floor(Floor::Waived))], &[]));
    merge(&mut b, &run(3, built_in(), &[]));
    b
}

#[test]
fn a_baseline_is_read_back_with_its_id() {
    for b in [Baseline::first(), full()] {
        let file = write_baseline(&b);
        let back = read_baseline(&file, b.id()).unwrap_or_else(|e| panic!("{e:?}"));
        assert!(back.id() == b.id() && back.history() == b.history() && back.entries() == b.entries() && write_baseline(&back) == file);
    }
}
#[test]
fn another_history_is_not_read() {
    let b = full();
    let good = String::from_utf8(write_baseline(&b)).unwrap();
    let other = Err(Unreadable::Value("a history that is not the one of this id"));
    let read = |text: &str, id| read_baseline(text.as_bytes(), id).map(|_| ());
    assert!(read(&good, b.id()).is_ok());
    // A file of its own making, one that is older, and the right one with another id.
    assert_eq!(read(std::str::from_utf8(&write_baseline(&Baseline::first())).unwrap(), b.id()), other);
    assert_eq!(read(&good, Baseline::first().id()), other);
    let with = |from: &str, to: &str| {
        assert!(good.contains(from), "{from}");
        read(&good.replacen(from, to, 1), b.id())
    };
    assert_eq!(with("\"read\":true", "\"read\":false"), other);
    assert_eq!(with("\"names\":6", "\"names\":9"), other);
    assert_eq!(with("\"seconds\":3600", "\"seconds\":3601"), other);
    assert_eq!(with("\"schema\":1", "\"schema\":2"), Err(Unreadable::Schema(2)));
    assert_eq!(with("\"names\":6", "\"names\": 6"), Err(Unreadable::NotAsWritten));
    assert!(matches!(with("\"names\":6", "\"names\":6,\"more\":1"), Err(Unreadable::Form(_))));
    assert!(matches!(with("\"names\":6,", ""), Err(Unreadable::Form(_))));
    assert!(matches!(with("\"steps\":[", "\"more\":1,\"steps\":["), Err(Unreadable::Form(_))));
}
/// #600, point 1: a value has one spelling. Another order, a member twice, or less beside more says the same and is not read.
#[test]
fn another_spelling_is_not_read() {
    let b = full();
    let good = String::from_utf8(write_baseline(&b)).unwrap();
    let all = r#""rule","sampler","explorer","replayer","verifier","kernel""#;
    let mut two = Baseline::first();
    let admits = |list: &[Base]| built_in().into_iter().map(|(k, e)| if k == Key::Admits(Strength::Proved) { (k, Entry::Admits(Bases::of(list))) } else { (k, e) }).collect::<Vec<_>>();
    merge(&mut two, &run(1, admits(&[Base::Kernel, Base::Verifier, Base::Kernel]), &[]));
    let strength = String::from_utf8(write_baseline(&two)).unwrap();
    let shown = |base: &str| format!(r#"{{"cover":"all","base":"{base}","assumes":["{}","{}"]}}"#, "01".repeat(32), "02".repeat(32));
    let (one, other) = (shown("verifier"), shown("kernel"));
    for (b, file, from, to) in [
        (&two, &strength, r#"["verifier","kernel"]"#, r#"["kernel","verifier"]"#.to_owned()),
        (&two, &strength, r#"["verifier","kernel"]"#, r#"["verifier","kernel","kernel"]"#.to_owned()),
        (&b, &good, all, r#""kernel","rule","sampler","explorer","replayer","verifier""#.to_owned()),
        (&b, &good, all, format!("\"rule\",{all}")),
        (&b, &good, &format!("[{one},{other}]"), format!("[{other},{one}]")),
        (&b, &good, &format!("[{one},{other}]"), format!("[{one},{one},{other}]")),
    ] {
        assert!(file.contains(from), "{from} is not in {file}");
        assert!(read_baseline(file.as_bytes(), b.id()).is_ok());
        assert_eq!(read_baseline(file.replacen(from, &to, 1).as_bytes(), b.id()).map(|_| ()), Err(Unreadable::NotAsWritten), "{to}");
    }
}
/// An acknowledgement in a file is that of a loss in the count at hand, or none: not of another run with the same change.
#[test]
fn an_acknowledgement_is_read_for_its_count() {
    let mut b = Baseline::first();
    merge(&mut b, &run(1, built_in(), &[]));
    let slower = || built_in().into_iter().map(|(k, e)| if k == Key::Seconds(Tier::A) { (k, Entry::Seconds(11)) } else { (k, e) }).collect::<Vec<_>>();
    let (this, next) = (run(2, slower(), &[]), run(3, slower(), &[]));
    let losses = count(&b, &this);
    let file = write_acknowledgement(&losses.unread()[0].acknowledge());
    let h = |b: &[u8]| b.iter().map(|b| format!("{b:02x}")).collect::<String>();
    let text = format!("{{\"schema\":1,\"baseline\":\"{}\",\"run\":\"{}\",\"tree\":\"{}\",\"key\":{{\"seconds\":\"a\"}},\"before\":{{\"seconds\":10}},\"after\":{{\"seconds\":11}}}}\n", h(&b.id().0), h(&[2; 16]), h(&[2; 32]));
    assert_eq!(String::from_utf8(file.clone()).unwrap(), text);

    let read = read_acknowledgement(&file, &losses).expect("it is of this count");
    assert!(read_acknowledgement(&file, &count(&b, &next)).is_none());
    assert!(read_acknowledgement(text.replace("11", "12").as_bytes(), &losses).is_none() && read_acknowledgement(b"", &losses).is_none());
    assert!(b.merge(&next.header, &next.green, &next.files, std::slice::from_ref(&read)).is_err());
    assert!(b.merge(&this.header, &this.green, &this.files, &[read]).is_ok());
}
/// The form of schema 1, byte for byte. A change here is another number.
#[test]
fn the_form_of_schema_1() {
    let mut b = Baseline::first();
    let more = vec![promise(1, Minimum::Structural), (Key::Pin(hash(1)), Entry::Fixed(hash(2))),
        (Key::Waiver(claim(1)), Entry::Waiver { meaning: hash(3), content: hash(4) }), (Key::Relaxation(hash(1)), Entry::Relaxation { of: Some(Promised { claim: claim(1), meaning: hash(3) }), content: hash(4) }),
        (Key::Relaxation(hash(2)), Entry::Relaxation { of: None, content: hash(4) })];
    merge(&mut b, &run(1, built_in().into_iter().filter(|(k, _)| *k != Key::Floor(ClaimKind::EveryAnswer, Tier::D)).chain(more).collect(), &[(claim(1), Evidence::Held { cover: cover(Points::All), base: Base::Kernel, assumes: set(&[]) })]));
    let h = |n: u8| format!("{n:02x}").repeat(32);
    let c = format!("{{\"kind\":\"{}\",\"subject\":\"{}\",\"statement\":\"{}\"}}", h(1), h(2), h(1));
    let steps = [
        format!("{{\"key\":{{\"promise\":{c}}},\"after\":{{\"promise\":{{\"meaning\":\"{}\",\"domain\":\"{}\",\"generator\":\"{}\",\"minimum\":\"structural\",\"names\":6,\"commands\":7,\"steps\":8}}}},\"read\":false}}", h(3), h(4), h(5)),
        format!("{{\"key\":{{\"shown\":{c}}},\"after\":{{\"shown\":[{{\"cover\":\"all\",\"base\":\"kernel\",\"assumes\":[]}}]}},\"read\":false}}"),
        format!("{{\"key\":{{\"waiver\":{c}}},\"after\":{{\"waiver\":{{\"meaning\":\"{}\",\"content\":\"{}\"}}}},\"read\":true}}", h(3), h(4)),
        "{\"key\":{\"floor\":[\"every_answer\",\"d\"]},\"after\":null,\"read\":true}".to_owned(),
        format!("{{\"key\":{{\"pin\":\"{}\"}},\"after\":{{\"fixed\":\"{}\"}},\"read\":false}}", h(1), h(2)),
        format!("{{\"key\":{{\"relaxation\":\"{}\"}},\"after\":{{\"relaxation\":{{\"of\":{{\"claim\":{c},\"meaning\":\"{}\"}},\"content\":\"{}\"}}}},\"read\":true}}", h(1), h(3), h(4)),
        format!("{{\"key\":{{\"relaxation\":\"{}\"}},\"after\":{{\"relaxation\":{{\"of\":null,\"content\":\"{}\"}}}},\"read\":true}}", h(2), h(4)),
    ];
    let text = format!("{{\"schema\":1,\"merges\":[{{\"run\":\"{}\",\"tree\":\"{}\",\"steps\":[{}]}}]}}\n", "01".repeat(16), h(1), steps.join(","));
    assert_eq!(String::from_utf8(write_baseline(&b)).unwrap(), text);
}
