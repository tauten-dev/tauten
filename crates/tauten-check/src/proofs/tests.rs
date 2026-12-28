//! Unit tests of the proof tier: claims.toml validation, the outcome of
//! each claim from gate results, fingerprints, function spans and the
//! subsumption of findings.

use super::*;
use crate::diag::EnforcedBy;
use crate::tier::Tier;

const CLAIMS: &str = r#"
version = 1

[gate]
command = ["sh", "proofs/run.sh"]
crates = ["crates/k"]

[[claim]]
crate = "k"
file = "crates/k/src/lib.rs"
function = "add"
lean = "k.add"
theorems = ["K.add_total", "K.add_spec"]
total = "K.add_total"
subsumes = ["TAU-N001"]
mutants = ["add-wraps"]

[[mutant]]
name = "add-wraps"
file = "crates/k/src/lib.rs"
before = "checked_add"
after = "wrapping_add"
"#;

fn claims() -> ClaimsFile {
    ClaimsFile::parse(CLAIMS).expect("valid claims")
}

fn claim() -> Claim {
    claims().claim.into_iter().next().expect("one claim")
}

fn event(json: &str) -> Event {
    Event::parse(&format!("{MARKER}{json}")).expect("event")
}

fn passing() -> Report {
    Report {
        events: [
            r#"{"stage":"tools","status":"ok"}"#,
            r#"{"stage":"extract","status":"ok"}"#,
            r#"{"stage":"drift","status":"ok"}"#,
            r#"{"stage":"build","status":"ok"}"#,
            r#"{"theorem":"K.add_total","status":"ok"}"#,
            r#"{"theorem":"K.add_spec","status":"ok"}"#,
            r#"{"total":"K.add_total","function":"k.add"}"#,
            r#"{"stage":"audit","status":"ok"}"#,
            r#"{"mutant":"add-wraps","status":"killed","broken":["K.add_spec"]}"#,
            r#"{"stage":"mutants","status":"ok"}"#,
        ]
        .iter()
        .map(|line| event(line))
        .collect(),
        ..Report::default()
    }
}

fn without(report: &Report, needle: &str) -> Report {
    let mut out = report.clone();
    out.events.retain(|e| !format!("{e:?}").contains(needle));
    out
}

fn with(report: &Report, json: &str) -> Report {
    let mut out = report.clone();
    out.events.push(event(json));
    out
}

#[test]
fn claims_file_parses() {
    let file = claims();
    assert_eq!(file.gate.command, ["sh", "proofs/run.sh"]);
    assert_eq!(file.mutant.len(), 1);
    assert_eq!(claim().total.as_deref(), Some("K.add_total"));
}

#[test]
fn inconsistent_claims_are_rejected() {
    let cases = [
        ("mutants = [\"add-wraps\"]", "mutants = []", "no mutant"),
        (
            "theorems = [\"K.add_total\", \"K.add_spec\"]",
            "theorems = []",
            "no theorem",
        ),
        (
            "total = \"K.add_total\"",
            "total = \"K.other\"",
            "one of its",
        ),
        (
            "subsumes = [\"TAU-N001\"]",
            "subsumes = [\"TAU-E001\"]",
            "only TAU-N001",
        ),
        ("total = \"K.add_total\"\n", "", "needs a `total`"),
        ("version = 1", "version = 3", "version 3"),
        (
            "command = [\"sh\", \"proofs/run.sh\"]",
            "command = []",
            "empty",
        ),
    ];
    for (from, to, expected) in cases {
        assert!(CLAIMS.contains(from), "{from}");
        let error = ClaimsFile::parse(&CLAIMS.replacen(from, to, 1)).expect_err(expected);
        assert!(error.to_string().contains(expected), "{error}");
    }
    let twice = format!(
        "{CLAIMS}\n{}",
        &CLAIMS[CLAIMS.find("[[claim]]").expect("claim")..]
    );
    let error = ClaimsFile::parse(&twice).expect_err("claimed twice");
    assert!(error.to_string().contains("claimed twice"), "{error}");
}

#[test]
fn every_outcome_is_reachable() {
    let claim = claim();
    let ok = passing();
    assert_eq!(outcome(&claim, &ok), (Outcome::Proved, None));

    let cases: Vec<(Report, Outcome)> = vec![
        (
            Report {
                not_started: Some("docker: not found".to_owned()),
                ..Report::default()
            },
            Outcome::ToolMissing,
        ),
        (Report::default(), Outcome::ToolMissing),
        (
            with(
                &Report::default(),
                r#"{"stage":"tools","status":"missing","detail":"no image"}"#,
            ),
            Outcome::ToolMissing,
        ),
        (
            with(&ok, r#"{"stage":"extract","status":"fail"}"#),
            Outcome::BuildFailed,
        ),
        (
            with(&ok, r#"{"stage":"drift","status":"fail"}"#),
            Outcome::Drift,
        ),
        (
            with(&ok, r#"{"stage":"build","status":"fail"}"#),
            Outcome::BuildFailed,
        ),
        (
            with(&ok, r#"{"stage":"audit","status":"fail"}"#),
            Outcome::AuditFailed,
        ),
        (without(&ok, "stage: \"audit\""), Outcome::AuditFailed),
        (without(&ok, "K.add_spec\", status"), Outcome::AuditFailed),
        (
            with(&ok, r#"{"theorem":"K.add_spec","status":"fail"}"#),
            Outcome::AuditFailed,
        ),
        (without(&ok, "Total"), Outcome::AuditFailed),
        (without(&ok, "Mutant"), Outcome::MutantSurvived),
        (
            with(
                &without(&ok, "Mutant"),
                r#"{"mutant":"add-wraps","status":"killed","broken":["Other.thm"]}"#,
            ),
            Outcome::MutantSurvived,
        ),
        (
            with(
                &without(&ok, "Mutant"),
                r#"{"mutant":"add-wraps","status":"survived","broken":[]}"#,
            ),
            Outcome::MutantSurvived,
        ),
        (
            Report {
                changed_during_run: true,
                ..ok.clone()
            },
            Outcome::Drift,
        ),
    ];
    for (index, (report, expected)) in cases.iter().enumerate() {
        let (got, detail) = outcome(&claim, report);
        assert_eq!(got, *expected, "case {index}: {detail:?}");
        assert!(detail.is_some(), "case {index} gives a reason");
    }
}

#[test]
fn ordinary_output_is_not_an_event() {
    assert_eq!(Event::parse("lake build"), None);
    assert_eq!(Event::parse("TAUTEN-PROOFS not json"), None);
    assert!(matches!(
        Event::parse("TAUTEN-PROOFS {\"stage\":\"drift\",\"status\":\"ok\"}\n"),
        Some(Event::Stage { .. })
    ));
}

/// #92, #94: a `uses` line, and the `changed` and `rebuilt` keys of a mutant
/// result, are read; a gate that prints none of them is read as before.
#[test]
fn uses_changed_and_rebuilt_are_read() {
    assert_eq!(
        event(r#"{"theorem": "T.t", "uses": ["k.f", "k.g.h"]}"#),
        Event::Uses {
            theorem: "T.t".to_owned(),
            uses: vec!["k.f".to_owned(), "k.g.h".to_owned()],
        }
    );
    let Event::Mutant {
        changed, rebuilt, ..
    } = event(
        r#"{"mutant": "m", "status": "killed", "changed": ["Extracted/A.lean"], "rebuilt": ["Proofs/T.lean"]}"#,
    )
    else {
        panic!("a mutant");
    };
    assert_eq!(changed, Some(vec!["Extracted/A.lean".to_owned()]));
    assert_eq!(rebuilt, Some(vec!["Proofs/T.lean".to_owned()]));
    let Event::Mutant {
        changed, rebuilt, ..
    } = event(r#"{"mutant": "m", "status": "killed"}"#)
    else {
        panic!("a mutant");
    };
    assert_eq!((changed, rebuilt), (None, None));
    let report = Report {
        events: vec![
            event(r#"{"theorem": "T.t", "uses": ["k.f"]}"#),
            event(r#"{"theorem": "T.t", "uses": ["k.g"]}"#),
        ],
        ..Report::default()
    };
    assert_eq!(report.uses()["T.t"].len(), 2);
}

#[test]
fn the_new_gate_keys_are_read_and_change_inputs_only_when_set() {
    let text = "version = 2\n[gate]\ncommand = [\"x\"]\nmutants = [\"m\"]\nmutant_roots = [\"Proofs.lean\"]\n";
    let file = ClaimsFile::parse(text).expect("parses");
    assert_eq!(file.gate.mutants, vec!["m"]);
    assert_eq!(file.gate.mutant_roots, vec!["Proofs.lean"]);
    let plain = ClaimsFile::parse("version = 2\n[gate]\ncommand = [\"x\"]\n").expect("parses");
    assert!(!format!("{:?}", plain.gate).contains("mutant"));
    assert!(format!("{:?}", file.gate).contains("mutant_roots"));
}

#[test]
fn fingerprint_changes_with_any_byte_or_path() {
    let files = vec![
        ("a.rs".to_owned(), b"fn a() {}".to_vec()),
        ("b.rs".to_owned(), b"fn b() {}".to_vec()),
    ];
    let base = fingerprint(&files);
    assert!(base.starts_with("fnv1a64:"));
    let reversed: Vec<_> = files.iter().rev().cloned().collect();
    assert_eq!(
        fingerprint(&reversed),
        base,
        "order of reading does not matter"
    );
    let mut edited = files.clone();
    edited[0].1 = b"fn a() { }".to_vec();
    assert_ne!(fingerprint(&edited), base);
    let mut moved = files.clone();
    moved[1].0 = "c.rs".to_owned();
    assert_ne!(fingerprint(&moved), base);
    // The boundary between path and contents is part of the hash.
    let split = vec![("ab".to_owned(), b"c".to_vec())];
    let other = vec![("a".to_owned(), b"bc".to_vec())];
    assert_ne!(fingerprint(&split), fingerprint(&other));
}

const SOURCE: &str = "\
pub fn add(a: u32, b: u32) -> u32 {
    a + b
}

pub struct Acc(u32);

impl Acc {
    pub fn bump(&mut self) {
        self.0 += 1;
        fn helper(x: u32) -> u32 {
            x * 2
        }
    }
}

mod inner {
    pub fn get(xs: &[u32]) -> u32 {
        xs[0]
    }
}
";

#[test]
fn functions_are_found_with_their_lines() {
    let spans = functions(SOURCE);
    let paths: Vec<(&str, u32, u32)> = spans
        .iter()
        .map(|s| (s.path.as_str(), s.start, s.end))
        .collect();
    assert_eq!(
        paths,
        [
            ("add", 1, 3),
            ("Acc::bump", 8, 13),
            ("Acc::bump::helper", 10, 12),
            ("inner::get", 17, 19),
        ]
    );
    assert_eq!(
        enclosing(&spans, 11).map(|s| s.path.as_str()),
        Some("Acc::bump::helper")
    );
    assert_eq!(
        enclosing(&spans, 9).map(|s| s.path.as_str()),
        Some("Acc::bump")
    );
    assert_eq!(enclosing(&spans, 5), None);
    assert!(functions("fn (").is_empty());
}

fn finding(id: &str, tier: Tier, line: u32) -> Diagnostic {
    Diagnostic {
        id: id.to_owned(),
        severity: Severity::Error,
        krate: "k".to_owned(),
        tier: Some(tier),
        file: Some("crates/k/src/lib.rs".to_owned()),
        line: Some(line),
        column: Some(5),
        message: "m".to_owned(),
        rule: None,
        why: None,
        fix: None,
        enforced_by: EnforcedBy::Clippy,
        source: "clippy::arithmetic_side_effects".to_owned(),
        subsumed_by: None,
        subsumed_under: Vec::new(),
        owed_to: None,
        ban: None,
        stale: None,
    }
}

fn record(outcome: Outcome) -> ClaimRecord {
    ClaimRecord {
        claim: claim(),
        outcome,
        badge: badge(&claim(), outcome, true),
        detail: None,
        fingerprint: "fnv1a64:0".to_owned(),
        inputs: BTreeMap::new(),
        check_inputs: BTreeMap::new(),
        mutant_results: Vec::new(),
        axioms: Vec::new(),
    }
}

fn run(diag: Diagnostic, record: &ClaimRecord, fresh: bool) -> Diagnostic {
    let spans = BTreeMap::from([("crates/k/src/lib.rs".to_owned(), functions(SOURCE))]);
    let recorded = [Recorded {
        record,
        fresh,
        admitted: false,
    }];
    subsume(vec![diag], &recorded, &spans)
        .pop()
        .expect("one diagnostic")
}

#[test]
fn a_fresh_proof_subsumes_listed_findings_in_its_function() {
    let proved = record(Outcome::Proved);
    let d = run(finding("TAU-N001", Tier::Kernel, 2), &proved, true);
    assert_eq!(d.severity, Severity::Warning);
    assert_eq!(d.subsumed_by.as_deref(), Some("K.add_total"));
}

#[test]
fn nothing_else_is_subsumed() {
    let proved = record(Outcome::Proved);
    let unchanged = |d: &Diagnostic| d.severity == Severity::Error && d.subsumed_by.is_none();
    // stale proof
    assert!(unchanged(&run(
        finding("TAU-N001", Tier::Kernel, 2),
        &proved,
        false
    )));
    // not a kernel crate
    assert!(unchanged(&run(
        finding("TAU-N001", Tier::Core, 2),
        &proved,
        true
    )));
    // rule not listed under `subsumes`
    assert!(unchanged(&run(
        finding("TAU-P003", Tier::Kernel, 2),
        &proved,
        true
    )));
    // rule that can never be subsumed
    assert!(unchanged(&run(
        finding("TAU-E001", Tier::Kernel, 2),
        &proved,
        true
    )));
    // outside the claimed function
    assert!(unchanged(&run(
        finding("TAU-N001", Tier::Kernel, 9),
        &proved,
        true
    )));
    // the gate did not prove the claim
    for outcome in [
        Outcome::Drift,
        Outcome::BuildFailed,
        Outcome::AuditFailed,
        Outcome::MutantSurvived,
        Outcome::ToolMissing,
    ] {
        assert!(unchanged(&run(
            finding("TAU-N001", Tier::Kernel, 2),
            &record(outcome),
            true
        )));
    }
    // a claim without a total theorem
    let mut partial = record(Outcome::Proved);
    partial.claim.total = None;
    assert!(unchanged(&run(
        finding("TAU-N001", Tier::Kernel, 2),
        &partial,
        true
    )));
    // another crate with the same file path
    let mut other = finding("TAU-N001", Tier::Kernel, 2);
    other.krate = "j".to_owned();
    assert!(unchanged(&run(other, &proved, true)));
}

#[test]
fn records_round_trip_as_json() {
    let record = Record {
        version: 1,
        generated_by: "cargo tauten proofs".to_owned(),
        tool: None,
        level: None,
        claims: vec![record(Outcome::Proved), record(Outcome::MutantSurvived)],
        commit: Some("0123abc".to_owned()),
    };
    let text = serde_json::to_string_pretty(&record).expect("json");
    assert!(text.contains("\"outcome\": \"mutant-survived\""));
    assert!(text.contains("\"crate\": \"k\""));
    let back: Record = serde_json::from_str(&text).expect("parses");
    assert_eq!(back, record);
}

#[test]
fn the_repository_claims_files_are_valid() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    for path in [
        "proofs/claims.toml",
        "bench/hosts/ledger/proofs/claims.toml",
        "fixtures/proofs-subsume/proofs/claims.toml",
    ] {
        let text = std::fs::read_to_string(root.join(path)).expect(path);
        let file = ClaimsFile::parse(&text).unwrap_or_else(|e| panic!("{path}: {e}"));
        assert!(!file.claim.is_empty(), "{path}");
    }
}

/// A proof of the inherent `Acc::add` must not cover `<Acc as Add>::add`,
/// and a path that names two functions covers neither.
#[test]
fn trait_methods_and_ambiguous_paths_are_not_subsumed() {
    const COLLIDE: &str = "\
struct Acc;
impl Acc {
    fn add(a: u32, b: u32) -> u32 { a + b }
}
impl Add for Acc {
    fn add(a: u32, b: u32) -> u32 { a + b }
}
impl G<u8> {
    fn get(x: u8) -> u8 { x + 1 }
}
impl G<u16> {
    fn get(x: u16) -> u16 { x + 1 }
}
";
    let spans = functions(COLLIDE);
    let paths: Vec<&str> = spans.iter().map(|s| s.path.as_str()).collect();
    assert_eq!(paths, ["Acc::add", "<Acc as Add>::add", "G::get", "G::get"]);
    let mut claimed = record(Outcome::Proved);
    let file = BTreeMap::from([("crates/k/src/lib.rs".to_owned(), spans)]);
    let check = |claimed: &ClaimRecord, line: u32| {
        let recorded = [Recorded {
            record: claimed,
            fresh: true,
            admitted: false,
        }];
        subsume(
            vec![finding("TAU-N001", Tier::Kernel, line)],
            &recorded,
            &file,
        )
        .pop()
        .expect("one")
        .severity
    };
    claimed.claim.function = "Acc::add".to_owned();
    assert_eq!(check(&claimed, 3), Severity::Warning);
    assert_eq!(check(&claimed, 6), Severity::Error);
    claimed.claim.function = "G::get".to_owned();
    assert_eq!(check(&claimed, 9), Severity::Error);
    assert_eq!(check(&claimed, 12), Severity::Error);
}

/// The previous (unproved) enclosing-function lookup, kept as a reference.
fn reference_enclosing(spans: &[FunctionSpan], line: u32) -> Option<&FunctionSpan> {
    spans
        .iter()
        .filter(|span| span.start <= line && line <= span.end)
        .min_by_key(|span| span.end.saturating_sub(span.start))
}

#[test]
fn proved_lookup_agrees_with_the_reference_on_random_spans() {
    let mut state: u64 = 0x9e37_79b9_7f4a_7c15;
    let mut next = |bound: u32| {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        u32::try_from(state % u64::from(bound)).expect("bounded")
    };
    for _ in 0..2000 {
        let count = next(8);
        let spans: Vec<FunctionSpan> = (0..count)
            .map(|i| {
                let start = next(40);
                FunctionSpan {
                    path: format!("f{i}"),
                    start,
                    end: start + next(20),
                }
            })
            .collect();
        let line = next(60);
        assert_eq!(
            enclosing(&spans, line).map(|s| &s.path),
            reference_enclosing(&spans, line).map(|s| &s.path),
            "{spans:?} at {line}"
        );
    }
}

/// Control admission (S2): results the previous aggregation accepted or
/// conflated are now refused, each for its own reason.
#[test]
fn controls_are_admitted_as_exact_sets() {
    let c = claim();
    assert_eq!(outcome(&c, &passing()).0, Outcome::Proved);

    // A mutant reported twice is not one kill.
    let twice = with(
        &passing(),
        r#"{"mutant":"add-wraps","status":"killed","broken":["K.add_spec"]}"#,
    );
    let (o, why) = outcome(&c, &twice);
    assert_eq!(o, Outcome::MutantSurvived);
    assert_eq!(why.as_deref(), Some("a mutant was reported more than once"));

    // A mutant that timed out is not a kill.
    let timed_out = with(
        &without(&passing(), "add-wraps"),
        r#"{"mutant":"add-wraps","status":"timeout","broken":[]}"#,
    );
    assert_eq!(outcome(&c, &timed_out).0, Outcome::MutantSurvived);

    // A mutant that broke only another claim's theorem is not this claim's kill.
    let elsewhere = with(
        &without(&passing(), "add-wraps"),
        r#"{"mutant":"add-wraps","status":"killed","broken":["K.other_spec"]}"#,
    );
    assert_eq!(outcome(&c, &elsewhere).0, Outcome::MutantSurvived);

    // A theorem reported twice (once failing) is refused by the audit.
    let doubled = with(&passing(), r#"{"theorem":"K.add_spec","status":"fail"}"#);
    assert_eq!(outcome(&c, &doubled).0, Outcome::AuditFailed);

    // A claim with no mutant has nothing showing its theorems can fail.
    let mut bare = claim();
    bare.mutants.clear();
    let (o, why) = outcome(&bare, &passing());
    assert_eq!(o, Outcome::MutantSurvived);
    assert!(why.is_some_and(|w| w.contains("no mutant")));
}

/// Freshness goes through the proved binding kernel (S4).
#[test]
fn freshness_is_decided_by_bindings() {
    let map = |pairs: &[(&str, &str)]| -> BTreeMap<String, String> {
        pairs
            .iter()
            .map(|(k, v)| ((*k).to_owned(), (*v).to_owned()))
            .collect()
    };
    let now = map(&[("k", "fnv1a64:01"), ("m", "fnv1a64:02")]);
    assert!(claim_fresh("k", "fnv1a64:01", &now));
    assert!(!claim_fresh("k", "fnv1a64:00", &now));
    assert!(!claim_fresh("x", "fnv1a64:01", &now));
    assert!(unchanged(&now, &now.clone()));
    // Any edited, added or removed input is a change.
    assert!(!unchanged(
        &now,
        &map(&[("k", "fnv1a64:01"), ("m", "fnv1a64:03")])
    ));
    assert!(!unchanged(&now, &map(&[("k", "fnv1a64:01")])));
    assert!(!unchanged(
        &now,
        &map(&[
            ("k", "fnv1a64:01"),
            ("m", "fnv1a64:02"),
            ("n", "fnv1a64:04")
        ])
    ));
}

/// Named assumptions (S3): a claim resting on one records `proved-under`,
/// never `proved`, and never subsumes a finding.
#[test]
fn assumptions_lower_the_badge() {
    let text = CLAIMS.replace("version = 1", "version = 2").replace(
        "mutants = [\"add-wraps\"]",
        "mutants = [\"add-wraps\"]\nassumes = [\"FIXTURE.example\"]\nwitness = \"K.example_holds\"",
    );
    let file = ClaimsFile::parse(&text).expect("valid v2 claims");
    let c = file.claim[0].clone();
    assert_eq!(c.assumes, ["FIXTURE.example"]);
    // Undefined assumption IDs are refused; defined ones are accepted.
    assert!(file.check_assumptions(&AssumptionsFile::default()).is_err());
    let known = AssumptionsFile::parse(
        "[[assumption]]\nid = \"FIXTURE.example\"\nstatement = \"an example\"\n",
    )
    .expect("assumptions");
    assert!(file.check_assumptions(&known).is_ok());
    assert!(AssumptionsFile::parse(
        "[[assumption]]\nid = \"A\"\nstatement = \"x\"\n[[assumption]]\nid = \"A\"\nstatement = \"y\"\n"
    )
    .is_err());
    // `assumes` needs version 2.
    assert!(ClaimsFile::parse(&text.replace("version = 2", "version = 1")).is_err());

    let (o, _) = outcome(&c, &assumed(&["FIXTURE.example"], &["FIXTURE.example"]));
    assert_eq!(o, Outcome::Proved);
    assert_eq!(badge(&c, o, true), Badge::ProvedUnder);
    assert_eq!(badge(&c, o, false), Badge::Pending);
    assert_eq!(badge(&claim(), o, true), Badge::Proved);

    // A proved-under claim does not subsume.
    let rec = ClaimRecord {
        claim: c.clone(),
        outcome: Outcome::Proved,
        badge: Badge::ProvedUnder,
        detail: None,
        fingerprint: "fnv1a64:0".to_owned(),
        inputs: BTreeMap::new(),
        check_inputs: BTreeMap::new(),
        mutant_results: Vec::new(),
        axioms: Vec::new(),
    };
    let d = run(finding("TAU-N001", Tier::Kernel, 2), &rec, true);
    assert_eq!(d.severity, Severity::Error);
    assert!(d.subsumed_by.is_none());
}

/// A passing report in which `K.add_spec` assumes `premises` and the
/// witness `K.example_holds` establishes `established`.
fn assumed(premises: &[&str], established: &[&str]) -> Report {
    let list = |ids: &[&str]| {
        ids.iter()
            .map(|i| format!("\"{i}\""))
            .collect::<Vec<_>>()
            .join(",")
    };
    let r = with(&passing(), r#"{"theorem":"K.example_holds","status":"ok"}"#);
    let r = with(
        &r,
        &format!(
            r#"{{"theorem":"K.add_spec","premises":[{}]}}"#,
            list(premises)
        ),
    );
    with(
        &r,
        &format!(
            r#"{{"theorem":"K.example_holds","establishes":[{}]}}"#,
            list(established)
        ),
    )
}

/// A8: a claim's `assumes` is exactly what its theorems assume, and a
/// witness shows the assumptions can hold.
#[test]
fn assumptions_are_derived_and_witnessed() {
    let v2 = CLAIMS.replace("version = 1", "version = 2");
    let declared = |assumes: &str| {
        ClaimsFile::parse(&v2.replace(
            "mutants = [\"add-wraps\"]",
            &format!(
                "mutants = [\"add-wraps\"]\nassumes = [{assumes}]\nwitness = \"K.example_holds\""
            ),
        ))
        .expect("valid")
        .claim
        .remove(0)
    };
    let a = declared("\"A\"");
    assert_eq!(outcome(&a, &assumed(&["A"], &["A"])).0, Outcome::Proved);
    // A theorem assumes something the claim does not declare.
    let (o, why) = outcome(&a, &assumed(&["A", "B"], &["A", "B"]));
    assert_eq!(o, Outcome::AuditFailed);
    assert!(why.is_some_and(|w| w.contains("assumes")));
    assert_eq!(
        outcome(&claim(), &assumed(&["A"], &[])).0,
        Outcome::AuditFailed
    );
    // The claim declares something no theorem assumes (removing a
    // hypothesis keeps a stale `assumes`).
    let ab = declared("\"A\", \"B\"");
    assert_eq!(
        outcome(&ab, &assumed(&["A"], &["A", "B"])).0,
        Outcome::AuditFailed
    );
    // The witness does not establish every assumption.
    assert_eq!(outcome(&a, &assumed(&["A"], &[])).0, Outcome::AuditFailed);
    // The witness itself must pass the audit.
    let failed_witness = without(
        &assumed(&["A"], &["A"]),
        "theorem: \"K.example_holds\", status: \"ok\"",
    );
    let failed_witness = with(
        &failed_witness,
        r#"{"theorem":"K.example_holds","status":"fail"}"#,
    );
    assert_eq!(outcome(&a, &failed_witness).0, Outcome::AuditFailed);
    // No premise lines at all: a declared assumption is not confirmed.
    assert_eq!(outcome(&a, &passing()).0, Outcome::AuditFailed);
    // `assumes` without `witness` does not parse.
    assert!(
        ClaimsFile::parse(&v2.replace(
            "mutants = [\"add-wraps\"]",
            "mutants = [\"add-wraps\"]\nassumes = [\"A\"]",
        ))
        .is_err()
    );
    // Necessity theorems must pass like theorems.
    let mut n = a.clone();
    n.necessity = vec!["K.a_needed".to_owned()];
    assert_eq!(
        outcome(&n, &assumed(&["A"], &["A"])).0,
        Outcome::AuditFailed
    );
    let ok = with(
        &assumed(&["A"], &["A"]),
        r#"{"theorem":"K.a_needed","status":"ok"}"#,
    );
    assert_eq!(outcome(&n, &ok).0, Outcome::Proved);
}

fn committed(claims: &ClaimsFile) -> Record {
    Record {
        version: 1,
        generated_by: "cargo tauten proofs".to_owned(),
        tool: None,
        level: None,
        commit: None,
        claims: claims
            .claim
            .iter()
            .map(|c| ClaimRecord {
                claim: c.clone(),
                outcome: Outcome::Proved,
                badge: Badge::Proved,
                detail: None,
                fingerprint: String::new(),
                inputs: BTreeMap::new(),
                check_inputs: BTreeMap::new(),
                mutant_results: Vec::new(),
                axioms: Vec::new(),
            })
            .collect(),
    }
}

const AMEND_MUTANT: &str = r#"
[[amend]]
file = "crates/k/src/lib.rs"
function = "add"
kind = "mutant"
name = "add-wraps"
reason = "replaced by a stronger mutant"
"#;

#[test]
fn recorded_claims_may_not_be_weakened() {
    let record = committed(&claims());
    // Unchanged, or strengthened: conserved.
    assert_eq!(conservation(&claims(), &record), Conservation::default());
    let stronger = ClaimsFile::parse(&CLAIMS.replace(
        r#"mutants = ["add-wraps"]"#,
        r#"mutants = ["add-wraps", "add-saturates"]"#,
    ))
    .expect("valid");
    assert!(conservation(&stronger, &record).weakened.is_empty());

    // Deleting the mutant (replaced by another) is refused...
    let swapped = CLAIMS.replace(
        r#"mutants = ["add-wraps"]"#,
        r#"mutants = ["add-saturates"]"#,
    );
    let found = conservation(&ClaimsFile::parse(&swapped).expect("valid"), &record);
    assert_eq!(found.weakened.len(), 1);
    assert_eq!(found.weakened[0].3, AmendKind::Mutant);
    assert_eq!(found.weakened[0].4, "add-wraps");
    let profile = crate::profile::Profile::embedded().expect("profile");
    let diags = conservation_diagnostics(&profile, &claims(), &found);
    assert!(
        diags
            .iter()
            .all(|d| d.id == "TAU-R002" && d.severity == Severity::Error)
    );

    // ... unless an amendment names it.
    let amended = ClaimsFile::parse(&format!("{swapped}{AMEND_MUTANT}")).expect("valid");
    assert_eq!(conservation(&amended, &record), Conservation::default());

    // A theorem dropped, or the whole claim, is refused too.
    let dropped = CLAIMS.replace(r#", "K.add_spec""#, "");
    let found = conservation(&ClaimsFile::parse(&dropped).expect("valid"), &record);
    assert_eq!(found.weakened.len(), 1);
    let mut gone = claims();
    gone.claim.clear();
    assert_eq!(conservation(&gone, &record).weakened.len(), 3);

    // Once re-recorded, the amendment excuses nothing and is reported.
    let rerecorded = committed(&ClaimsFile::parse(&swapped).expect("valid"));
    let found = conservation(&amended, &rerecorded);
    assert!(found.weakened.is_empty());
    assert_eq!(found.unneeded, vec![0]);

    // An amendment needs a reason.
    let silent = format!(
        "{swapped}{}",
        AMEND_MUTANT.replace("replaced by a stronger mutant", " ")
    );
    assert!(ClaimsFile::parse(&silent).is_err());
}

#[test]
fn assumptions_may_not_grow() {
    let v2 = CLAIMS.replace("version = 1", "version = 2");
    let base = ClaimsFile::parse(&v2).expect("valid");
    let record = committed(&base);
    let assumed = ClaimsFile::parse(&v2.replace(
        r#"mutants = ["add-wraps"]"#,
        "mutants = [\"add-wraps\"]\nassumes = [\"FS.rename-atomic\"]\nwitness = \"K.fs_holds\"",
    ))
    .expect("valid");
    let found = conservation(&assumed, &record);
    assert_eq!(found.weakened.len(), 1);
    assert_eq!(found.weakened[0].3, AmendKind::Assumption);
    // Removing an assumption is a strengthening.
    assert!(
        conservation(&base, &committed(&assumed))
            .weakened
            .is_empty()
    );
    let amend = r#"
[[amend]]
file = "crates/k/src/lib.rs"
function = "add"
kind = "assumption"
name = "FS.rename-atomic"
reason = "the claim now covers the durable path"
"#;
    let amended = ClaimsFile::parse(&format!(
        "{}{amend}",
        v2.replace(
            r#"mutants = ["add-wraps"]"#,
            "mutants = [\"add-wraps\"]\nassumes = [\"FS.rename-atomic\"]\nwitness = \"K.fs_holds\"",
        )
    ))
    .expect("valid");
    assert_eq!(conservation(&amended, &record), Conservation::default());
}

#[test]
fn a_new_claim_states_its_own_assumptions() {
    let v2 = CLAIMS.replace("version = 1", "version = 2");
    let record = committed(&ClaimsFile::parse(&v2).expect("valid"));
    let extra = format!(
        "{v2}\n[[claim]]\ncrate = \"k\"\nfile = \"crates/k/src/lib.rs\"\nfunction = \"sub\"\nlean = \"k.sub\"\ntheorems = [\"K.sub_spec\"]\nmutants = [\"sub-wraps\"]\nassumes = [\"A\"]\nwitness = \"K.a_holds\"\n"
    );
    let found = conservation(&ClaimsFile::parse(&extra).expect("valid"), &record);
    assert_eq!(found, Conservation::default());
}

/// A4: `cargo tauten proofs extract` passes only when every crate is
/// observed translating exactly once.
#[test]
fn extraction_is_admitted_crate_by_crate() {
    let crates = vec!["a".to_owned(), "b".to_owned()];
    let report = |lines: &[&str]| Report {
        events: lines.iter().map(|l| event(l)).collect(),
        ..Report::default()
    };
    let ok_a = r#"{"stage":"extract","status":"ok","crate":"a"}"#;
    let ok_b = r#"{"stage":"extract","status":"ok","crate":"b"}"#;
    let fail_b = r#"{"stage":"extract","status":"fail","crate":"b","detail":"b/src/lib.rs:3:1-4:2: Dynamic trait types are not supported yet"}"#;
    let (yes, seen) = extraction(&crates, &report(&[ok_a, ok_b]));
    assert!(yes);
    assert!(seen.iter().all(|(_, s)| *s == Extracted::Ok));
    let (no, seen) = extraction(&crates, &report(&[ok_a, fail_b]));
    assert!(!no);
    assert!(matches!(&seen[1].1, Extracted::Failed(why) if why.contains("b/src/lib.rs:3")));
    // A crate with no result, a repeated result, a missing tool or a gate
    // that never started is never a pass.
    assert!(!extraction(&crates, &report(&[ok_a])).0);
    assert!(!extraction(&crates, &report(&[ok_a, ok_b, ok_b])).0);
    let missing = r#"{"stage":"tools","status":"missing","detail":"no image"}"#;
    assert!(!extraction(&crates, &report(&[missing])).0);
    let mut never = report(&[ok_a, ok_b]);
    never.not_started = Some("cannot run".to_owned());
    assert!(!extraction(&crates, &never).0);
    assert!(!extraction(&[], &report(&[])).0);
}

/// #44: `proofs try` selects mutants by theorem or name and narrows each
/// affected claim to them.
#[test]
fn try_selects_mutants_by_theorem_and_name() {
    let two = format!(
        "{CLAIMS}\n[[claim]]\ncrate = \"k\"\nfile = \"crates/k/src/lib.rs\"\nfunction = \"sub\"\nlean = \"k.sub\"\ntheorems = [\"K.sub_spec\"]\nmutants = [\"sub-wraps\", \"sub-flips\"]\n"
    );
    let file = ClaimsFile::parse(&two).expect("valid");
    let (sel, affected) = try_selection(&file, &["K.sub_spec".to_owned()], &[]);
    assert_eq!(sel, ["sub-wraps", "sub-flips"]);
    assert_eq!(affected.len(), 1);
    assert_eq!(affected[0].function, "sub");
    let (sel, affected) = try_selection(&file, &[], &["sub-flips".to_owned()]);
    assert_eq!(sel, ["sub-flips"]);
    assert_eq!(affected[0].mutants, ["sub-flips"]);
    let (sel, affected) = try_selection(&file, &["K.nothing".to_owned()], &[]);
    assert!(sel.is_empty() && affected.is_empty());
}

/// Writfold #401: a try selection that names something nothing declares
/// is refused, so `a,b` read as one name cannot run unnoticed.
#[test]
fn try_names_nothing_declares_are_unknown() {
    let two = format!(
        "{CLAIMS}\n[[claim]]\ncrate = \"k\"\nfile = \"crates/k/src/lib.rs\"\nfunction = \"sub\"\nlean = \"k.sub\"\ntheorems = [\"K.sub_spec\"]\nmutants = [\"sub-wraps\"]\n\n[[mutant]]\nname = \"spare\"\nfile = \"crates/k/src/lib.rs\"\nbefore = \"a\"\nafter = \"b\"\n"
    );
    let file = ClaimsFile::parse(&two).expect("valid");
    let s = |v: &[&str]| v.iter().map(|x| (*x).to_owned()).collect::<Vec<_>>();
    assert!(try_unknown(&file, &s(&["K.sub_spec"]), &s(&["sub-wraps", "spare"])).is_empty());
    assert_eq!(
        try_unknown(&file, &s(&["K.nothing"]), &s(&["sub-wraps,spare", "spare"])),
        ["theorem `K.nothing`", "mutant `sub-wraps,spare`"]
    );
}

/// #39: a mutant may declare the exact set of declarations whose own proof
/// must fail. A headline `H` uses a helper `L`.
#[test]
fn exact_direct_failures_are_admitted_as_exact_sets() {
    let s = |v: &[&str]| v.iter().map(|x| (*x).to_owned()).collect::<Vec<_>>();
    // Expected {L}: {L} calibrates; {H} and {L, H} do not; nothing observed
    // is never a kill.
    assert!(exact_direct(&s(&["L"]), &s(&["L"])));
    assert!(!exact_direct(&s(&["L"]), &s(&["H"])));
    assert!(!exact_direct(&s(&["L"]), &s(&["L", "H"])));
    assert!(!exact_direct(&s(&["L"]), &s(&[])));
    // Expected {L, H}: both must fail directly.
    assert!(exact_direct(&s(&["L", "H"]), &s(&["H", "L"])));
    assert!(!exact_direct(&s(&["L", "H"]), &s(&["L"])));

    // Through a claim's outcome: with `direct = ["K.helper"]` the kill is
    // judged on the direct set, not on the claim's broken theorems.
    let c = claim();
    let mut report = with(
        &without(&passing(), "add-wraps"),
        r#"{"mutant":"add-wraps","status":"killed","broken":["K.add_spec"],"direct":["K.helper"],"dependent":["K.add_spec"]}"#,
    );
    assert_eq!(
        outcome(&c, &report).0,
        Outcome::Proved,
        "claim-level policy by default"
    );
    report
        .expected_direct
        .insert("add-wraps".to_owned(), s(&["K.helper"]));
    assert_eq!(outcome(&c, &report).0, Outcome::Proved);
    report
        .expected_direct
        .insert("add-wraps".to_owned(), s(&["K.helper", "K.add_spec"]));
    assert_eq!(outcome(&c, &report).0, Outcome::MutantSurvived);
    // An infrastructure failure is not a kill, whatever it reports.
    let mut broken_build = with(
        &without(&passing(), "add-wraps"),
        r#"{"mutant":"add-wraps","status":"error","broken":[],"direct":["K.helper"]}"#,
    );
    broken_build
        .expected_direct
        .insert("add-wraps".to_owned(), s(&["K.helper"]));
    assert_eq!(outcome(&c, &broken_build).0, Outcome::MutantSurvived);
}

/// A7b: an inherited claim is never stronger than the dependency's, and a
/// version mismatch or a missing record establishes nothing.
#[test]
fn inheriting_never_strengthens_a_claim() {
    let mut mine = claim();
    mine.theorems.clear();
    mine.mutants.clear();
    mine.inherit = Some("dep@1.2.3:apply".to_owned());
    let mut theirs = claim();
    theirs.function = "apply".to_owned();
    theirs.assumes = vec!["FS.sync-file".to_owned()];
    let shipped = Record {
        version: 1,
        generated_by: "cargo tauten proofs export".to_owned(),
        tool: None,
        level: None,
        claims: vec![ClaimRecord {
            claim: theirs,
            outcome: Outcome::Proved,
            badge: Badge::ProvedUnder,
            detail: None,
            fingerprint: String::new(),
            inputs: BTreeMap::new(),
            check_inputs: BTreeMap::new(),
            mutant_results: Vec::new(),
            axioms: Vec::new(),
        }],
        commit: None,
    };
    let (record, outcome, badge, _) = inherited(&mine, Some("1.2.3"), Some(&shipped));
    assert_eq!((outcome, badge), (Outcome::Proved, Badge::ProvedUnder));
    assert_eq!(record.assumes, vec!["FS.sync-file".to_owned()]);
    let (_, _, badge, why) = inherited(&mine, Some("1.2.4"), Some(&shipped));
    assert_eq!(badge, Badge::NotEstablished);
    assert!(why.is_some_and(|w| w.contains("locked at 1.2.4")));
    assert_eq!(
        inherited(&mine, Some("1.2.3"), None).2,
        Badge::NotEstablished
    );
    assert_eq!(
        inherited(&mine, None, Some(&shipped)).2,
        Badge::NotEstablished
    );
}

#[test]
fn a_run_passes_only_when_every_claim_of_a_nonempty_set_is_proved() {
    assert!(!records_pass(&[]), "an empty inventory never passes (#51)");
    assert!(records_pass(&[record(Outcome::Proved)]));
    assert!(records_pass(&[
        record(Outcome::Proved),
        record(Outcome::Proved)
    ]));
    assert!(!records_pass(&[
        record(Outcome::Proved),
        record(Outcome::ToolMissing)
    ]));
    assert!(!records_pass(&[record(Outcome::Drift)]));
}

#[test]
fn only_a_gate_that_reached_a_proof_stage_started() {
    let only = |json: &[&str]| Report {
        events: json.iter().map(|j| event(j)).collect(),
        ..Report::default()
    };
    assert!(!Report::default().started(), "printed nothing");
    let not_started = Report {
        not_started: Some("no such command".to_owned()),
        ..passing()
    };
    assert!(!not_started.started());
    assert!(!only(&[r#"{"stage":"tools","status":"missing"}"#]).started());
    assert!(only(&[r#"{"stage":"tools","status":"ok"}"#]).started());
    // A real failure after the tools stage is a result, not an attempt.
    assert!(
        only(&[
            r#"{"stage":"tools","status":"ok"}"#,
            r#"{"stage":"build","status":"fail"}"#
        ])
        .started()
    );
    assert!(passing().started());
}

#[test]
fn a_pending_merge_record_is_never_a_result() {
    let pending = r#"{"version":2,"state":"pending-merge","parents":["a","b"],"registry":[]}"#;
    // A v1 reader refuses it rather than reading an empty success.
    assert!(serde_json::from_str::<Record>(pending).is_err());
    let parsed = RecordFile::parse(pending).expect("pending");
    assert!(parsed.result().is_none());
    assert!(matches!(parsed, RecordFile::Pending(_)));
    for bad in [
        r#"{"version":2,"state":"pending-merge","parents":["a","a"],"registry":[]}"#,
        r#"{"version":2,"state":"pending-merge","parents":["a"],"registry":[]}"#,
        r#"{"version":2,"state":"pending-merge","parents":["a","b"],"registry":[],"claims":[]}"#,
        r#"{"version":3,"state":"pending-merge","parents":["a","b"],"registry":[]}"#,
        r#"{"version":2,"state":"proved","parents":["a","b"],"registry":[]}"#,
    ] {
        assert!(RecordFile::parse(bad).is_err(), "{bad}");
    }
    let v1 = r#"{"version":1,"generated_by":"cargo tauten proofs","claims":[]}"#;
    assert!(RecordFile::parse(v1).expect("v1").result().is_some());
}

/// A10 (#14): every versioned file is admitted by the kernel's
/// `version::admit`; a file from a newer tauten is refused, never read.
#[test]
fn newer_or_missing_versions_are_refused() {
    let newer = CLAIMS.replacen("version = 1", "version = 3", 1);
    assert_ne!(newer, CLAIMS);
    let error = ClaimsFile::parse(&newer).expect_err("newer claims.toml");
    assert!(
        error.to_string().contains("newer than this tauten reads"),
        "{error}"
    );
    let none = CLAIMS.replacen("version = 1", "", 1);
    let error = ClaimsFile::parse(&none).expect_err("no version");
    assert!(error.to_string().contains("no format version"), "{error}");

    // Version 3 is the newest result format (provenance); 4 is newer.
    let v2 = r#"{"version":2,"generated_by":"cargo tauten proofs","claims":[]}"#;
    assert!(Record::parse(v2).is_ok());
    assert!(RecordFile::parse(v2).expect("v2").result().is_some());
    let v3 = r#"{"version":3,"generated_by":"cargo tauten proofs","claims":[]}"#;
    assert!(Record::parse(v3).is_ok());
    let v4 = r#"{"version":4,"generated_by":"cargo tauten proofs","claims":[]}"#;
    assert!(Record::parse(v4).expect_err("newer").contains("newer"));
    assert!(RecordFile::parse(v4).expect_err("newer").contains("newer"));
    let v0 = r#"{"version":0,"generated_by":"cargo tauten proofs","claims":[]}"#;
    assert!(Record::parse(v0).expect_err("older").contains("older"));
    let missing = r#"{"generated_by":"cargo tauten proofs","claims":[]}"#;
    assert!(
        Record::parse(missing)
            .expect_err("missing")
            .contains("no format version")
    );
    let pending = r#"{"version":3,"state":"pending-merge","parents":["a","b"],"registry":[]}"#;
    assert!(
        RecordFile::parse(pending)
            .expect_err("newer")
            .contains("newer")
    );
}

#[test]
fn both_parents_must_conserve() {
    let fine = Conservation::default();
    let weak = Conservation {
        weakened: vec![(
            "k".to_owned(),
            "f.rs".to_owned(),
            "f".to_owned(),
            AmendKind::Theorem,
            "t".to_owned(),
        )],
        ..Conservation::default()
    };
    assert!(parents_conserved(&[fine.clone(), fine.clone()]));
    assert!(!parents_conserved(&[fine.clone(), weak.clone()]));
    assert!(!parents_conserved(&[weak, fine.clone()]));
    assert!(
        !parents_conserved(std::slice::from_ref(&fine)),
        "a missing parent never passes"
    );
    assert!(!parents_conserved(&[]));
}

#[test]
fn mutant_sites_need_one_site_each_and_unique_names() {
    let toml = |extra: &str| {
        ClaimsFile::parse(&format!("version = 2\n[gate]\ncommand = [\"x\"]\n{extra}"))
            .expect("parse")
    };
    let entry = |name: &str, before: &str| {
        format!(
            "[[mutant]]\nname = \"{name}\"\nfile = \"a.rs\"\nbefore = \"{before}\"\nafter = \"z\"\n"
        )
    };
    let read = |p: &str| (p == "a.rs").then(|| "x + y; y".to_owned());
    assert!(
        super::mutant_sites(&toml(""), &read).is_empty(),
        "nothing to check"
    );
    assert!(super::mutant_sites(&toml(&entry("m", "x")), &read).is_empty());
    let twice = super::mutant_sites(&toml(&entry("m", "y")), &read);
    assert!(twice[0].contains("occurs 2 times"), "{twice:?}");
    assert!(!super::mutant_sites(&toml(&entry("m", "q")), &read).is_empty());
    let dup = super::mutant_sites(
        &toml(&format!("{}{}", entry("m", "x"), entry("m", "x"))),
        &read,
    );
    assert!(dup.iter().any(|p| p.contains("more than once")), "{dup:?}");
    let missing = toml(&entry("m", "x").replace("a.rs", "b.rs"));
    assert!(super::mutant_sites(&missing, &read)[0].contains("cannot read"));
    assert!(
        !super::mutant_sites(&toml(&entry("m", "z")), &read).is_empty(),
        "before == after"
    );
}

/// Version 2 names two shapes, told apart by `state`: a pending merge record
/// has it and no `claims`, a result has `claims` and no `state`; version 1
/// has no `check_inputs`.
#[test]
fn version_2_results_and_pending_records_are_never_confused() {
    let pending = r#"{"version":2,"state":"pending-merge","parents":["a","b"],"registry":[]}"#;
    assert!(
        RecordFile::parse(pending)
            .expect("pending")
            .result()
            .is_none()
    );
    // A pending record is not a result, and a result is not pending.
    assert!(Record::parse(pending).is_err());
    let result = r#"{"version":2,"generated_by":"cargo tauten proofs","claims":[]}"#;
    assert!(matches!(
        RecordFile::parse(result),
        Ok(RecordFile::Result(_))
    ));
    // Neither shape passes for the other: a `state` with `claims` is not
    // a pending record, and a pending record needs two distinct parents.
    let mixed = r#"{"version":2,"state":"pending-merge","generated_by":"x","claims":[]}"#;
    assert!(RecordFile::parse(mixed).is_err());

    let with_inputs = |version: u32| {
        let mut rec = record(Outcome::Proved);
        rec.check_inputs = BTreeMap::from([("claim".to_owned(), "fnv1a64:1".to_owned())]);
        serde_json::to_string(&Record {
            version,
            generated_by: "cargo tauten proofs".to_owned(),
            tool: None,
            level: None,
            claims: vec![rec],
            commit: None,
        })
        .expect("json")
    };
    assert!(Record::parse(&with_inputs(2)).is_ok());
    let error = Record::parse(&with_inputs(1)).expect_err("v1 cannot carry check_inputs");
    assert!(error.contains("check_inputs"), "{error}");
}

/// A record with `check_inputs` is decided by them; one without, by the
/// crate-level fingerprint.
#[test]
fn check_fresh_decides_by_the_inputs_a_record_has() {
    let inputs = |v: &str| BTreeMap::from([("rust:a.rs".to_owned(), v.to_owned())]);
    let fingerprints = BTreeMap::from([("k".to_owned(), "fnv1a64:0".to_owned())]);
    // Version 1: the fingerprint.
    let v1 = record(Outcome::Proved);
    assert!(check_fresh(&v1, None, &fingerprints));
    assert!(!check_fresh(
        &v1,
        None,
        &BTreeMap::from([("k".to_owned(), "fnv1a64:1".to_owned())])
    ));
    // Version 2: the inputs, whatever the fingerprint says.
    let mut v2 = record(Outcome::Proved);
    v2.check_inputs = inputs("a");
    v2.fingerprint = "fnv1a64:stale".to_owned();
    assert!(check_fresh(&v2, Some(&inputs("a")), &fingerprints));
    assert!(!check_fresh(&v2, Some(&inputs("b")), &fingerprints));
    assert!(
        !check_fresh(&v2, None, &fingerprints),
        "no claim to compare"
    );
    let mut more = inputs("a");
    more.insert("rust:b.rs".to_owned(), "x".to_owned());
    assert!(!check_fresh(&v2, Some(&more), &fingerprints), "a new input");
    assert_eq!(
        first_moved(&v2.check_inputs, Some(&more)).as_deref(),
        Some("rust:b.rs")
    );
    assert_eq!(
        first_moved(&v2.check_inputs, Some(&inputs("b"))).as_deref(),
        Some("rust:a.rs")
    );
    assert_eq!(first_moved(&v2.check_inputs, Some(&inputs("a"))), None);
    assert_eq!(
        first_moved(&v2.check_inputs, None).as_deref(),
        Some("claim")
    );
}

fn verdict(function: &str, fresh: bool) -> Verdict {
    Verdict {
        function: function.to_owned(),
        fresh,
        moved: (!fresh).then(|| format!("rust:{function}.rs")),
    }
}

/// TAU-R003 is one finding for any number of stale claims, none when every
/// claim is fresh and none for no claims; it lists at most [`MOVED_SHOWN`].
#[test]
fn a_stale_record_is_reported_once() {
    let profile = crate::profile::Profile::embedded().expect("profile");
    assert!(stale_record(&profile, &[], Some("abc")).is_none());
    assert!(stale_record(&profile, &[verdict("a", true), verdict("b", true)], None).is_none());
    let d = stale_record(
        &profile,
        &[verdict("a", true), verdict("b", false), verdict("c", false)],
        Some("0123456789abcdef"),
    )
    .expect("stale");
    assert_eq!(d.id, "TAU-R003");
    assert_eq!(d.severity, Severity::Error);
    assert_eq!(
        d.message,
        "proofs/claims.json is stale for 2 of 3 claims (recorded at 01234567)"
    );
    let stale = d.stale.expect("details");
    assert_eq!((stale.stale_claims, stale.claims), (2, 3));
    assert_eq!(stale.moved[0].claim, "b");
    assert_eq!(stale.moved[0].input, "rust:b.rs");
    let many: Vec<Verdict> = (0..30).map(|i| verdict(&format!("f{i}"), false)).collect();
    let d = stale_record(&profile, &many, None).expect("stale");
    assert_eq!(d.stale.expect("details").moved.len(), MOVED_SHOWN);
    let json =
        serde_json::to_value(stale_record(&profile, &many, None).expect("stale")).expect("json");
    assert_eq!(json["stale_claims"], 30);
    assert_eq!(json["claims"], 30);
}

/// A site a stale record keeps an error is owed to TAU-R003 and stays an
/// error; an unproved or unlisted one is not owed; a fresh one is subsumed.
#[test]
fn a_stale_record_owes_only_what_it_would_subsume() {
    let proved = record(Outcome::Proved);
    let stale = run(finding("TAU-N001", Tier::Kernel, 2), &proved, false);
    assert_eq!(stale.severity, Severity::Error);
    assert_eq!(stale.owed_to.as_deref(), Some("TAU-R003"));
    assert!(stale.subsumed_by.is_none());
    let fresh = run(finding("TAU-N001", Tier::Kernel, 2), &proved, true);
    assert_eq!(fresh.severity, Severity::Warning);
    assert!(fresh.owed_to.is_none());
    // Not proved, not listed, not a kernel crate, not a subsumable rule:
    // a stale record is not what keeps them errors.
    let unproved = record(Outcome::AuditFailed);
    assert!(
        run(finding("TAU-N001", Tier::Kernel, 2), &unproved, false)
            .owed_to
            .is_none()
    );
    assert!(
        run(finding("TAU-P003", Tier::Kernel, 2), &proved, false)
            .owed_to
            .is_none()
    );
    assert!(
        run(finding("TAU-N001", Tier::Core, 2), &proved, false)
            .owed_to
            .is_none()
    );
    assert!(
        run(finding("TAU-P001", Tier::Kernel, 2), &proved, false)
            .owed_to
            .is_none()
    );
}

/// Subsumption under the allocation bound (RFC 2026-11-30).
mod alloc {
    use super::*;

    const ALLOC: &str = "ALLOC.object-size";

    /// The claim of `CLAIMS`, declaring `assumes` and a witness.
    fn under(assumes: &[&str]) -> Claim {
        let list = assumes
            .iter()
            .map(|a| format!("\"{a}\""))
            .collect::<Vec<_>>()
            .join(", ");
        let text = CLAIMS.replace("version = 1", "version = 2").replace(
            "mutants = [\"add-wraps\"]",
            &format!(
                "mutants = [\"add-wraps\"]\nassumes = [{list}]\nwitness = \"K.example_holds\""
            ),
        );
        ClaimsFile::parse(&text).expect("valid claims").claim[0].clone()
    }

    /// A passing report whose `total` theorem is `shape` (`under` IDs, or
    /// none for an unconditional one), assuming `premises`.
    fn report(under: &[&str], premises: &[&str], established: &[&str]) -> Report {
        let mut r = assumed(premises, established);
        r.events.retain(|e| !matches!(e, Event::Total { .. }));
        let ids = under
            .iter()
            .map(|i| format!("\"{i}\""))
            .collect::<Vec<_>>()
            .join(",");
        with(
            &r,
            &format!(r#"{{"total":"K.add_total","function":"k.add","under":[{ids}]}}"#),
        )
    }

    fn module(bytes: &[u8]) -> Option<Vec<u8>> {
        Some(bytes.to_vec())
    }

    #[test]
    fn the_shipped_module_states_the_admitted_assumption() {
        // The module's attribute strings are the admitted IDs.
        for id in ADMITTED_ASSUMPTIONS {
            assert!(ALLOC_MODULE.contains(&format!("@[tauten_assumption \"{id}\"]")));
        }
        assert!(ALLOC_MODULE.contains("def SliceFits") && ALLOC_MODULE.contains("def VecFits"));
    }

    #[test]
    fn admission_needs_the_list_and_the_modules_bytes() {
        let own = ALLOC_MODULE.as_bytes();
        assert!(admitted(&under(&[ALLOC]), Some(own)));
        // Another assumption beside it, or instead of it: not admitted.
        assert!(!admitted(&under(&[ALLOC, "FS.rename-atomic"]), Some(own)));
        assert!(!admitted(&under(&["FS.rename-atomic"]), Some(own)));
        // No module, or an edited one: not admitted.
        assert!(!admitted(&under(&[ALLOC]), None));
        let mut edited = own.to_vec();
        edited.extend_from_slice(b"\n-- edited\n");
        assert!(!admitted(&under(&[ALLOC]), Some(&edited)));
    }

    #[test]
    fn a_total_theorem_over_allocation_hypotheses_needs_an_admitted_claim() {
        let own = ALLOC_MODULE.as_bytes();
        let ok = |claim: &Claim, report: &Report| outcome(claim, report).0;
        let mut r = report(&[ALLOC], &[ALLOC], &[ALLOC]);
        r.alloc_module = module(own);
        assert_eq!(ok(&under(&[ALLOC]), &r), Outcome::Proved);
        // Without the module, or with an edited one: audit-failed, with a reason.
        r.alloc_module = None;
        let (o, why) = outcome(&under(&[ALLOC]), &r);
        assert_eq!(o, Outcome::AuditFailed);
        assert!(why.expect("reason").contains("byte for byte"));
        // A claim that declares nothing cannot rest its total theorem on a hypothesis.
        let mut bare = report(&[ALLOC], &[], &[]);
        bare.alloc_module = module(own);
        let (o, why) = outcome(&claim(), &bare);
        assert_eq!(o, Outcome::AuditFailed);
        assert!(why.expect("reason").contains("must declare"));
        // Another assumption beside the admitted one: no credit for the total theorem.
        let mut mixed = report(
            &[ALLOC],
            &[ALLOC, "FS.rename-atomic"],
            &[ALLOC, "FS.rename-atomic"],
        );
        mixed.alloc_module = module(own);
        assert_eq!(
            ok(&under(&[ALLOC, "FS.rename-atomic"]), &mixed),
            Outcome::AuditFailed
        );
    }

    #[test]
    fn an_unconditional_total_theorem_is_unchanged() {
        let own = ALLOC_MODULE.as_bytes();
        let mut plain = passing();
        plain.alloc_module = module(own);
        assert_eq!(outcome(&claim(), &plain).0, Outcome::Proved);
        plain.alloc_module = None;
        assert_eq!(outcome(&claim(), &plain).0, Outcome::Proved);
        // A hypothesis that is not an admitted instance never audits as total:
        // the audit prints no TOTAL line, and the claim fails.
        let other = without(&passing(), "total:");
        assert_eq!(outcome(&claim(), &other).0, Outcome::AuditFailed);
    }

    fn recorded_under(admitted: bool, fresh: bool) -> Diagnostic {
        let claim = under(&[ALLOC]);
        let record = ClaimRecord {
            claim: claim.clone(),
            outcome: Outcome::Proved,
            badge: badge(&claim, Outcome::Proved, true),
            detail: None,
            fingerprint: "fnv1a64:0".to_owned(),
            inputs: BTreeMap::new(),
            check_inputs: BTreeMap::new(),
            mutant_results: Vec::new(),
            axioms: Vec::new(),
        };
        let spans = BTreeMap::from([("crates/k/src/lib.rs".to_owned(), functions(SOURCE))]);
        let recorded = [Recorded {
            record: &record,
            fresh,
            admitted,
        }];
        subsume(
            vec![finding("TAU-N001", Tier::Kernel, 2)],
            &recorded,
            &spans,
        )
        .pop()
        .expect("one diagnostic")
    }

    #[test]
    fn a_site_is_subsumed_under_the_assumption_and_labelled_so() {
        let d = recorded_under(true, true);
        assert_eq!(d.severity, Severity::Warning);
        assert_eq!(d.subsumed_by.as_deref(), Some("K.add_total"));
        assert_eq!(d.subsumed_under, [ALLOC]);
        // The unconditional case carries no `subsumed_under`.
        let plain = run(
            finding("TAU-N001", Tier::Kernel, 2),
            &record(Outcome::Proved),
            true,
        );
        assert!(plain.subsumed_under.is_empty());
        assert!(plain.subsumed_by.is_some());
    }

    #[test]
    fn nothing_is_credited_without_admission_and_a_stale_record_owes() {
        let unadmitted = recorded_under(false, true);
        assert_eq!(unadmitted.severity, Severity::Error);
        assert!(unadmitted.subsumed_by.is_none() && unadmitted.subsumed_under.is_empty());
        assert!(unadmitted.owed_to.is_none());
        // A stale record: owed, not subsumed under anything.
        let stale = recorded_under(true, false);
        assert_eq!(stale.severity, Severity::Error);
        assert!(stale.subsumed_by.is_none() && stale.subsumed_under.is_empty());
        assert_eq!(stale.owed_to.as_deref(), Some(STALE_RECORD));
    }

    #[test]
    fn a_claim_under_another_assumption_gets_no_credit() {
        let claim = under(&["FS.rename-atomic"]);
        let record = ClaimRecord {
            claim: claim.clone(),
            outcome: Outcome::Proved,
            badge: badge(&claim, Outcome::Proved, true),
            detail: None,
            fingerprint: "fnv1a64:0".to_owned(),
            inputs: BTreeMap::new(),
            check_inputs: BTreeMap::new(),
            mutant_results: Vec::new(),
            axioms: Vec::new(),
        };
        let spans = BTreeMap::from([("crates/k/src/lib.rs".to_owned(), functions(SOURCE))]);
        let admitted = admitted(&claim, Some(ALLOC_MODULE.as_bytes()));
        assert!(!admitted);
        let recorded = [Recorded {
            record: &record,
            fresh: true,
            admitted,
        }];
        let d = subsume(
            vec![finding("TAU-N001", Tier::Kernel, 2)],
            &recorded,
            &spans,
        )
        .pop()
        .expect("one diagnostic");
        assert_eq!(d.severity, Severity::Error);
        assert!(d.subsumed_by.is_none());
    }
}

mod provenance_tests {
    use super::super::provenance::{self, Control};
    use super::super::{ClaimRecord, MutantResult, Record};
    use tauten_check_kernel::provenance::{Level, Recorded, Source};

    fn result(name: &str, source: Option<&str>) -> MutantResult {
        MutantResult {
            mutant: name.to_owned(),
            status: "killed".to_owned(),
            broken: Vec::new(),
            direct: Vec::new(),
            dependent: Vec::new(),
            changed: None,
            source: source.map(str::to_owned),
            observed_at: None,
            calibration: None,
        }
    }

    fn record(level: Option<&str>, results: Vec<MutantResult>) -> Record {
        let mut claim: ClaimRecord = super::record(super::Outcome::Proved);
        claim.mutant_results = results;
        Record {
            version: 3,
            generated_by: "cargo tauten proofs".to_owned(),
            tool: None,
            level: level.map(str::to_owned),
            claims: vec![claim],
            commit: None,
        }
    }

    #[test]
    fn levels_and_sources_read_into_kernel_terms() {
        let r = record(
            Some("ship"),
            vec![result("a", Some("observed")), result("b", Some("carried"))],
        );
        assert_eq!(provenance::recorded_level(&r), Recorded::Ship);
        assert_eq!(
            provenance::sources(&r),
            vec![Source::Observed, Source::Carried]
        );
        assert!(provenance::meets(Level::Ship, &r));
        assert!(!provenance::meets(Level::Full, &r));
    }

    #[test]
    fn full_needs_full_and_observed() {
        let full = record(Some("full"), vec![result("a", Some("observed"))]);
        assert!(provenance::meets(Level::Full, &full));
        let carried = record(Some("full"), vec![result("a", Some("carried"))]);
        assert!(!provenance::meets(Level::Full, &carried));
        assert!(provenance::shortfall(Level::Full, &carried).contains("carried"));
    }

    #[test]
    fn an_old_record_is_unknown_and_meets_nothing() {
        let old = record(None, vec![result("a", None)]);
        assert_eq!(provenance::recorded_level(&old), Recorded::Unknown);
        assert!(!provenance::meets(Level::Ship, &old));
        assert!(!provenance::meets(Level::Full, &old));
        assert!(provenance::shortfall(Level::Full, &old).contains("format version 3"));
    }

    #[test]
    fn an_unrecognised_value_is_unknown() {
        let r = record(Some("turbo"), vec![result("a", Some("guessed"))]);
        assert_eq!(provenance::recorded_level(&r), Recorded::Unknown);
        assert_eq!(provenance::sources(&r), vec![Source::Unknown]);
    }

    #[test]
    fn the_record_check_needs_every_control() {
        let ok = |name| Control { name, passed: true };
        assert!(provenance::admitted(&[ok("a"), ok("b")]));
        assert!(!provenance::admitted(&[
            ok("a"),
            Control {
                name: "b",
                passed: false
            }
        ]));
        assert!(!provenance::admitted(&[]));
    }

    #[test]
    fn provenance_is_version_three_only() {
        let mut r = record(Some("full"), vec![result("a", Some("observed"))]);
        r.version = 2;
        let text = serde_json::to_string(&r).unwrap();
        let err = Record::parse(&text).unwrap_err();
        assert!(err.contains("provenance"), "{err}");
        r.version = 3;
        let back = Record::parse(&serde_json::to_string(&r).unwrap()).unwrap();
        assert_eq!(back, r);
    }

    #[test]
    fn a_version_two_record_reads_with_unknown_provenance() {
        let r = record(None, vec![result("a", None)]);
        let mut value = serde_json::to_value(&r).unwrap();
        value["version"] = 2.into();
        let back = Record::parse(&value.to_string()).unwrap();
        assert_eq!(back.version, 2);
        assert_eq!(provenance::recorded_level(&back), Recorded::Unknown);
    }

    #[test]
    fn a_newer_version_is_refused_by_name() {
        let r = record(Some("full"), Vec::new());
        let mut value = serde_json::to_value(&r).unwrap();
        value["version"] = 4.into();
        assert!(Record::parse(&value.to_string()).is_err());
    }
}
