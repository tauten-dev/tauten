//! The ship-planner trial (RFC 2026-11-27-executable-property-playground,
//! step 3, #112): `cargo tauten proofs --level ship` from the previous
//! record equals `--level full` on the same tree, under generated projects
//! and edit sequences, with the two historical defects (#79, #80) planted as
//! negative controls, and two wrong narrowings (#94, #92) planted beside them. Every verdict is the kernel's.
//!
//! Tested evidence only: this trial adds no claim and no badge.

use proptest::strategy::{BoxedStrategy, Strategy};
use proptest::test_runner::TestRunner;
use std::fs;
use std::path::PathBuf;
use std::sync::OnceLock;
use std::time::{Duration, Instant};
use tauten_check_kernel::badge::Badge;
use tauten_check_kernel::campaign::Case;
use tauten_scenarios::engine::{
    Adapter, PropertyReport, Settings, Status, Target, evaluate, run_one,
};
use tauten_scenarios::env::Env;
use tauten_scenarios::planted::{Planted, planted, shipped};
use tauten_scenarios::proc::Limits;
use tauten_scenarios::ship::{
    Edit, PROP_AGREE, PROP_AGREE_NAME, Scenario, ShipAdapter, controls, target,
};

struct Binaries {
    shipped: PathBuf,
    planted: PathBuf,
}

fn binaries() -> &'static Binaries {
    static BUILT: OnceLock<Result<Binaries, String>> = OnceLock::new();
    match BUILT.get_or_init(|| {
        let started = Instant::now();
        let b = Binaries {
            shipped: shipped()?,
            planted: planted()?,
        };
        eprintln!(
            "trial: built the shipped binary and the planted copy in {:?}",
            started.elapsed()
        );
        Ok(b)
    }) {
        Ok(b) => b,
        Err(e) => panic!("building the tools under test: {e}"),
    }
}

fn settings(name: &str, cases: u32) -> Settings {
    Settings {
        cases,
        max_rejects: 5000,
        shrink_steps: 150,
        seed: 112,
        limits: Limits {
            deadline: Duration::from_secs(60),
            output: 1 << 20,
        },
        base: std::env::temp_dir().join(format!("tauten-ship-trial-{}-{name}", std::process::id())),
    }
}

fn required() -> Vec<tauten_scenarios::engine::ControlSpec> {
    let b = binaries();
    controls(&b.shipped, &b.planted)
}

/// The campaign, run once for the tests that read it.
fn trial() -> &'static (PropertyReport<Scenario>, Duration) {
    static REPORT: OnceLock<(PropertyReport<Scenario>, Duration)> = OnceLock::new();
    REPORT.get_or_init(|| {
        let s = settings("trial", 60);
        let started = Instant::now();
        let report = evaluate(&ShipAdapter, PROP_AGREE, PROP_AGREE_NAME, &required(), &s);
        let elapsed = started.elapsed();
        summarize(&report, elapsed);
        let _cleaned = fs::remove_dir_all(&s.base);
        (report, elapsed)
    })
}

/// The trial: calibrated, and the shipped planner passes while each planted
/// historical defect is found and reduced.
#[test]
fn ship_agrees_with_full_and_both_planted_defects_are_found() {
    let (report, _) = trial();
    assert_eq!(report.status, Status::Pass, "{}", report.line());
    assert_eq!(report.badge, Some(Badge::Tested));
    assert_eq!(report.line(), "ship-equals-full: pass tested");
    for c in report.controls.iter().skip(1) {
        let r = c.observed.reproducer.as_ref();
        assert!(r.is_some(), "{} was not found", c.name);
    }
}

fn summarize(report: &PropertyReport<Scenario>, elapsed: Duration) {
    eprintln!("trial: {} in {elapsed:?}", report.line());
    for c in &report.controls {
        eprintln!(
            "trial: control {}: {} executed {} rejected {}",
            c.name,
            c.observed.status.label(),
            c.observed.executed,
            c.observed.rejected
        );
        if let Some(r) = &c.observed.reproducer {
            let edits = r.input.edits.len();
            eprintln!(
                "trial: reproducer of {}: {} lines, {edits} edit(s), {} shrink steps{}\n{}",
                c.name,
                r.text.lines().count(),
                r.shrink_steps,
                if r.budget_exhausted {
                    " (budget exhausted)"
                } else {
                    ""
                },
                r.text
            );
        }
    }
}

/// A reduced reproducer replays: it fails the planted tool and passes the
/// shipped one, in fresh environments.
#[test]
fn reproducers_replay_against_the_planted_tools_only() {
    let s = settings("replay", 1);
    let b = binaries();
    let (report, _) = trial();
    for c in report.controls.iter().skip(1) {
        let r = c
            .observed
            .reproducer
            .as_ref()
            .unwrap_or_else(|| panic!("{} not found", c.name));
        let again = ShipAdapter
            .decode(&r.text)
            .unwrap_or_else(|e| panic!("{e}"));
        assert_eq!(again, r.input, "encode/decode roundtrip");
        let plant = match c.id {
            1 => Planted::PerFileClosure,
            2 => Planted::EmptyMutantFingerprint,
            3 => Planted::FieldNotationUnbound,
            _ => Planted::ConeWithoutImports,
        };
        let mut trace = Vec::new();
        let planted = run_one(
            &ShipAdapter,
            &target("planted", &b.planted, Some(plant)),
            &s,
            &again,
            &mut trace,
        );
        assert_eq!(planted, Case::Fail(PROP_AGREE), "{}: {trace:?}", c.name);
        let mut trace = Vec::new();
        let real = run_one(
            &ShipAdapter,
            &target("shipped", &b.shipped, None),
            &s,
            &again,
            &mut trace,
        );
        assert_eq!(real, Case::Pass, "{}: {trace:?}", c.name);
    }
    let _cleaned = fs::remove_dir_all(&s.base);
}

/// Without its negative controls the campaign claims nothing.
#[test]
fn without_negative_controls_the_trial_is_uncalibrated() {
    let s = settings("uncalibrated", 3);
    let mut only = required();
    only.truncate(1);
    let report = evaluate(&ShipAdapter, PROP_AGREE, PROP_AGREE_NAME, &only, &s);
    assert_eq!(report.status, Status::Uncalibrated);
    assert!(report.badge.is_none());
    assert_eq!(report.line(), "ship-equals-full: uncalibrated");
}

fn sample(seed_cases: usize) -> Vec<Scenario> {
    let mut runner = TestRunner::deterministic();
    let strategy = ShipAdapter.strategy();
    (0..seed_cases)
        .filter_map(|_| strategy.new_tree(&mut runner).ok())
        .map(|t| proptest::strategy::ValueTree::current(&t))
        .collect()
}

#[test]
fn a_scenario_roundtrips_through_its_text() {
    for s in sample(200) {
        assert_eq!(ShipAdapter.decode(&ShipAdapter.encode(&s)), Ok(s));
    }
    assert!(ShipAdapter.decode("edit nonsense").is_err());
}

/// A no-op edit changes no byte: the case is rejected, in `valid` and as run,
/// never counted as a pass.
#[test]
fn an_edit_that_changes_no_byte_is_a_rejected_case() {
    let b = binaries();
    let s = settings("noop", 3);
    let live = sample(200)
        .into_iter()
        .find(|s| ShipAdapter.valid(s))
        .unwrap_or_else(|| panic!("no valid sample"));
    // Moving a declaration to the file it is already in changes nothing.
    let mut noop = live.clone();
    let file = noop.model.decls.first().map_or(0, |d| d.file);
    noop.edits = vec![Edit::Move(0, file)];
    assert!(!ShipAdapter.valid(&noop));
    let mut trace = Vec::new();
    let ran = run_one(
        &ShipAdapter,
        &target("shipped", &b.shipped, None),
        &s,
        &noop,
        &mut trace,
    );
    assert_eq!(ran, Case::Reject);
    // One no-op among real edits spoils the whole case.
    let mut mixed = live.clone();
    mixed.edits = vec![Edit::Extra, Edit::Move(0, file)];
    assert!(!ShipAdapter.valid(&mixed));
    // A campaign that only generates no-ops never passes.
    let adapter = NoopOnly;
    let report = evaluate(&adapter, PROP_AGREE, PROP_AGREE_NAME, &required(), &s);
    assert_ne!(report.status, Status::Pass, "{}", report.line());
    assert!(report.badge.is_none());
    let _cleaned = fs::remove_dir_all(&s.base);
}

/// The ship adapter with a generator that only yields no-op edits.
struct NoopOnly;

impl Adapter for NoopOnly {
    type Input = Scenario;

    fn name(&self) -> String {
        "noop-only".to_string()
    }

    fn strategy(&self) -> BoxedStrategy<Scenario> {
        ShipAdapter
            .strategy()
            .prop_map(|mut s| {
                let file = s.model.decls.first().map_or(0, |d| d.file);
                s.edits = vec![Edit::Move(0, file)];
                s
            })
            .boxed()
    }

    fn encode(&self, input: &Scenario) -> String {
        ShipAdapter.encode(input)
    }

    fn decode(&self, text: &str) -> Result<Scenario, String> {
        ShipAdapter.decode(text)
    }

    fn valid(&self, input: &Scenario) -> bool {
        ShipAdapter.valid(input)
    }

    fn setup(&self, env: &Env, input: &Scenario) -> Result<(), String> {
        ShipAdapter.setup(env, input)
    }

    fn execute(
        &self,
        target: &Target,
        env: &Env,
        input: &Scenario,
        limits: &Limits,
        trace: &mut Vec<String>,
    ) -> Case {
        ShipAdapter.execute(target, env, input, limits, trace)
    }
}

/// A fixed example for the wrong narrowing of #94 (no field-notation rule):
/// a proof file mentions a helper only as `x.h2`, and the helper's body
/// changes. The shipped planner re-runs the claim and agrees with full; the
/// planted copy reuses the old result and does not. A campaign that finds it
/// is a bonus; this example does not depend on one.
#[test]
fn a_field_mention_is_what_the_planted_narrowing_misses() {
    let text = "files 1\nextra 0\ntoolchain 0\nextra-file imports=0 built=0\naudit 0\n\
decl 0 file=0 tag=0 calls=\ndecl 1 file=0 tag=0 calls=\ndecl 2 file=0 tag=0 calls=\ndecl 3 file=0 tag=0 calls=\n\
claim 0 proof=0 imports=0 uses=0\nmention decl=2 style=2\nmutant defined=1 exact=0 def=0 private=0\n\
edit body-of-mention 0\nedit body-of-mention 0\n";
    let scenario = ShipAdapter.decode(text).unwrap_or_else(|e| panic!("{e}"));
    assert!(ShipAdapter.valid(&scenario));
    let s = settings("field-example", 1);
    let b = binaries();
    let mut trace = Vec::new();
    let real = run_one(
        &ShipAdapter,
        &target("shipped", &b.shipped, None),
        &s,
        &scenario,
        &mut trace,
    );
    assert_eq!(real, Case::Pass, "{trace:?}");
    let mut trace = Vec::new();
    let planted = run_one(
        &ShipAdapter,
        &target("planted", &b.planted, Some(Planted::FieldNotationUnbound)),
        &s,
        &scenario,
        &mut trace,
    );
    assert_eq!(planted, Case::Fail(PROP_AGREE), "{trace:?}");
    let _cleaned = fs::remove_dir_all(&s.base);
}
