//! Acceptance tests of the playground (RFC 2026-11-27-executable-property-
//! playground, steps 1 and 2): the control matrix of the queue example, and
//! one test per infrastructure result. Every verdict under test is the
//! kernel's; these tests check that the runner feeds it faithfully.

use proptest::prelude::Strategy;
use proptest::strategy::BoxedStrategy;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};
use tauten_check_kernel::badge::Badge;
use tauten_check_kernel::campaign::Case;
use tauten_check_kernel::control::Expect;
use tauten_scenarios::engine::{
    Adapter, ControlSpec, Settings, Status, Target, evaluate, run_campaign, run_one,
};
use tauten_scenarios::env::Env;
use tauten_scenarios::proc::{Invocation, Limits, Ran, run};
use tauten_scenarios::queue::{Op, PROP_FIFO, PROP_FIFO_NAME, QueueAdapter, controls};
use tauten_scenarios::record::{Replay, replay, save};

const QUEUE: &str = env!("CARGO_BIN_EXE_queue");

/// A scratch base directory, removed when dropped.
struct Base(PathBuf);

impl Base {
    fn new(name: &str) -> Self {
        let dir =
            std::env::temp_dir().join(format!("tauten-scenarios-{}-{name}", std::process::id()));
        let _cleared = fs::remove_dir_all(&dir);
        Self(dir)
    }

    fn settings(&self) -> Settings {
        Settings {
            cases: 60,
            max_rejects: 500,
            shrink_steps: 300,
            seed: 7,
            limits: Limits {
                deadline: Duration::from_secs(10),
                output: 64 * 1024,
            },
            base: self.0.join("cases"),
        }
    }

    /// No case directory is left behind.
    fn assert_clean(&self) {
        let left = fs::read_dir(self.0.join("cases")).map_or(0, Iterator::count);
        assert_eq!(left, 0, "case directories left behind");
    }
}

impl Drop for Base {
    fn drop(&mut self) {
        let _removed = fs::remove_dir_all(&self.0);
    }
}

fn queue_controls() -> Vec<ControlSpec> {
    controls(Path::new(QUEUE))
}

fn target(mode: &str) -> Target {
    Target {
        name: format!("queue-{mode}"),
        program: PathBuf::from(QUEUE),
        env: vec![("QUEUE_MODE".to_string(), mode.to_string())],
    }
}

/// The correct target's control replaced by `t`, negative controls kept.
fn with_positive(t: Target) -> Vec<ControlSpec> {
    let mut list = queue_controls();
    if let Some(first) = list.first_mut() {
        first.target = t;
    }
    list
}

fn pass_or_reproducer_never(report: &tauten_scenarios::engine::PropertyReport<Vec<Op>>) {
    assert_ne!(report.status, Status::Pass);
    assert!(report.badge.is_none());
    assert!(report.reproducer().is_none());
    assert!(!report.line().contains("pass"), "{}", report.line());
}

// ---- the control matrix ---------------------------------------------------

#[test]
fn correct_queue_passes_and_the_defect_and_noop_fail() {
    let base = Base::new("matrix");
    let started = Instant::now();
    let report = evaluate(
        &QueueAdapter,
        PROP_FIFO,
        PROP_FIFO_NAME,
        &queue_controls(),
        &base.settings(),
    );
    assert_eq!(report.status, Status::Pass, "{}", report.line());
    assert_eq!(report.badge, Some(Badge::Tested));
    assert_eq!(report.line(), "fifo-model: pass tested");
    let ran: Vec<usize> = report
        .controls
        .iter()
        .map(|c| c.observed.executed)
        .collect();
    // The correct target executed every wanted case; the defect and the
    // no-op stopped at their first failure.
    assert_eq!(ran.first(), Some(&60));
    for c in report.controls.iter().skip(1) {
        let r = c.observed.reproducer.as_ref();
        assert!(r.is_some(), "{} was not caught", c.name);
    }
    eprintln!("matrix: {ran:?} cases executed, {:?}", started.elapsed());
    base.assert_clean();
}

#[test]
fn faulty_queue_yields_a_reduced_case_that_reproduces() {
    let base = Base::new("faulty");
    let report = evaluate(
        &QueueAdapter,
        PROP_FIFO,
        PROP_FIFO_NAME,
        &with_positive(target("lifo")),
        &base.settings(),
    );
    assert_eq!(report.status, Status::Fail, "{}", report.line());
    assert!(report.badge.is_none());
    let r = report.reproducer().expect("a recorded reproducer");
    // The smallest failing case is push, push, pop (three operations).
    assert!(r.input.len() <= 4, "not reduced: {}", r.text);
    assert!(r.input.contains(&Op::Pop));
    assert!(r.shrink_steps > 0);
    // It reproduces: the saved record replays to the same failure.
    let dir = base.0.join("record");
    save(&dir, PROP_FIFO_NAME, r).expect("save");
    let again = replay(
        &dir,
        &QueueAdapter,
        &target("lifo"),
        &base.settings(),
        false,
    )
    .expect("replay");
    assert_eq!(again, Replay::Reproduced);
    // ... and fails in a fresh environment against the same target only.
    let mut trace = Vec::new();
    assert_eq!(
        run_one(
            &QueueAdapter,
            &target("lifo"),
            &base.settings(),
            &r.input,
            &mut trace
        ),
        Case::Fail(PROP_FIFO)
    );
    assert_eq!(
        run_one(
            &QueueAdapter,
            &target("fifo"),
            &base.settings(),
            &r.input,
            &mut trace
        ),
        Case::Pass
    );
    eprintln!(
        "faulty: reduced to {:?} in {} steps",
        r.text, r.shrink_steps
    );
    base.assert_clean();
}

#[test]
fn noop_fails_a_check_of_actual_changed_state() {
    let base = Base::new("noop");
    let seen = run_campaign(&QueueAdapter, &target("noop"), PROP_FIFO, &base.settings());
    assert_eq!(seen.status, Status::Fail);
    let r = seen.reproducer.expect("a recorded reproducer");
    // The failure is a state observation (len or pop after a push), so the
    // case contains a push and something that reads the state back.
    assert!(r.input.iter().any(|op| matches!(op, Op::Push(_))));
    assert!(r.input.iter().any(|op| matches!(op, Op::Pop | Op::Len)));
    assert!(r.input.len() <= 3, "not reduced: {}", r.text);
}

#[test]
fn removed_negative_controls_report_uncalibrated_not_pass() {
    let base = Base::new("uncalibrated");
    let only_correct: Vec<ControlSpec> = queue_controls().into_iter().take(1).collect();
    let report = evaluate(
        &QueueAdapter,
        PROP_FIFO,
        PROP_FIFO_NAME,
        &only_correct,
        &base.settings(),
    );
    assert_eq!(report.status, Status::Uncalibrated);
    pass_or_reproducer_never(&report);
    assert_eq!(report.line(), "fifo-model: uncalibrated");
    // A required set of positive controls only, however many.
    let two = vec![
        only_correct[0].clone(),
        ControlSpec {
            id: 9,
            ..only_correct[0].clone()
        },
    ];
    assert_eq!(
        evaluate(
            &QueueAdapter,
            PROP_FIFO,
            PROP_FIFO_NAME,
            &two,
            &base.settings()
        )
        .status,
        Status::Uncalibrated
    );
    assert_eq!(
        evaluate(
            &QueueAdapter,
            PROP_FIFO,
            PROP_FIFO_NAME,
            &[],
            &base.settings()
        )
        .status,
        Status::Uncalibrated
    );
}

#[test]
fn a_negative_control_that_passes_is_not_a_pass() {
    let base = Base::new("survived");
    // The "defect" is the correct executable: it does not fail the property.
    let mut list = queue_controls();
    if let Some(c) = list.get_mut(1) {
        c.target = target("fifo");
    }
    let report = evaluate(
        &QueueAdapter,
        PROP_FIFO,
        PROP_FIFO_NAME,
        &list,
        &base.settings(),
    );
    assert_eq!(report.status, Status::ControlSurvived);
    pass_or_reproducer_never(&report);
}

// ---- infrastructure results -----------------------------------------------

#[test]
fn deadline_is_a_timeout_never_a_pass() {
    let base = Base::new("deadline");
    let mut s = base.settings();
    s.limits.deadline = Duration::from_millis(300);
    let report = evaluate(
        &QueueAdapter,
        PROP_FIFO,
        PROP_FIFO_NAME,
        &with_positive(target("hang")),
        &s,
    );
    assert_eq!(report.status, Status::Timeout);
    pass_or_reproducer_never(&report);
    base.assert_clean();
}

#[test]
fn missing_tool_is_tool_missing_never_a_pass() {
    let base = Base::new("missing");
    let mut gone = target("fifo");
    gone.program = base.0.join("no-such-queue");
    let report = evaluate(
        &QueueAdapter,
        PROP_FIFO,
        PROP_FIFO_NAME,
        &with_positive(gone),
        &base.settings(),
    );
    assert_eq!(report.status, Status::ToolMissing);
    pass_or_reproducer_never(&report);
    assert_eq!(report.line(), "fifo-model: tool-missing");
}

#[test]
fn output_flood_is_broken_never_a_pass() {
    let base = Base::new("flood");
    let report = evaluate(
        &QueueAdapter,
        PROP_FIFO,
        PROP_FIFO_NAME,
        &with_positive(target("flood")),
        &base.settings(),
    );
    assert_eq!(report.status, Status::Broken);
    pass_or_reproducer_never(&report);
}

/// An adapter whose executions are scripted, to reach results a real
/// executable cannot reach on demand.
struct Script {
    /// What an execution shows, from the target's name, the case and how
    /// many executions have happened.
    run: fn(&str, u32, usize) -> Case,
    calls: AtomicUsize,
    fail_setup: bool,
    fail_teardown: bool,
    accept: fn(u32) -> bool,
}

impl Script {
    fn new(run: fn(&str, u32, usize) -> Case) -> Self {
        Self {
            run,
            calls: AtomicUsize::new(0),
            fail_setup: false,
            fail_teardown: false,
            accept: |_| true,
        }
    }
}

impl Adapter for Script {
    type Input = u32;
    fn name(&self) -> String {
        "script-1".to_string()
    }
    fn strategy(&self) -> BoxedStrategy<u32> {
        (1_u32..=64).boxed()
    }
    fn encode(&self, n: &u32) -> String {
        n.to_string()
    }
    fn decode(&self, text: &str) -> Result<u32, String> {
        text.trim().parse().map_err(|e| format!("{e}"))
    }
    fn valid(&self, n: &u32) -> bool {
        (self.accept)(*n)
    }
    fn setup(&self, _env: &Env, _n: &u32) -> Result<(), String> {
        if self.fail_setup {
            Err("setup hook failed".to_string())
        } else {
            Ok(())
        }
    }
    fn execute(
        &self,
        t: &Target,
        _env: &Env,
        n: &u32,
        _l: &Limits,
        _trace: &mut Vec<String>,
    ) -> Case {
        (self.run)(&t.name, *n, self.calls.fetch_add(1, Ordering::SeqCst))
    }
    fn teardown(&self, _env: &Env) -> Result<(), String> {
        if self.fail_teardown {
            Err("cleanup hook failed".to_string())
        } else {
            Ok(())
        }
    }
}

fn scripted(name: &str, expect: Expect) -> ControlSpec {
    ControlSpec {
        id: if matches!(expect, Expect::Pass) { 0 } else { 1 },
        name: name.to_string(),
        target: Target {
            name: name.to_string(),
            program: PathBuf::new(),
            env: Vec::new(),
        },
        expect,
    }
}

fn scripted_pair() -> Vec<ControlSpec> {
    vec![
        scripted("good", Expect::Pass),
        scripted("bad", Expect::Fail),
    ]
}

/// Good passes, bad fails the property for large cases.
fn healthy(target: &str, n: u32, _call: usize) -> Case {
    if target == "bad" && n >= 8 {
        Case::Fail(0)
    } else {
        Case::Pass
    }
}

#[test]
fn the_scripted_adapter_itself_passes_when_healthy() {
    let base = Base::new("healthy");
    let s = Script::new(healthy);
    let report = evaluate(&s, 0, "p", &scripted_pair(), &base.settings());
    assert_eq!(report.status, Status::Pass, "{}", report.line());
}

#[test]
fn failed_setup_is_broken_never_a_pass() {
    let base = Base::new("setup");
    let mut s = Script::new(healthy);
    s.fail_setup = true;
    let report = evaluate(&s, 0, "p", &scripted_pair(), &base.settings());
    assert_eq!(report.status, Status::Broken);
    assert_eq!(
        report.controls.first().map(|c| c.observed.executed),
        Some(1)
    );
    base.assert_clean();
}

#[test]
fn failed_cleanup_is_broken_never_a_pass() {
    let base = Base::new("cleanup");
    let mut s = Script::new(healthy);
    s.fail_teardown = true;
    let report = evaluate(&s, 0, "p", &scripted_pair(), &base.settings());
    assert_eq!(report.status, Status::Broken);
    // The environment is still removed after a failed hook.
    base.assert_clean();
}

#[test]
fn zero_cases_is_empty_never_a_pass() {
    let base = Base::new("zero");
    let mut settings = base.settings();
    settings.cases = 0;
    let report = evaluate(
        &QueueAdapter,
        PROP_FIFO,
        PROP_FIFO_NAME,
        &queue_controls(),
        &settings,
    );
    assert_eq!(report.status, Status::Empty);
    assert_eq!(report.line(), "fifo-model: empty");
    assert!(report.badge.is_none());
}

#[test]
fn only_rejections_is_empty_or_exhausted_never_a_pass() {
    let base = Base::new("rejects");
    let mut s = Script::new(healthy);
    s.accept = |_| false;
    let report = evaluate(&s, 0, "p", &scripted_pair(), &base.settings());
    assert_eq!(report.status, Status::Exhausted);
    pass_or_reproducer_never(&scripted_report(&report));
}

/// `pass_or_reproducer_never` is stated for the queue's input type; the
/// scripted report is checked field by field.
fn scripted_report(
    r: &tauten_scenarios::engine::PropertyReport<u32>,
) -> tauten_scenarios::engine::PropertyReport<Vec<Op>> {
    tauten_scenarios::engine::PropertyReport {
        property: r.property,
        name: r.name.clone(),
        status: r.status,
        badge: r.badge,
        controls: Vec::new(),
    }
}

#[test]
fn an_exhausted_rejection_budget_is_not_a_pass_even_after_some_passes() {
    let base = Base::new("some-rejects");
    let mut s = Script::new(healthy);
    // One case in 64 is valid: the budget runs out before 60 are executed.
    s.accept = |n| n == 5;
    let mut settings = base.settings();
    settings.max_rejects = 20;
    let report = evaluate(&s, 0, "p", &scripted_pair(), &settings);
    assert_eq!(report.status, Status::Exhausted);
    assert!(report.badge.is_none());
}

/// Cases of at least 8 fail property 0; smaller ones fail property 1.
fn two_properties(t: &str, n: u32, _call: usize) -> Case {
    match (t, n) {
        ("bad", n) if n >= 8 => Case::Fail(0),
        ("bad", _) => Case::Fail(1),
        _ => Case::Pass,
    }
}

#[test]
fn a_candidate_failing_another_property_is_discarded_not_kept() {
    let base = Base::new("other-candidate");
    let s = Script::new(two_properties);
    let bad = Target {
        name: "bad".to_string(),
        program: PathBuf::new(),
        env: Vec::new(),
    };
    let seen = run_campaign(&s, &bad, 0, &base.settings());
    assert_eq!(seen.status, Status::Fail);
    let r = seen
        .reproducer
        .expect("a reproducer of the property asked about");
    // Shrinking toward 1 crosses the boundary: every candidate below 8
    // fails property 1 and is dropped, so the reproducer is at least 8 and
    // fails property 0, never the other one.
    assert!(
        r.input >= 8,
        "kept a candidate of another property: {}",
        r.input
    );
    assert_eq!(r.input, 8, "not reduced to the boundary");
    assert!(r.discarded > 0);
}

#[test]
fn cases_failing_only_another_property_are_other_property() {
    let base = Base::new("other-property");
    let s = Script::new(two_properties);
    let controls = vec![
        scripted("good", Expect::Pass),
        scripted("bad", Expect::Fail),
    ];
    // The property asked about is 2; the cases fail 0 and 1.
    let report = evaluate(&s, 2, "p", &controls, &base.settings());
    assert_eq!(report.status, Status::OtherProperty);
    assert!(report.badge.is_none());
    assert!(
        report
            .controls
            .iter()
            .all(|c| c.observed.reproducer.is_none())
    );
    assert_eq!(report.line(), "p: other-property");
}

/// The first execution fails, every later one passes.
fn flaky(t: &str, _n: u32, call: usize) -> Case {
    if t == "good" && call == 0 {
        Case::Fail(0)
    } else {
        Case::Pass
    }
}

#[test]
fn a_failure_that_does_not_reproduce_is_not_certified() {
    let base = Base::new("flaky");
    let s = Script::new(flaky);
    let good = Target {
        name: "good".to_string(),
        program: PathBuf::new(),
        env: Vec::new(),
    };
    let seen = run_campaign(&s, &good, 0, &base.settings());
    assert_eq!(seen.status, Status::NotReproduced);
    assert!(seen.reproducer.is_none());
    // As a control it satisfies neither expectation.
    let s = Script::new(flaky);
    let report = evaluate(&s, 0, "p", &scripted_pair(), &base.settings());
    assert_eq!(report.status, Status::NotReproduced);
    pass_or_reproducer_never(&scripted_report(&report));
    assert!(report.reproducer().is_none());
}

/// Fails the property only the first time a reproduction is asked for, then
/// times out: infrastructure during the final re-execution.
fn timeout_on_reproduction(t: &str, _n: u32, call: usize) -> Case {
    match (t, call) {
        ("good", 0) => Case::Fail(0),
        ("good", _) => Case::Timeout,
        _ => Case::Pass,
    }
}

#[test]
fn infrastructure_during_shrinking_aborts_and_records_nothing() {
    let base = Base::new("abort");
    let s = Script::new(timeout_on_reproduction);
    let good = Target {
        name: "good".to_string(),
        program: PathBuf::new(),
        env: Vec::new(),
    };
    let seen = run_campaign(&s, &good, 0, &base.settings());
    assert_eq!(seen.status, Status::Timeout);
    assert!(seen.reproducer.is_none());
}

// ---- replay -----------------------------------------------------------------

#[test]
fn replay_against_a_changed_target_is_refused_unless_asked() {
    let base = Base::new("replay");
    let s = base.settings();
    let seen = run_campaign(&QueueAdapter, &target("lifo"), PROP_FIFO, &s);
    let r = seen.reproducer.expect("a reproducer");
    let dir = base.0.join("record");
    save(&dir, PROP_FIFO_NAME, &r).expect("save");
    let snapshot = |d: &Path| -> Vec<(String, Vec<u8>)> {
        let mut files: Vec<(String, Vec<u8>)> = fs::read_dir(d)
            .expect("read record")
            .filter_map(Result::ok)
            .map(|e| {
                (
                    e.file_name().to_string_lossy().into_owned(),
                    fs::read(e.path()).unwrap_or_default(),
                )
            })
            .collect();
        files.sort();
        files
    };
    let before = snapshot(&dir);

    // Same target: replays.
    assert_eq!(
        replay(&dir, &QueueAdapter, &target("lifo"), &s, false),
        Ok(Replay::Reproduced)
    );

    // The rebuilt, fixed target is a different identity: refused.
    let fixed = target("fifo");
    let refused = replay(&dir, &QueueAdapter, &fixed, &s, false).expect("replay");
    let Replay::Refused { recorded, current } = refused else {
        panic!("not refused: {refused:?}")
    };
    assert!(
        recorded.contains("queue-lifo") && current.contains("queue-fifo"),
        "{recorded} / {current}"
    );

    // Asked for explicitly: a new observation under both identities, and it
    // does not mark the record reproduced.
    let asked = replay(&dir, &QueueAdapter, &fixed, &s, true).expect("replay");
    let Replay::ChangedTarget {
        recorded,
        current,
        fails_now,
        observed,
    } = asked
    else {
        panic!("{asked:?}")
    };
    assert!(recorded.contains("queue-lifo") && current.contains("queue-fifo"));
    assert!(!fails_now);
    assert_eq!(observed, Case::Pass);
    assert_eq!(
        snapshot(&dir),
        before,
        "the record was changed by a changed-target run"
    );
}

#[test]
fn replay_against_a_changed_adapter_or_environment_is_refused() {
    let base = Base::new("replay-env");
    let s = base.settings();
    let seen = run_campaign(&QueueAdapter, &target("lifo"), PROP_FIFO, &s);
    let r = seen.reproducer.expect("a reproducer");
    let dir = base.0.join("record");
    save(&dir, PROP_FIFO_NAME, &r).expect("save");
    let mut other = base.settings();
    other.limits.deadline = Duration::from_secs(3);
    let refused = replay(&dir, &QueueAdapter, &target("lifo"), &other, false).expect("replay");
    assert!(matches!(refused, Replay::Refused { .. }), "{refused:?}");
}

// ---- the native environment -----------------------------------------------

#[test]
fn environments_do_not_share_files_and_start_empty() {
    let base = Base::new("env");
    let a = Env::create(&base.0.join("cases")).expect("a");
    let b = Env::create(&base.0.join("cases")).expect("b");
    assert_ne!(a.root, b.root);
    for e in [&a, &b] {
        for dir in [&e.home, &e.tmp, &e.work] {
            assert_eq!(
                fs::read_dir(dir).expect("dir").count(),
                0,
                "{} is not empty",
                dir.display()
            );
        }
        for (name, value) in e.vars() {
            if name.starts_with("XDG_") {
                assert_eq!(fs::read_dir(&value).expect("xdg").count(), 0);
            }
        }
    }
    fs::write(a.work.join("left-behind"), b"x").expect("write");
    assert!(!b.work.join("left-behind").exists());
    let root = a.root.clone();
    a.cleanup().expect("cleanup");
    assert!(!root.exists());
    b.cleanup().expect("cleanup");
}

#[test]
fn a_case_cannot_observe_an_earlier_cases_state() {
    let base = Base::new("isolation");
    let s = base.settings();
    let mut trace = Vec::new();
    let t = target("fifo");
    // The first case leaves an item in the queue's state file.
    assert_eq!(
        run_one(
            &QueueAdapter,
            &t,
            &s,
            &vec![Op::Push(4), Op::Len],
            &mut trace
        ),
        Case::Pass
    );
    // The second starts fresh: a leaked item would make `pop` answer 4.
    assert_eq!(
        run_one(&QueueAdapter, &t, &s, &vec![Op::Pop], &mut trace),
        Case::Pass
    );
    assert_eq!(
        run_one(&QueueAdapter, &t, &s, &vec![Op::Len], &mut trace),
        Case::Pass
    );
    base.assert_clean();
}

fn tool(name: &str) -> Option<PathBuf> {
    ["/usr/bin", "/bin"]
        .iter()
        .map(|d| Path::new(d).join(name))
        .find(|p| p.exists())
}

#[test]
fn a_command_sees_only_the_case_environment() {
    let base = Base::new("vars");
    let Some(env_tool) = tool("env") else {
        panic!("`env` is needed for this test")
    };
    let e = Env::create(&base.0.join("cases")).expect("env");
    let mut vars = e.vars();
    vars.push(("EXPLICIT".to_string(), "1".to_string()));
    let limits = Limits {
        deadline: Duration::from_secs(5),
        output: 64 * 1024,
    };
    let ran = run(
        &Invocation {
            program: &env_tool,
            args: &[],
            stdin: &[],
            env: &vars,
            cwd: &e.work,
        },
        &limits,
    );
    let Ran::Done {
        status: Some(0),
        stdout,
        ..
    } = ran
    else {
        panic!("{ran:?}")
    };
    let text = String::from_utf8_lossy(&stdout).into_owned();
    let mut names: Vec<&str> = text
        .lines()
        .filter_map(|l| l.split_once('=').map(|(k, _)| k))
        .collect();
    names.sort_unstable();
    let mut want: Vec<&str> = vec![
        "EXPLICIT",
        "HOME",
        "TEMP",
        "TMP",
        "TMPDIR",
        "XDG_CACHE_HOME",
        "XDG_CONFIG_HOME",
        "XDG_DATA_HOME",
        "XDG_STATE_HOME",
    ];
    want.sort_unstable();
    // `env` may add `PWD` or `_` itself in some shells; it is not a shell.
    assert_eq!(names, want);
    e.cleanup().expect("cleanup");
}

// ---- process supervision --------------------------------------------------

fn alive(pid: i32) -> bool {
    fs::read_to_string(format!("/proc/{pid}/stat")).is_ok_and(|s| !s.contains(") Z"))
}

#[test]
fn a_deadline_kills_the_process_group() {
    let base = Base::new("group");
    let Some(sh) = tool("sh") else {
        panic!("`sh` is needed for this test")
    };
    let e = Env::create(&base.0.join("cases")).expect("env");
    let args = vec![
        "-c".to_string(),
        "sleep 30 & echo $! > pid; wait".to_string(),
    ];
    let limits = Limits {
        deadline: Duration::from_millis(500),
        output: 4096,
    };
    let started = Instant::now();
    let ran = run(
        &Invocation {
            program: &sh,
            args: &args,
            stdin: &[],
            env: &e.vars(),
            cwd: &e.work,
        },
        &limits,
    );
    assert!(matches!(ran, Ran::Timeout), "{ran:?}");
    assert!(
        started.elapsed() < Duration::from_secs(10),
        "the deadline was not enforced"
    );
    let pid: i32 = fs::read_to_string(e.work.join("pid"))
        .expect("pid file")
        .trim()
        .parse()
        .expect("pid");
    let mut gone = false;
    for _ in 0..200 {
        if !alive(pid) {
            gone = true;
            break;
        }
        std::thread::sleep(Duration::from_millis(10));
    }
    assert!(gone, "the descendant outlived the deadline");
    e.cleanup().expect("cleanup");
}

#[test]
fn an_output_overflow_kills_and_is_reported() {
    let base = Base::new("output");
    let e = Env::create(&base.0.join("cases")).expect("env");
    let vars: Vec<(String, String)> = vec![("QUEUE_MODE".to_string(), "flood".to_string())];
    let limits = Limits {
        deadline: Duration::from_secs(10),
        output: 8 * 1024,
    };
    let args = vec!["len".to_string()];
    let ran = run(
        &Invocation {
            program: Path::new(QUEUE),
            args: &args,
            stdin: &[],
            env: &vars,
            cwd: &e.work,
        },
        &limits,
    );
    assert!(matches!(ran, Ran::OutputLimit), "{ran:?}");
    e.cleanup().expect("cleanup");
}

#[test]
fn arguments_are_an_argv_array_never_a_shell_string() {
    let base = Base::new("argv");
    let e = Env::create(&base.0.join("cases")).expect("env");
    // A generated string with shell syntax is one argument: the queue sees
    // `push` with an operand that is not an integer and refuses it (exit 2),
    // and nothing in `$(...)` runs.
    let args = vec![
        "push".to_string(),
        "$(touch pwned); `touch pwned`; 1".to_string(),
    ];
    let vars = e.vars();
    let limits = Limits {
        deadline: Duration::from_secs(5),
        output: 4096,
    };
    let ran = run(
        &Invocation {
            program: Path::new(QUEUE),
            args: &args,
            stdin: &[],
            env: &vars,
            cwd: &e.work,
        },
        &limits,
    );
    let Ran::Done { status, .. } = ran else {
        panic!("{ran:?}")
    };
    assert_eq!(status, Some(2));
    assert!(!e.work.join("pwned").exists());
    e.cleanup().expect("cleanup");
}

#[test]
fn any_i64_roundtrips_through_the_adapter_text() {
    // The record's text is the case: encode and decode agree.
    let a = QueueAdapter;
    let ops = vec![Op::Push(i64::MIN), Op::Pop, Op::Len, Op::Push(-1)];
    assert_eq!(a.decode(&a.encode(&ops)), Ok(ops));
}
