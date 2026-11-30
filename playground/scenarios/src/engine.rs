//! The campaign engine: generate cases, run them, shrink, and hand every
//! decision to the proved kernel.
//!
//! The runner reads each executed case into a kernel [`Case`]. Whether the
//! campaign passed is `campaign::seen`; whether a shrink candidate replaces
//! the reproducer is `campaign::keep`; whether the required set has a
//! negative control is `campaign::calibrated`; whether the set of controls
//! passed is `control::admit`; whether a saved record is about the current
//! inputs is `binding::fresh`; what may be said is `badge::badge`.

use crate::env::Env;
use crate::proc::Limits;
use crate::{digest, hex};
use proptest::strategy::{BoxedStrategy, Strategy, ValueTree};
use proptest::test_runner::{Config, RngAlgorithm, TestRng, TestRunner};
use std::fmt::Debug;
use std::fs;
use std::path::PathBuf;
use tauten_check_kernel::badge::{self, Badge, Method, Relation};
use tauten_check_kernel::binding::{self, Binding};
use tauten_check_kernel::campaign::{self, Case, Shrink};
use tauten_check_kernel::control::{self, Control, Expect, Observation, Seen};

/// Binding key: the executable under test.
pub const KEY_TARGET: usize = 0;
/// Binding key: the adapter (generator, oracle, executor).
pub const KEY_ADAPTER: usize = 1;
/// Binding key: the environment configuration.
pub const KEY_ENVIRONMENT: usize = 2;
/// Binding key: the concrete case.
pub const KEY_CASE: usize = 3;

/// The executable under test and the explicit environment it is given.
#[derive(Debug, Clone)]
pub struct Target {
    /// A name for reports.
    pub name: String,
    /// The program.
    pub program: PathBuf,
    /// Variables the target sees besides the case environment.
    pub env: Vec<(String, String)>,
}

impl Target {
    /// What identifies this target: its name, a digest of the program's
    /// bytes (`missing` if it cannot be read) and its explicit variables.
    #[must_use]
    pub fn identity(&self) -> String {
        let bytes = fs::read(&self.program).ok();
        let binary = bytes
            .as_deref()
            .map_or_else(|| "missing".to_string(), digest);
        let mut vars: Vec<String> = self.env.iter().map(|(k, v)| format!("{k}={v}")).collect();
        vars.sort();
        format!("{} binary={binary} env={}", self.name, vars.join(","))
    }
}

/// How a campaign is run.
#[derive(Debug, Clone)]
pub struct Settings {
    /// Executed (non-rejected) cases wanted.
    pub cases: u32,
    /// Rejected cases tolerated before the campaign gives up.
    pub max_rejects: u32,
    /// Shrink candidates tried before the best so far is taken.
    pub shrink_steps: u32,
    /// Seed of the generator. It explains how a case was found; it is not a
    /// binding and not sufficient for replay.
    pub seed: u64,
    /// Per-command limits.
    pub limits: Limits,
    /// Where case directories are allocated.
    pub base: PathBuf,
}

impl Settings {
    /// The environment configuration, as bound in a record.
    #[must_use]
    pub fn environment(&self) -> String {
        format!(
            "native-v1 deadline_ms={} output_bytes={}",
            self.limits.deadline.as_millis(),
            self.limits.output
        )
    }
}

/// What an adapter provides (project-owned code).
pub trait Adapter {
    /// A serializable case: fixtures, operations, every random choice.
    type Input: Clone + Debug + 'static;
    /// The adapter's identity, including its version.
    fn name(&self) -> String;
    /// Valid cases, preferably valid by construction.
    fn strategy(&self) -> BoxedStrategy<Self::Input>;
    /// The case as text.
    fn encode(&self, input: &Self::Input) -> String;
    /// The case from its text.
    ///
    /// # Errors
    /// A message if the text is not a case.
    fn decode(&self, text: &str) -> Result<Self::Input, String>;
    /// Whether the case is valid; an invalid one is rejected, never a pass.
    fn valid(&self, _input: &Self::Input) -> bool {
        true
    }
    /// Materialize the case's fixtures; declared case data only.
    ///
    /// # Errors
    /// A message; the runner reads it as a broken case.
    fn setup(&self, _env: &Env, _input: &Self::Input) -> Result<(), String> {
        Ok(())
    }
    /// Run the scenario against `target` and read it through the oracle.
    /// `trace` receives the commands and observations.
    fn execute(
        &self,
        target: &Target,
        env: &Env,
        input: &Self::Input,
        limits: &Limits,
        trace: &mut Vec<String>,
    ) -> Case;
    /// Project cleanup, run before the environment is removed.
    ///
    /// # Errors
    /// A message; the runner reads it as a broken case.
    fn teardown(&self, _env: &Env) -> Result<(), String> {
        Ok(())
    }
}

/// The bindings of a result: target, adapter, environment, case.
#[must_use]
pub fn bindings<A: Adapter>(a: &A, t: &Target, s: &Settings, case_text: &str) -> Vec<Binding> {
    vec![
        Binding {
            key: KEY_TARGET,
            bytes: t.identity().into_bytes(),
        },
        Binding {
            key: KEY_ADAPTER,
            bytes: a.name().into_bytes(),
        },
        Binding {
            key: KEY_ENVIRONMENT,
            bytes: s.environment().into_bytes(),
        },
        Binding {
            key: KEY_CASE,
            bytes: case_text.as_bytes().to_vec(),
        },
    ]
}

/// Run one case in a fresh environment: prepare, execute, observe, clean up.
/// A failure to prepare or to clean up is a broken case; the environment is
/// removed on success and on failure.
pub fn run_one<A: Adapter>(
    a: &A,
    t: &Target,
    s: &Settings,
    input: &A::Input,
    trace: &mut Vec<String>,
) -> Case {
    if !a.valid(input) {
        return Case::Reject;
    }
    let env = match Env::create(&s.base) {
        Ok(env) => env,
        Err(e) => {
            trace.push(format!("environment: {e}"));
            return Case::Broken;
        }
    };
    let ran = match a.setup(&env, input) {
        Ok(()) => a.execute(t, &env, input, &s.limits, trace),
        Err(m) => {
            trace.push(format!("setup: {m}"));
            Case::Broken
        }
    };
    let torn = a.teardown(&env);
    if let Err(m) = &torn {
        trace.push(format!("teardown: {m}"));
    }
    let cleaned = env.cleanup();
    if let Err(e) = &cleaned {
        trace.push(format!("cleanup: {e}"));
    }
    if torn.is_err() || cleaned.is_err() {
        // Infrastructure already reported stays what it is; anything else
        // is no longer trustworthy.
        match ran {
            Case::Timeout | Case::ToolMissing => ran,
            Case::Pass | Case::Reject | Case::Fail(_) | Case::Broken => Case::Broken,
        }
    } else {
        ran
    }
}

/// The result of one control's campaign, or of one property.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Status {
    /// Passed (the badge is `tested`).
    Pass,
    /// The correct target failed the property.
    Fail,
    /// No negative control: nothing was claimed.
    Uncalibrated,
    /// A deadline was hit.
    Timeout,
    /// A tool was missing.
    ToolMissing,
    /// No case executed.
    Empty,
    /// Setup, cleanup, the record or the runner failed.
    Broken,
    /// Cases failed a property other than the one asked about.
    OtherProperty,
    /// The rejection budget was exhausted.
    Exhausted,
    /// A failure did not reproduce in a fresh environment.
    NotReproduced,
    /// A planted defect or no-op passed the property it must fail.
    ControlSurvived,
}

impl Status {
    /// The word in a result line.
    #[must_use]
    pub const fn label(self) -> &'static str {
        match self {
            Self::Pass => "pass",
            Self::Fail => "fail",
            Self::Uncalibrated => "uncalibrated",
            Self::Timeout => "timeout",
            Self::ToolMissing => "tool-missing",
            Self::Empty => "empty",
            Self::Broken => "broken",
            Self::OtherProperty => "other-property",
            Self::Exhausted => "exhausted",
            Self::NotReproduced => "not-reproduced",
            Self::ControlSurvived => "control-survived",
        }
    }
}

/// A reduced failing case.
#[derive(Debug, Clone)]
pub struct Reproducer<I> {
    /// The case.
    pub input: I,
    /// The case as text.
    pub text: String,
    /// The property it fails.
    pub property: usize,
    /// Commands and observations of its last execution.
    pub trace: Vec<String>,
    /// Shrink candidates tried.
    pub shrink_steps: usize,
    /// The step budget ran out before the traversal finished: a smaller
    /// reproducer than the one reported may exist.
    pub budget_exhausted: bool,
    /// Candidates dropped because they did not fail the same property.
    pub discarded: usize,
    /// The bindings it is about.
    pub bindings: Vec<Binding>,
}

/// What one campaign (one control) showed.
#[derive(Debug, Clone)]
pub struct Observed<I> {
    /// What the kernel's control sees: `seen`, adjusted only toward caution
    /// (an exhausted rejection budget and a non-reproducing failure never
    /// count as a pass or a named failure).
    pub seen: Seen,
    /// Why, in the runner's terms.
    pub status: Status,
    /// Executed cases.
    pub executed: usize,
    /// Rejected cases.
    pub rejected: usize,
    /// The recorded reproducer; only when `campaign::keep` kept the final
    /// re-execution.
    pub reproducer: Option<Reproducer<I>>,
}

fn rng(seed: u64) -> TestRng {
    let mut bytes = [0_u8; 32];
    for (i, b) in bytes.iter_mut().enumerate() {
        let shift = u32::try_from(i % 8).unwrap_or(0).saturating_mul(8);
        *b = u8::try_from((seed >> shift) & 0xff).unwrap_or(0);
    }
    TestRng::from_seed(RngAlgorithm::ChaCha, &bytes)
}

fn fold_status(
    cases: &[Case],
    property: usize,
    exhausted: bool,
    not_reproduced: bool,
) -> (Seen, Status) {
    let broken = cases.iter().any(|c| matches!(c, Case::Broken));
    match campaign::seen(cases, property) {
        Seen::Pass | Seen::Empty if exhausted => (Seen::Empty, Status::Exhausted),
        Seen::Pass => (Seen::Pass, Status::Pass),
        Seen::Empty => (Seen::Empty, Status::Empty),
        Seen::FailNamed if not_reproduced => (Seen::FailOther, Status::NotReproduced),
        Seen::FailNamed => (Seen::FailNamed, Status::Fail),
        Seen::FailOther if broken => (Seen::FailOther, Status::Broken),
        Seen::FailOther => (Seen::FailOther, Status::OtherProperty),
        Seen::Timeout => (Seen::Timeout, Status::Timeout),
        Seen::ToolMissing => (Seen::ToolMissing, Status::ToolMissing),
        Seen::NotRun => (Seen::NotRun, Status::Broken),
    }
}

/// Shrink the failing `tree`, asking `campaign::keep` about each candidate.
fn shrink<A: Adapter>(
    a: &A,
    t: &Target,
    s: &Settings,
    property: usize,
    tree: &mut impl ValueTree<Value = A::Input>,
    cases: &mut Vec<Case>,
) -> (A::Input, usize, usize, bool) {
    let mut best = tree.current();
    let (mut steps, mut discarded) = (0_usize, 0_usize);
    let budget = usize::try_from(s.shrink_steps).unwrap_or(usize::MAX);
    let mut more = tree.simplify();
    while more {
        if steps >= budget {
            return (best, steps, discarded, true);
        }
        steps = steps.saturating_add(1);
        let candidate = tree.current();
        let mut trace = Vec::new();
        let c = run_one(a, t, s, &candidate, &mut trace);
        match campaign::keep(property, c) {
            Shrink::Keep => {
                best = candidate;
                more = tree.simplify();
            }
            Shrink::Discard => {
                discarded = discarded.saturating_add(1);
                more = tree.complicate();
            }
            Shrink::Abort => {
                cases.push(c);
                return (best, steps, discarded, false);
            }
        }
    }
    (best, steps, discarded, false)
}

/// Run a campaign of `s.cases` generated cases of `a` against `t`, asking
/// what it showed about `property`.
pub fn run_campaign<A: Adapter>(
    a: &A,
    t: &Target,
    property: usize,
    s: &Settings,
) -> Observed<A::Input> {
    let mut runner = TestRunner::new_with_rng(
        Config {
            failure_persistence: None,
            ..Config::default()
        },
        rng(s.seed),
    );
    let strategy = a.strategy();
    let mut cases: Vec<Case> = Vec::new();
    let (mut executed, mut rejected) = (0_usize, 0_usize);
    let mut exhausted = false;
    let mut not_reproduced = false;
    let mut reproducer = None;
    let wanted = usize::try_from(s.cases).unwrap_or(usize::MAX);
    let tolerated = usize::try_from(s.max_rejects).unwrap_or(usize::MAX);
    while executed < wanted {
        let Ok(mut tree) = strategy.new_tree(&mut runner) else {
            cases.push(Case::Broken);
            break;
        };
        let input = tree.current();
        let mut trace = Vec::new();
        let c = run_one(a, t, s, &input, &mut trace);
        cases.push(c);
        match c {
            Case::Reject => {
                rejected = rejected.saturating_add(1);
                if rejected > tolerated {
                    exhausted = true;
                    break;
                }
            }
            Case::Pass => executed = executed.saturating_add(1),
            Case::Fail(q) if q == property => {
                executed = executed.saturating_add(1);
                let (best, steps, discarded, budget_exhausted) =
                    shrink(a, t, s, property, &mut tree, &mut cases);
                // Another fresh environment before anything is recorded.
                let mut last = Vec::new();
                let again = run_one(a, t, s, &best, &mut last);
                match campaign::keep(property, again) {
                    Shrink::Keep => {
                        let text = a.encode(&best);
                        let bound = bindings(a, t, s, &text);
                        reproducer = Some(Reproducer {
                            input: best,
                            text,
                            property,
                            trace: last,
                            shrink_steps: steps,
                            budget_exhausted,
                            discarded,
                            bindings: bound,
                        });
                    }
                    Shrink::Discard => not_reproduced = true,
                    Shrink::Abort => cases.push(again),
                }
                break;
            }
            Case::Fail(_) | Case::Timeout | Case::ToolMissing | Case::Broken => {
                executed = executed.saturating_add(1);
                break;
            }
        }
    }
    let (seen, status) = fold_status(&cases, property, exhausted, not_reproduced);
    Observed {
        seen,
        status,
        executed,
        rejected,
        reproducer,
    }
}

/// A required control: one target, and what the property must show on it.
#[derive(Debug, Clone)]
pub struct ControlSpec {
    /// Interned identifier.
    pub id: usize,
    /// A name for reports.
    pub name: String,
    /// The target the control runs against.
    pub target: Target,
    /// `Pass` for the correct target; `Fail` for a planted defect or no-op.
    pub expect: Expect,
}

/// One control's report.
#[derive(Debug, Clone)]
pub struct ControlReport<I> {
    /// The control.
    pub id: usize,
    /// Its name.
    pub name: String,
    /// What it must show.
    pub expect: Expect,
    /// What it showed.
    pub observed: Observed<I>,
}

/// What one property's required set showed.
#[derive(Debug, Clone)]
pub struct PropertyReport<I> {
    /// The property.
    pub property: usize,
    /// Its name.
    pub name: String,
    /// The verdict.
    pub status: Status,
    /// What may be said: `Tested` on a pass, nothing otherwise.
    pub badge: Option<Badge>,
    /// Each control that ran (none if uncalibrated).
    pub controls: Vec<ControlReport<I>>,
}

impl<I> PropertyReport<I> {
    /// The reduced reproducer of the correct target's failure, if recorded.
    #[must_use]
    pub fn reproducer(&self) -> Option<&Reproducer<I>> {
        self.controls
            .iter()
            .find(|c| matches!(c.expect, Expect::Pass))
            .and_then(|c| c.observed.reproducer.as_ref())
    }

    /// One result line: `pass tested`, `fail <property>: <case>`,
    /// `uncalibrated`, or the infrastructure result that prevented a verdict.
    #[must_use]
    pub fn line(&self) -> String {
        match (self.status, self.reproducer()) {
            (Status::Pass, _) => format!("{}: pass {}", self.name, badge_word(self.badge)),
            (Status::Fail, Some(r)) => format!(
                "{}: fail {}: {}",
                self.name,
                self.name,
                r.text.replace('\n', "; ")
            ),
            (status, _) => format!("{}: {}", self.name, status.label()),
        }
    }
}

fn badge_word(b: Option<Badge>) -> &'static str {
    match b {
        Some(Badge::Tested) => "tested",
        Some(_) | None => "unclaimed",
    }
}

/// Decide a property over its required controls: not calibrated is
/// `uncalibrated` (nothing is run), otherwise every control runs and the
/// set is admitted by the kernel.
pub fn evaluate<A: Adapter>(
    a: &A,
    property: usize,
    name: &str,
    controls: &[ControlSpec],
    s: &Settings,
) -> PropertyReport<A::Input> {
    let required: Vec<Control> = controls
        .iter()
        .map(|c| Control {
            id: c.id,
            expect: c.expect,
        })
        .collect();
    let report = |status, badge, controls| PropertyReport {
        property,
        name: name.to_string(),
        status,
        badge,
        controls,
    };
    if !campaign::calibrated(&required) {
        return report(Status::Uncalibrated, None, Vec::new());
    }
    let ran: Vec<ControlReport<A::Input>> = controls
        .iter()
        .map(|c| ControlReport {
            id: c.id,
            name: c.name.clone(),
            expect: c.expect,
            observed: run_campaign(a, &c.target, property, s),
        })
        .collect();
    let observations: Vec<Observation> = ran
        .iter()
        .map(|c| Observation {
            id: c.id,
            seen: c.observed.seen,
        })
        .collect();
    if control::admit(&required, &observations) {
        // The result is about the inputs it was just run on.
        let now: Vec<Binding> = controls
            .iter()
            .take(1)
            .flat_map(|c| bindings(a, &c.target, s, ""))
            .collect();
        let fresh = binding::fresh(&now, &now);
        let b = badge::badge(true, fresh, Method::Test, Relation::Extracted, false);
        return report(Status::Pass, Some(b), ran);
    }
    let status = ran
        .iter()
        .find(|c| !control::control_ok(c.expect, c.observed.seen))
        .map_or(Status::Broken, |c| match (c.expect, c.observed.seen) {
            (Expect::Fail, Seen::Pass) => Status::ControlSurvived,
            _ => c.observed.status,
        });
    report(status, None, ran)
}

/// A hex rendering of a binding's bytes, for records.
#[must_use]
pub fn binding_hex(b: &Binding) -> String {
    format!("{} {}", b.key, hex(&b.bytes))
}
