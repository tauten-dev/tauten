//! Pure state-machine trait and world-logged driver conformance harness (`#219`).
//!
//! Unlike `tauten::machine::replay` in v0.x (where a lying driver could invent
//! events and copy commands from `step` without ever executing them — `#133`),
//! [`ConformanceHarness`] checks the **world's** observed command log against
//! the pure [`Machine::step`] trace so omitted, reordered, or forged commands
//! fail immediately.

use std::fmt::Debug;

/// Pure deterministic state machine (directly extractable to Lean 4 via
/// `tauten-v2 emit-lean` or Charon/Aeneas, and compatible with `TautenMachine`).
pub trait Machine {
    type State: Clone + PartialEq + Debug;
    type Event: Clone + Debug;
    type Command: Clone + PartialEq + Debug;

    /// Pure transition function: `(state, event) -> (next_state, commands)`.
    fn step(state: &Self::State, event: Self::Event) -> (Self::State, Vec<Self::Command>);

    /// State invariant that must hold after every reachable transition.
    fn invariant(_state: &Self::State) -> bool {
        true
    }
}

/// Real or fake I/O driver executing a [`Machine`]'s commands against a world
/// that keeps an independent audit log of commands actually executed.
pub trait WorldDriver<M: Machine> {
    /// Current state as tracked by the implementation under test.
    fn state(&self) -> M::State;

    /// Handle an incoming event in the real implementation (which should run
    /// `M::step` and execute the resulting commands against the world).
    fn handle(&mut self, event: M::Event) -> Result<(), String>;

    /// Commands actually observed by the **world** (never self-reported by the
    /// driver!) during the last `handle` call.
    fn drain_world_log(&mut self) -> Vec<M::Command>;
}

/// Concrete conformance failure describing the exact step and discrepancy.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ConformanceError<S, C> {
    InitialInvariantFailed(S),
    DriverError {
        step: usize,
        message: String,
    },
    InvariantViolated {
        step: usize,
        state: S,
    },
    StateMismatch {
        step: usize,
        model: S,
        driver: S,
    },
    CommandLogMismatch {
        step: usize,
        expected: Vec<C>,
        observed_in_world: Vec<C>,
    },
}

/// Run a sequence of events against both the pure [`Machine`] model and a
/// [`WorldDriver`], verifying state equality, invariants, and world-observed
/// command logs at every step (`#219`, `#133`).
pub fn verify_driver_conformance<M: Machine, D: WorldDriver<M>>(
    initial: M::State,
    driver: &mut D,
    events: &[M::Event],
) -> Result<M::State, ConformanceError<M::State, M::Command>> {
    if !M::invariant(&initial) {
        return Err(ConformanceError::InitialInvariantFailed(initial));
    }
    let mut model_state = initial;
    for (step, ev) in events.iter().enumerate() {
        let (expected_next, expected_cmds) = M::step(&model_state, ev.clone());
        if !M::invariant(&expected_next) {
            return Err(ConformanceError::InvariantViolated {
                step,
                state: expected_next,
            });
        }
        if let Err(message) = driver.handle(ev.clone()) {
            return Err(ConformanceError::DriverError { step, message });
        }
        let observed = driver.drain_world_log();
        if observed != expected_cmds {
            return Err(ConformanceError::CommandLogMismatch {
                step,
                expected: expected_cmds,
                observed_in_world: observed,
            });
        }
        let driver_state = driver.state();
        if driver_state != expected_next {
            return Err(ConformanceError::StateMismatch {
                step,
                model: expected_next,
                driver: driver_state,
            });
        }
        model_state = expected_next;
    }
    Ok(model_state)
}

/// Trait implemented automatically by `#[derive(tauten::Conform)]` on any
/// `Machine` marker type, exposing one-line invariant and driver conformance
/// checks.
pub trait Conform: Machine + Sized {
    fn verify_conformance<D: WorldDriver<Self>>(
        initial: Self::State,
        driver: &mut D,
        events: &[Self::Event],
    ) -> Result<Self::State, ConformanceError<Self::State, Self::Command>> {
        verify_driver_conformance::<Self, D>(initial, driver, events)
    }

    fn verify_invariants(
        initial: Self::State,
        events: &[Self::Event],
    ) -> Result<Self::State, ConformanceError<Self::State, Self::Command>> {
        if !Self::invariant(&initial) {
            return Err(ConformanceError::InitialInvariantFailed(initial));
        }
        let mut st = initial;
        for (step, ev) in events.iter().enumerate() {
            let (next, _cmds) = Self::step(&st, ev.clone());
            if !Self::invariant(&next) {
                return Err(ConformanceError::InvariantViolated { step, state: next });
            }
            st = next;
        }
        Ok(st)
    }
}
