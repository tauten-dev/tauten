//! Tests for `#[derive(Conform)]`, world-logged driver conformance (`#219`),
//! and type-derived property test helpers (`#203`).

use tauten::machine::{Conform, ConformanceError, Machine, WorldDriver};
use tauten::testing::{check_contract_law, check_machine_invariants, sample_refined_u64};
use tauten::{Conform as DeriveConform, refined};

#[refined(value >= 1 && value <= 10)]
struct SmallCount(u64);

#[derive(DeriveConform)]
struct CounterMachine;

#[derive(Debug, Clone, PartialEq, Eq)]
struct CounterState {
    count: u32,
    cap: u32,
}

#[derive(Debug, Clone)]
enum CounterEvent {
    Inc,
    Dec,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum CounterCmd {
    Persist(u32),
}

impl Machine for CounterMachine {
    type State = CounterState;
    type Event = CounterEvent;
    type Command = CounterCmd;

    fn step(state: &Self::State, event: Self::Event) -> (Self::State, Vec<Self::Command>) {
        let next_count = match event {
            CounterEvent::Inc => (state.count + 1).min(state.cap),
            CounterEvent::Dec => state.count.saturating_sub(1),
        };
        let cmds = if next_count != state.count {
            vec![CounterCmd::Persist(next_count)]
        } else {
            vec![]
        };
        (
            CounterState {
                count: next_count,
                cap: state.cap,
            },
            cmds,
        )
    }

    fn invariant(state: &Self::State) -> bool {
        state.count <= state.cap
    }
}

struct HonestDriver {
    state: CounterState,
    world_log: Vec<CounterCmd>,
}

impl WorldDriver<CounterMachine> for HonestDriver {
    fn state(&self) -> CounterState {
        self.state.clone()
    }

    fn handle(&mut self, event: CounterEvent) -> Result<(), String> {
        let (next, cmds) = CounterMachine::step(&self.state, event);
        for c in cmds {
            self.world_log.push(c);
        }
        self.state = next;
        Ok(())
    }

    fn drain_world_log(&mut self) -> Vec<CounterCmd> {
        std::mem::take(&mut self.world_log)
    }
}

/// Lying driver (#133 / #219): updates internal state but skips executing the
/// `Persist` command in the world!
struct LyingDriver {
    state: CounterState,
    world_log: Vec<CounterCmd>,
}

impl WorldDriver<CounterMachine> for LyingDriver {
    fn state(&self) -> CounterState {
        self.state.clone()
    }

    fn handle(&mut self, event: CounterEvent) -> Result<(), String> {
        let (next, _ignored_cmds) = CounterMachine::step(&self.state, event);
        self.state = next;
        Ok(())
    }

    fn drain_world_log(&mut self) -> Vec<CounterCmd> {
        std::mem::take(&mut self.world_log)
    }
}

#[test]
fn derive_conform_passes_honest_driver_and_catches_lying_driver() {
    let init = CounterState { count: 0, cap: 2 };
    let events = vec![
        CounterEvent::Inc,
        CounterEvent::Inc,
        CounterEvent::Inc,
        CounterEvent::Dec,
    ];

    let mut honest = HonestDriver {
        state: init.clone(),
        world_log: Vec::new(),
    };
    let final_st = CounterMachine::verify_conformance(init.clone(), &mut honest, &events).unwrap();
    assert_eq!(final_st.count, 1);

    let mut lying = LyingDriver {
        state: init.clone(),
        world_log: Vec::new(),
    };
    let err = CounterMachine::verify_conformance(init, &mut lying, &events).unwrap_err();
    assert_eq!(
        err,
        ConformanceError::CommandLogMismatch {
            step: 0,
            expected: vec![CounterCmd::Persist(1)],
            observed_in_world: vec![],
        }
    );
}

#[test]
fn type_derived_test_helpers_sample_refined_and_check_laws() {
    let samples = sample_refined_u64(0, 20, 16, 42, SmallCount::try_new);
    assert!(samples.len() >= 4);
    assert!(samples.iter().all(|s| (1..=10).contains(&s.get())));

    // Contract law passes on valid implementation.
    let checked = check_contract_law(
        7,
        64,
        |rng| (rng.range_u64(0, 100), rng.range_u64(0, 100)),
        |(a, b)| *a > 0 && *b > 0,
        |(a, b)| a + b,
        |(a, _), out| *out > *a,
    )
    .unwrap();
    assert!(checked > 10);

    // Machine invariant explorer runs 20 seeded traces cleanly.
    let steps = check_machine_invariants::<CounterMachine>(
        99,
        20,
        15,
        || CounterState { count: 0, cap: 3 },
        |rng, _| {
            if rng.range_usize(2) == 0 {
                CounterEvent::Inc
            } else {
                CounterEvent::Dec
            }
        },
    )
    .unwrap();
    assert_eq!(steps, 300);
}
