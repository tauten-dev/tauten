//! The page's quiet progress (w05:129): every quiet run from a start ends within N transitions with no process, in
//! the goal. Variant 3: a quiet run may also end waiting for an input, each event is followed by a quiet run that
//! ends so within N, and a stated quit event leads to the end of the process.
use sketch_proposed::{mem::Mem, *};
use std::collections::{HashSet, VecDeque};
use std::hash::Hash;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Ended { Off { raw: bool }, Waiting, TooLong }

/// Runs one input to where the kernel rests. Answers come from the memory world.
pub fn quiet<P: Product>(state: &P::State, input: Input<P::Command>, world: &mut Mem, within: usize) -> (P::State, Ended) {
    let (mut state, mut input) = (state.clone(), input);
    for _ in 0..within {
        let (next, action) = P::step(&state, input);
        state = next;
        match action {
            Action::Do(r) => input = Input::Answer(world.perform(r)),
            Action::Wait => return (state, Ended::Waiting),
            Action::Exit(_) => return (state, Ended::Off { raw: world.raw }),
        }
    }
    (state, Ended::TooLong)
}

/// The page's claim, from the one starting world.
pub fn as_the_page_has_it<P: Product>(command: P::Command, within: usize) -> bool {
    matches!(quiet::<P>(&P::init(), Input::Start(command), &mut Mem::default(), within).1, Ended::Off { .. })
}

pub fn events() -> Vec<Event> {
    vec![Event::Key(Key::Char('x')), Event::Key(Key::Enter), Event::Key(Key::Up), Event::Tick, Event::Resized(Size { columns: 20, rows: 5 }),
        Event::ChildEnded { child: Child(1), code: Some(0) }]
}
/// Variant 3, to `depth` events. Returns what fails first.
pub fn reactive<P: Product<State: Eq + Hash>>(command: P::Command, quit: &[Event], within: usize, depth: usize) -> Result<usize, String> {
    let mut world = Mem::default();
    let (start, ended) = quiet::<P>(&P::init(), Input::Start(command), &mut world, within);
    if ended == Ended::TooLong { return Err("start does not come to rest".into()) }
    if let Ended::Off { .. } = ended { return Ok(1) }
    let mut seen = HashSet::from([start.clone()]);
    let mut queue = VecDeque::from([(start, 0)]);
    while let Some((s, d)) = queue.pop_front() {
        for q in quit {
            let mut w = Mem { raw: world.raw, ..Mem::default() };
            match quiet::<P>(&s, Input::Event(q.clone()), &mut w, within).1 {
                Ended::Off { raw: false } => {}
                e => return Err(format!("{q:?} after {d} events: {e:?}")),
            }
        }
        if d == depth { continue }
        for e in events() {
            let (n, ended) = quiet::<P>(&s, Input::Event(e.clone()), &mut Mem { raw: world.raw, ..Mem::default() }, within);
            match ended {
                Ended::TooLong => return Err(format!("{e:?} after {d} events does not come to rest")),
                Ended::Waiting => if seen.insert(n.clone()) { queue.push_back((n, d + 1)) },
                Ended::Off { .. } => {}
            }
        }
    }
    Ok(seen.len())
}

/// Ends at once when told to, and does nothing else: it never enters the terminal, draws, or answers a key.
pub struct Deaf;
impl Product for Deaf {
    type State = bool;
    type Command = ();
    fn configure(_: &RawArgs, _: &RawEnv) -> Result<Plan<()>, Early> { Ok(Plan { command: (), grants: Grants(vec![]) }) }
    fn init() -> bool { false }
    fn step(s: &bool, input: Input<()>) -> (bool, Action) {
        (*s, if input == Input::Event(Event::Key(Key::Escape)) { Action::Exit(Status(0)) } else { Action::Wait })
    }
}
/// Waits for a child to end before it goes on. Nobody moves in a quiet world, so nobody ends the child.
pub struct WaitsForChild;
impl Product for WaitsForChild {
    type State = bool;
    type Command = ();
    fn configure(_: &RawArgs, _: &RawEnv) -> Result<Plan<()>, Early> { Ok(Plan { command: (), grants: Grants(vec![]) }) }
    fn init() -> bool { false }
    fn step(_: &bool, input: Input<()>) -> (bool, Action) {
        match input {
            Input::Start(()) => (true, Action::Do(Request::Spawn { program: Slot("shell"), args: Args(vec![]) })),
            Input::Event(Event::ChildEnded { .. }) => (false, Action::Exit(Status(0))),
            _ => (true, Action::Wait),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::{Command, Pick};
    const QUIT: [Event; 2] = [Event::Key(Key::Escape), Event::Signalled(Signal::Terminate)];

    /// I-03.
    #[test]
    fn a_kernel_that_waits_for_a_key_never_has_the_pages_progress() {
        for within in [12, 1000] { assert!(!as_the_page_has_it::<Pick>(Command::Open, within)); }
    }
    #[test]
    fn the_reactive_mode_accepts_it() { assert!(reactive::<Pick>(Command::Open, &QUIT, 12, 4).unwrap() > 1); }
    /// What the reactive mode costs: waiting is an end, so a program that only waits has progress.
    #[test]
    fn the_reactive_mode_accepts_a_program_that_does_nothing() {
        assert_eq!(reactive::<Deaf>((), &QUIT[..1], 12, 4), Ok(1));
        assert!(!as_the_page_has_it::<Deaf>((), 12));
    }
    /// A batch program that hangs on its child is red in the batch mode, and green if it may call itself reactive.
    #[test]
    fn the_mode_is_a_way_out_for_a_batch_program_that_hangs() {
        assert!(!as_the_page_has_it::<WaitsForChild>((), 12));
        assert_eq!(reactive::<WaitsForChild>((), &[], 12, 4), Ok(1));
        assert!(reactive::<WaitsForChild>((), &QUIT[..1], 12, 4).is_err());
    }
    /// I-06. The rule (kill) has no input for the kernel, so a terminal in raw mode stays so, at every kill after the
    /// first request: no kernel can keep "no process, so the terminal is as it was".
    #[test]
    fn after_a_kill_the_terminal_stays_raw() {
        let mut world = Mem::default();
        let (mut s, mut input, mut raw_at_kill) = (Pick::init(), Input::Start(Command::Open), vec![]);
        loop {
            let (n, action) = Pick::step(&s, input);
            s = n;
            let Action::Do(r) = action else { break };
            input = Input::Answer(world.perform(r));
            raw_at_kill.push(world.raw);
        }
        assert_eq!(raw_at_kill, [true, true, true, true]);
    }
}
