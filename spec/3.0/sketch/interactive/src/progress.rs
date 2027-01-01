//! Progress of a program that waits. The draft wanted every quiet run to end with no process; a program that waits for a
//! key never does (the control). In its place, for each event a goal, and three claims that keep the goals honest: an
//! event ends the program from every rest; no goal is met by a program that takes the event and waits again; and a wait
//! names its events, which its type sees to.
use sketch_proposed::testing::Memory;
use tauten::design::{explore::{Rest, explore}, *};

/// What a quiet run that begins at a rest with this event has to reach.
pub type Goal<S> = fn(before: &S, event: &RawEvent, after: &S) -> bool;

/// The start, then every rest within `depth` events: no run is too long, and each reaches its goal; `quit` ends the
/// program with the terminal as it was. Says what fails first.
pub fn progress<K: Kernel>(inv: &Invocation, world: &Memory, events: &[RawEvent], quit: &[RawEvent], goal: Goal<K::State>, depth: usize) -> Result<usize, String> {
    let mut first = None;
    let all: Vec<RawEvent> = events.iter().chain(quit).cloned().collect();
    let rests = explore::<K, _>(inv, world, &all, 12, depth, |run| {
        let wrong = match (run.event, run.rest) {
            (_, Rest::TooLong | Rest::Broken) => Some("does not come to rest"),
            (_, Rest::Waiting(wait)) if wait.deadline().is_none() && !quit.iter().all(|q| wait.takes(q)) => Some("waits and does not hear a quit event"),
            (Some(e), Rest::Waiting(_)) if quit.contains(e) => Some("does not end the program"),
            (Some(e), Rest::Off(_)) if quit.contains(e) && run.world.raw => Some("leaves the terminal raw"),
            (Some(e), Rest::Waiting(_)) if !goal(run.before, e, run.after) => Some("does not reach its goal"),
            _ => None,
        };
        if let Some(wrong) = wrong { first.get_or_insert(format!("{:?} {wrong}", run.event)); }
    });
    let rests = rests.map_err(|status| format!("ended at its start with {}", status.number()))?;
    first.map_or(Ok(rests), Err)
}

/// The goal is not free: for every kind of event there is a committed rest at which doing nothing misses it.
pub fn free<S: Data>(goal: Goal<S>, events: &[RawEvent], rests: &[S]) -> Vec<RawEvent> {
    events.iter().filter(|e| rests.iter().all(|s| goal(s, e, s))).cloned().collect()
}

/// Ends at once when told to, and does nothing else: it never enters the terminal, draws, or answers a key.
pub struct Deaf;
impl Kernel for Deaf {
    type State = ();
    type Command = ();
    type Event = RawEvent;
    type Pass = Never;
    const ROOTS: &'static [Root] = &[];
    fn start(_: &Invocation) -> Start<()> { Start::Run { command: (), plan: Plan::default() } }
    fn owes(_: &Self::Command) -> Owes { Owes::Nothing { because: "a control" } }
    fn decode(raw: RawEvent) -> Option<RawEvent> { Some(raw) }
    fn init(_: &mut Issuer) {}
    fn step((): (), input: Input<(), RawEvent>) -> ((), Action<Never>) {
        ((), if input == Input::Event(RawEvent::Key(Key::Escape)) { Action::Exit(Exit::Done) } else { Action::Wait(Wait::for_user(&[])) })
    }
}
/// Starts a child and waits for its end. The type of a wait makes it name a deadline, and so it ends without one.
pub struct WaitsForChild;
impl Kernel for WaitsForChild {
    type State = ();
    type Command = ();
    type Event = RawEvent;
    type Pass = Never;
    const ROOTS: &'static [Root] = &[Root::Program { slot: Slot("shell"), name: "sh" }];
    fn start(_: &Invocation) -> Start<()> { Start::Run { command: (), plan: Plan(vec![Open::root(0)]) } }
    fn owes(_: &Self::Command) -> Owes { Owes::Nothing { because: "a control" } }
    fn decode(raw: RawEvent) -> Option<RawEvent> { Some(raw) }
    fn init(_: &mut Issuer) {}
    fn step((): (), input: Input<(), RawEvent>) -> ((), Action<Never>) {
        ((), match input {
            Input::Start { .. } => Action::Do(Request::Spawn { program: Slot("shell"), args: vec![] }),
            Input::Answer(Answer::Started(_)) => Action::Wait(Wait::until(Ticks(60), &[Kind::ChildEnded])),
            Input::Event(RawEvent::ChildEnded { .. }) => Action::Exit(Exit::Done),
            _ => Action::Exit(Exit::Failed(Failure::ERROR)),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::{Phase, Pick, State};

    fn events() -> Vec<RawEvent> {
        vec![RawEvent::Key(Key::Char('x')), RawEvent::Key(Key::Enter), RawEvent::Key(Key::Up), RawEvent::Tick, RawEvent::Resized(Size { columns: 20, rows: 5 }),
            RawEvent::ChildEnded { child: Child(1), ended: Ended { code: Some(0), out: vec![] } }]
    }
    const QUIT: [RawEvent; 2] = [RawEvent::Key(Key::Escape), RawEvent::Signalled(Signal::Terminate)];
    fn inv() -> Invocation { Invocation { args: vec![], vars: [("HOME", "/h".to_string())].into() } }
    fn world() -> Memory { Memory::with(&["/h"], &[("/h/.pick_history", "ls\n")]) }

    fn goal(before: &State, event: &RawEvent, after: &State) -> bool {
        match event {
            RawEvent::Key(Key::Char(c)) => before.child.is_some() || after.typed == format!("{}{c}", before.typed),
            RawEvent::Key(Key::Enter) => before.child.is_some() || before.typed.is_empty() || (after.typed.is_empty() && after.history.len() == before.history.len() + 1),
            RawEvent::Key(Key::Up) => after.row == (before.row + 1).min(before.history.len()),
            RawEvent::Tick => after.seconds == before.seconds + 1,
            RawEvent::Resized(size) => after.size == *size,
            RawEvent::ChildEnded { .. } => after.child.is_none(),
            _ => true,
        }
    }
    fn rest(typed: &str, child: Option<Child>) -> State {
        State { phase: Phase::Waiting, size: Size { columns: 80, rows: 24 }, history: vec![crate::kernel::Line::try_new("ls".into()).unwrap()], typed: typed.into(), row: 0, child, seconds: 0 }
    }

    /// I-03, the control: to end with no process is no claim for this program.
    #[test]
    fn a_kernel_that_waits_for_a_key_never_has_the_pages_progress() {
        let mut ends = vec![];
        for within in [12, 1000] { explore::<Pick, _>(&inv(), &world(), &[], within, 0, |run| ends.push(matches!(run.rest, Rest::Off(_)))).unwrap(); }
        assert_eq!(ends, [false, false]);
    }
    #[test]
    fn the_program_has_progress_and_its_goals_are_not_free() {
        assert!(progress::<Pick>(&inv(), &world(), &events(), &QUIT, goal, 4).unwrap() > 20);
        assert_eq!(free(goal, &events(), &[rest("w", None), rest("", Some(Child(1)))]), []);
    }
    /// The control of the draft's second mode: waiting is a rest, so a program that only waits passed. It has no goal
    /// that it meets and that is not free.
    #[test]
    fn a_program_that_does_nothing_is_red() {
        let nothing: Goal<()> = |_, _, _| true;
        assert_eq!(progress::<Deaf>(&inv(), &world(), &events(), &QUIT[..1], nothing, 4), Ok(1), "the draft's mode accepts it");
        assert_eq!(free(nothing, &events(), &[()]), events(), "and its goals say nothing");
        let something: Goal<()> = |_, _, _| false;
        assert!(progress::<Deaf>(&inv(), &world(), &events(), &QUIT[..1], something, 4).is_err());
    }
    /// The control: a batch program that hangs on its child passed when it called itself reactive.
    #[test]
    fn a_program_that_waits_for_its_child_ends_without_it() {
        let mut w = world();
        assert_eq!(drive::<WaitsForChild>(&inv(), &mut w).number(), 2);
    }
    /// I-06. The signal that cannot be caught is no event, so a terminal in raw mode stays so, at every kill after the
    /// first request of the run: no kernel can keep "no process, so the terminal is as it was".
    #[test]
    fn after_a_kill_the_terminal_stays_raw() {
        let raw_at_kill = |at: usize| {
            let mut w = Memory { killed_at: Some(at), ..world() };
            let ended = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| drive::<Pick>(&inv(), &mut w)));
            assert!(ended.is_err());
            w.raw
        };
        // Random bytes, three roots, raw mode; then history, ticks, drawing.
        assert_eq!([4, 5, 6, 7].map(raw_at_kill), [false, true, true, true]);
    }
}
