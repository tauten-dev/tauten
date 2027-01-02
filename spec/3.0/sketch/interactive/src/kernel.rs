//! The program against `tauten::design`.
use tauten::{design::*, text};

pub const HOME: Slot = Slot("home");
pub const SHELL: Slot = Slot("shell");

#[derive(Debug, PartialEq, Eq, Hash, Data)]
pub struct Show;

/// One line of a history.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Data)]
#[tauten::refined(|l: &String| !l.is_empty() && !l.contains('\n'))]
pub struct Line(String);

/// What the program hears. The loop gives raw events, and `decode` turns them into these.
#[derive(Debug, PartialEq, Eq, Hash, Data)]
pub enum Event { Quit, Told(Signal), Typed(char), Enter, Up, Down, Resized(Size), Second, ChildEnded }

#[derive(Debug, PartialEq, Eq, Hash, Data)]
pub enum Phase { Off, Entering, Loading, Ticking, Drawing, Waiting, Saving(Line), Starting, Stopping, Leaving(Exit<Never>) }
#[derive(Debug, PartialEq, Eq, Hash, Data)]
pub struct State { pub phase: Phase, pub size: Size, pub history: Vec<Line>, pub typed: String, pub row: usize, pub child: Option<Child>, pub seconds: u32 }
type Next = (State, Action<Never>);

pub struct Pick;
impl Kernel for Pick {
    type State = State;
    type Command = Show;
    type Event = Event;
    type Pass = Never;
    const VARIABLES: &'static [&'static str] = &["HOME"];
    const ROOTS: &'static [Root] = &[
        Root::Terminal,
        Root::Dir { slot: HOME, from: From::Variable("HOME"), rights: Rights::Write },
        Root::Program { slot: SHELL, name: "sh" },
    ];
    fn start(inv: &Invocation) -> Start<Show> {
        if inv.args.iter().any(|a| a == "--help") { return Start::End(End::Told("usage: pick\n".into())) }
        if !inv.args.is_empty() { return Start::End(End::Usage("usage: pick\n".into())) }
        if !inv.vars.contains_key("HOME") { return Start::End(End::Usage("HOME is not set\n".into())) }
        Start::Run { command: Show, plan: Plan(vec![Open::root(0), Open::root(1), Open::root(2)]) }
    }
    fn owes(_: &Show) -> Owes { Owes::Nothing { because: "it shows a list and starts what its user picks" } }
    fn decode(raw: RawEvent) -> Option<Event> {
        Some(match raw {
            RawEvent::Key(Key::Escape) => Event::Quit,
            RawEvent::Key(Key::Char(c)) => Event::Typed(c),
            RawEvent::Key(Key::Enter) => Event::Enter,
            RawEvent::Key(Key::Up) => Event::Up,
            RawEvent::Key(Key::Down) => Event::Down,
            RawEvent::Resized(size) => Event::Resized(size),
            RawEvent::Tick => Event::Second,
            RawEvent::Signalled(signal) => Event::Told(signal),
            RawEvent::ChildEnded { .. } => Event::ChildEnded,
            RawEvent::Deadline => return None,
        })
    }
    fn init(_: &mut Issuer) -> State {
        State { phase: Phase::Off, size: Size { columns: 80, rows: 24 }, history: vec![], typed: String::new(), row: 0, child: None, seconds: 0 }
    }
    fn step(mut s: State, input: Input<Show, Event>) -> Next {
        let phase = std::mem::replace(&mut s.phase, Phase::Off);
        match (phase, input) {
            (Phase::Off, Input::Start { command: Show, .. }) => go(s, Phase::Entering, Request::EnterRaw),
            (Phase::Off, Input::Unopened { slot, error }) => {
                go(s, Phase::Leaving(Exit::Failed(Failure::ERROR)), Request::Print { to: Stream::Err, text: format!("{}: cannot be opened, {error:?}\n", slot.0) })
            }
            (Phase::Entering, Input::Answer(Answer::Raw(size))) => {
                s.size = size;
                go(s, Phase::Loading, Request::Read { dir: HOME, path: history() })
            }
            (Phase::Entering, _) => (s, Action::Exit(Exit::Failed(Failure::ERROR))),
            (Phase::Loading, Input::Answer(answer)) => {
                // No history yet is ordinary.
                if let Answer::Bytes(b) = answer { s.history = String::from_utf8_lossy(&b).lines().filter_map(|l| Line::try_new(l.into()).ok()).collect(); }
                go(s, Phase::Ticking, Request::TickEvery(Ticks(1)))
            }
            (Phase::Ticking | Phase::Stopping, Input::Answer(_)) => draw(s),
            (Phase::Starting, Input::Answer(answer)) => { s.child = if let Answer::Started(c) = answer { Some(c) } else { None }; draw(s) }
            (Phase::Saving(line), Input::Answer(_)) => {
                let args = vec!["-c".into(), line.get().clone()];
                s.history.push(line);
                s.typed.clear();
                go(s, Phase::Starting, Request::Spawn { program: SHELL, args })
            }
            (Phase::Drawing, Input::Answer(Answer::Done)) => {
                s.phase = Phase::Waiting;
                (s, Action::Wait(Wait::for_user(&[Kind::Resized, Kind::Tick, Kind::Signalled, Kind::ChildEnded])))
            }
            (Phase::Drawing, Input::Answer(_)) => leave(s, Exit::Failed(Failure::NO)),
            (Phase::Leaving(exit), Input::Answer(_)) => (s, Action::Exit(exit)),
            (Phase::Waiting, Input::Event(event)) => match (event, s.child) {
                (Event::Quit, _) => leave(s, Exit::Done),
                (Event::Told(_), _) => leave(s, Exit::Failed(ENDED)),
                (Event::Typed('x'), Some(child)) => go(s, Phase::Stopping, Request::Send { child, order: Order::Signal(Signal::Terminate) }),
                (Event::Typed(c), _) => { s.typed.push(c); draw(s) }
                (Event::Up, _) => { s.row = (s.row + 1).min(s.history.len()); draw(s) }
                (Event::Down, _) => { s.row = s.row.saturating_sub(1); draw(s) }
                (Event::Enter, None) => match Line::try_new(s.typed.clone()) {
                    Ok(line) => {
                        let bytes = format!("{}\n", line.get()).into_bytes();
                        go(s, Phase::Saving(line), Request::Append { dir: HOME, path: history(), bytes })
                    }
                    Err(_) => draw(s),
                },
                (Event::Enter, Some(_)) => draw(s),
                (Event::Resized(size), _) => { s.size = size; draw(s) }
                (Event::Second, _) => { s.seconds = s.seconds.saturating_add(1); draw(s) }
                (Event::ChildEnded, _) => { s.child = None; draw(s) }
            },
            // An input that the vocabulary never gives here. To end is safe: nothing waits for it.
            (_, _) => leave(s, Exit::Failed(Failure::ERROR)),
        }
    }
}
const ENDED: Failure = Failure::code(std::num::NonZeroU8::new(143).unwrap());
fn history() -> RelPath { text!(RelPath, ".pick_history") }
fn go(mut s: State, phase: Phase, request: Request) -> Next { s.phase = phase; (s, Action::Do(request)) }
fn leave(s: State, exit: Exit<Never>) -> Next { go(s, Phase::Leaving(exit), Request::LeaveRaw) }
fn draw(s: State) -> Next {
    let rows = usize::from(s.size.rows).saturating_sub(2);
    let shown: String = s.history.iter().rev().skip(s.row).take(rows).rev().map(|l| format!("{}\r\n", l.get())).collect();
    let text = format!("{shown}{}> {}", s.seconds, s.typed);
    go(s, Phase::Drawing, Request::Draw(text))
}

#[cfg(test)]
mod tests {
    use super::*;
    use sketch_proposed::testing::Memory;

    pub fn inv() -> Invocation { Invocation { args: vec![], vars: [("HOME", "/h".to_string())].into() } }
    fn session(events: Vec<RawEvent>) -> (Memory, u8) {
        let mut w = Memory { events: events.into(), ..Memory::with(&["/h"], &[("/h/.pick_history", "ls\n")]) };
        let status = drive::<Pick>(&inv(), &mut w).number();
        (w, status)
    }

    #[test]
    fn a_session() {
        let size = Size { columns: 40, rows: 3 };
        let ended = RawEvent::ChildEnded { child: Child(1), ended: Ended { code: None, out: vec![] } };
        let (w, status) = session(vec![RawEvent::Key(Key::Char('w')), RawEvent::Key(Key::Enter), RawEvent::Key(Key::Char('x')), RawEvent::Tick,
            RawEvent::Resized(size), ended, RawEvent::Key(Key::Escape)]);
        assert_eq!((status, w.raw), (0, false));
        assert_eq!(w.files["/h/.pick_history"], b"ls\nw\n");
        assert_eq!(w.orders, [(Child(1), Order::Signal(Signal::Terminate))]);
        assert_eq!(w.drawn.last().unwrap(), "w\r\n1> ");
    }
    #[test]
    fn told_to_end_it_gives_the_terminal_back() {
        let (w, status) = session(vec![RawEvent::Key(Key::Char('a')), RawEvent::Signalled(Signal::Terminate)]);
        assert_eq!((status, w.raw), (143, false));
    }
    #[test]
    fn no_home_and_a_home_that_is_gone() {
        assert_eq!(drive::<Pick>(&Invocation::default(), &mut Memory::default()).number(), 2);
        let mut w = Memory::default();
        assert_eq!((drive::<Pick>(&inv(), &mut w).number(), w.err.as_str()), (2, "home: cannot be opened, NotFound\n"));
    }
}
