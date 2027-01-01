//! The program with the proposed additions. Variant 1 gives it its terminal and its history file.
use sketch_proposed::*;

pub const HOME: Slot = Slot("home");
pub const SHELL: Slot = Slot("shell");

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Command { Open }

#[derive(Debug, Clone, PartialEq, Eq, Hash, Default)]
#[tauten::plain("lines of a history, oldest first")]
pub struct Lines(pub Vec<Line>);
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
#[tauten::refined(|l: &String| !l.is_empty() && !l.contains('\n'))]
pub struct Line(String);
#[derive(Debug, Clone, PartialEq, Eq, Hash, Default)]
#[tauten::plain("what is typed so far")]
pub struct Typed(pub String);
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default)]
#[tauten::plain("rows up from the prompt")]
pub struct Row(pub usize);

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Phase { Off, Entering, Loading, Ticking, Drawing, Waiting, Saving(Line), Starting, Signalling, Leaving(Status), Appending }
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct State { pub phase: Phase, pub size: Option<Size>, pub history: Lines, pub typed: Typed, pub row: Row, pub child: Option<Child>, pub seconds: Ticks }

pub struct Pick;
impl Product for Pick {
    type State = State;
    type Command = Command;
    fn configure(args: &RawArgs, env: &RawEnv) -> Result<Plan<Command>, Early> {
        if args.0.iter().any(|a| a.0 == "--help") { return Err(Early { to: Stream::Out, text: Text("usage: pick\n".into()), status: Status(0) }) }
        let home = env.0.iter().find(|(k, _)| k.0 == "HOME").map(|(_, v)| v.clone());
        let home = home.ok_or(Early { to: Stream::Err, text: Text("HOME is not set\n".into()), status: Status(2) })?;
        Ok(Plan { command: Command::Open, grants: Grants(vec![(Slot("terminal"), Root::Terminal), (HOME, Root::WriteDir(home)), (SHELL, Root::Program(Text("sh".into())))]) })
    }
    fn init() -> State { State { phase: Phase::Off, size: None, history: Lines::default(), typed: Typed::default(), row: Row::default(), child: None, seconds: Ticks(0) } }
    fn step(s: &State, input: Input<Command>) -> (State, Action) {
        let mut n = s.clone();
        match (&s.phase, input) {
            (Phase::Off, Input::Start(Command::Open)) => go(n, Phase::Entering, Request::EnterRaw),
            (Phase::Entering, Input::Answer(Answer::Size(size))) => {
                n.size = Some(size);
                go(n, Phase::Loading, Request::Read { dir: HOME, path: history() })
            }
            (Phase::Entering, _) => (n, Action::Exit(Status(1))),
            (Phase::Loading, Input::Answer(answer)) => {
                // No history yet is ordinary.
                if let Answer::Bytes(b) = answer { n.history = Lines(String::from_utf8_lossy(&b.0).lines().filter_map(|l| Line::try_new(l.into()).ok()).collect()); }
                go(n, Phase::Ticking, Request::TickEvery(Ticks(1)))
            }
            (Phase::Ticking | Phase::Signalling | Phase::Appending, Input::Answer(_)) => draw(n),
            (Phase::Starting, Input::Answer(answer)) => { n.child = if let Answer::Spawned(c) = answer { Some(c) } else { None }; draw(n) }
            (Phase::Saving(line), Input::Answer(_)) => {
                n.history.0.push(line.clone());
                n.typed = Typed::default();
                go(n, Phase::Starting, Request::Spawn { program: SHELL, args: Args(vec![Text("-c".into()), Text(line.get().clone())]) })
            }
            (Phase::Drawing, Input::Answer(Answer::Done)) => { n.phase = Phase::Waiting; (n, Action::Wait) }
            (Phase::Drawing, Input::Answer(_)) => leave(n, Status(1)),
            (Phase::Leaving(status), Input::Answer(_)) => (n, Action::Exit(*status)),
            (Phase::Waiting, Input::Event(event)) => match event {
                Event::Signalled(Signal::Terminate | Signal::Interrupt) => leave(n, Status(143)),
                Event::Signalled(Signal::Kill) => (n, Action::Wait),
                Event::Key(Key::Escape) => leave(n, Status(0)),
                Event::Key(Key::Char('x')) if s.child.is_some() => go(n, Phase::Signalling, Request::SendSignal { child: s.child.unwrap_or(Child(0)), signal: Signal::Terminate }),
                Event::Key(Key::Char(c)) => { n.typed.0.push(c); draw(n) }
                Event::Key(Key::Up) => { n.row = Row((s.row.0 + 1).min(s.history.0.len())); draw(n) }
                Event::Key(Key::Down) => { n.row = Row(s.row.0.saturating_sub(1)); draw(n) }
                Event::Key(Key::Enter) if s.child.is_none() => match Line::try_new(s.typed.0.clone()) {
                    Ok(line) => { let bytes = Bytes(format!("{}\n", line.get()).into_bytes()); go(n, Phase::Saving(line), Request::Append { dir: HOME, path: history(), bytes }) }
                    Err(_) => draw(n),
                },
                Event::Key(Key::Enter) => draw(n),
                Event::Resized(size) => { n.size = Some(size); draw(n) }
                Event::Tick => { n.seconds = Ticks(s.seconds.0.saturating_add(1)); draw(n) }
                Event::ChildEnded { .. } => { n.child = None; draw(n) }
            },
            // An event while a request is pending: it cannot come, since the queue puts answers first.
            (_, _) => (n, Action::Wait),
        }
    }
}
fn history() -> RelPath { RelPath::fixed(".pick_history") }
fn go(mut s: State, phase: Phase, request: Request) -> (State, Action) { s.phase = phase; (s, Action::Do(request)) }
fn leave(s: State, status: Status) -> (State, Action) { go(s, Phase::Leaving(status), Request::LeaveRaw) }
fn draw(s: State) -> (State, Action) {
    let rows = s.size.map_or(24, |z| z.rows as usize).saturating_sub(2);
    let shown: String = s.history.0.iter().rev().take(rows).rev().map(|l| format!("{}\r\n", l.get())).collect();
    let text = format!("{shown}{}> {}", s.seconds.0, s.typed.0);
    go(s, Phase::Drawing, Request::Draw(Text(text)))
}

#[cfg(test)]
mod tests {
    use super::*;
    use sketch_proposed::mem::Mem;

    fn session(events: Vec<Event>) -> (Mem, Option<Status>) {
        let mut w = Mem { events: events.into(), ..Mem::default() };
        w.files.insert("home/.pick_history".into(), b"ls\n".to_vec());
        let status = run::<Pick>(&RawArgs(vec![]), &RawEnv(vec![(Text("HOME".into()), Text("/h".into()))]), &mut w);
        (w, status)
    }
    fn key(c: char) -> Event { Event::Key(Key::Char(c)) }

    #[test]
    fn a_session() {
        let size = Size { columns: 40, rows: 3 };
        let (w, status) = session(vec![key('w'), Event::Key(Key::Enter), key('x'), Event::Tick, Event::Resized(size), Event::ChildEnded { child: Child(1), code: None }, Event::Key(Key::Escape)]);
        assert_eq!((status, w.raw), (Some(Status(0)), false));
        assert_eq!(w.files["home/.pick_history"], b"ls\nw\n");
        assert_eq!(w.signals, [(Child(1), Signal::Terminate)]);
        assert_eq!(w.drawn.last().unwrap(), "w\r\n1> ");
    }
    #[test]
    fn told_to_end_it_gives_the_terminal_back() {
        let (w, status) = session(vec![key('a'), Event::Signalled(Signal::Terminate)]);
        assert_eq!((status, w.raw), (Some(Status(143)), false));
    }
}
