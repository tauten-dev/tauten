//! The same tool against the draft's interfaces alone.
use std::process::ExitCode;
use tauten::{Action, Input, Kernel};

pub struct Pick;
pub enum Command { Open }
/// STOP I-02: tauten's loop has to make one of these when a key is pressed, and nothing tells it how.
pub enum Event { Key(char), Resized(u16, u16), Tick, Terminate }

impl Kernel for Pick {
    type State = ();
    type Command = Command;
    type Event = Event;
    fn init() {}
    fn step((): &(), input: Input<Self>) -> ((), Action) {
        match input {
            // STOP I-01: no request puts the terminal in raw mode, reads its size or draws.
            // STOP I-07: the history can be read; a line can be added only by writing the whole file again.
            // STOP I-04, I-05: no timer, and no child process.
            Input::Start(Command::Open) => ((), Action::Wait),
            Input::Event(Event::Terminate | Event::Key('q')) => ((), Action::Exit(ExitCode::SUCCESS)),
            Input::Event(_) | Input::Answer(_) => ((), Action::Wait),
        }
    }
}
