// A child that runs while keys are read, and that is told to stop.
use tauten::design::*;
pub fn start(line: String) -> (Request, Wait) { (Request::Spawn { program: Slot("shell"), args: vec!["-c".into(), line] }, Wait::for_user(&[Kind::ChildEnded])) }
pub fn stop(child: Child) -> Request { Request::Send { child, order: Order::Signal(Signal::Terminate) } }
