// To wait for an engine and for nothing longer than a minute; then to stop it.
use tauten::design::*;
pub fn wait() -> Wait { Wait::until(Ticks(60), &[Kind::ChildEnded]) }
pub fn late(raw: &RawEvent, child: Child) -> Option<Request> { (*raw == RawEvent::Deadline).then_some(Request::Send { child, order: Order::Kill }) }
