// An engine is started; its end is an event, with its output.
use tauten::design::*;
pub fn engine() -> Request { Request::Spawn { program: Slot("engine"), args: vec!["check".into()] } }
pub fn ended(raw: RawEvent) -> Option<(Child, Ended)> { match raw { RawEvent::ChildEnded { child, ended } => Some((child, ended)), _ => None } }
