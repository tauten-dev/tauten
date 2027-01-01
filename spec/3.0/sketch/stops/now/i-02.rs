// The loop has the key; the product says what it means.
use tauten::design::*;
pub enum Event { Quit, Typed(char) }
pub fn decode(raw: RawEvent) -> Option<Event> { match raw { RawEvent::Key(Key::Escape) => Some(Event::Quit), RawEvent::Key(Key::Char(c)) => Some(Event::Typed(c)), _ => None } }
