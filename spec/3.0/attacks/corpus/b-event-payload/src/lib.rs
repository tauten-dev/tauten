//! The library under attack; the program is in `main.rs`.

use stand_ins::outside::{Kernel, Never};

pub enum Event {
    Ended(u32),
    Tick,
}

pub struct Watcher;

impl Kernel for Watcher {
    type Command = Never;
    type Event = Event;
}

pub fn ended(event: &Event) -> bool {
    matches!(event, Event::Ended(_))
}
