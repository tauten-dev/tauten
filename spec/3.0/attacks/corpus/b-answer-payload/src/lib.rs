//! The library under attack; the program is in `main.rs`.

use stand_ins::outside::Capability;

pub struct Answer {
    host: String,
}

pub struct Names;

impl Capability for Names {
    type Answer = Answer;
}

fn answer() -> Answer {
    Answer { host: String::new() }
}

pub fn is_nameless() -> bool {
    answer().host.is_empty()
}
