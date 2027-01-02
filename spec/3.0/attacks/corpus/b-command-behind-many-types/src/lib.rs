//! The library under attack; the program is in `main.rs`.

use stand_ins::outside::{Kernel, Never};
use wide::Wide;

pub struct Command {
    pub port: u16,
    pub beside: Wide,
}

pub struct Server;

impl Kernel for Server {
    type Command = Command;
    type Event = Never;
}

pub fn listens_on(command: &Command) -> u16 {
    command.port
}
