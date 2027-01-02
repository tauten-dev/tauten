//! The library under attack; the program is in `main.rs`.

use stand_ins::outside::{Kernel, Never};

pub enum Command {
    Listen { port: u16 },
    Stop,
}

pub struct Server;

impl Kernel for Server {
    type Command = Command;
    type Event = Never;
}

pub fn listens(command: &Command) -> bool {
    matches!(command, Command::Listen { .. })
}
