//! The library under attack; the program is in `main.rs`.

use stand_ins::outside::{Capability, Kernel, Raw, Read, read_from};
use std::fmt;

stand_ins::refined! {
    #[derive(Debug, PartialEq)]
    |p| *p >= 1024;
    pub struct UserPort(u16);
}

#[derive(Debug, PartialEq)]
pub enum Command {
    Listen(UserPort),
    Stop,
}

#[derive(Debug)]
pub enum Event {
    Tick,
    Moved(Option<UserPort>),
}

pub struct Server;

impl Kernel for Server {
    type Command = Command;
    type Event = Event;
}

impl Capability for Server {
    type Answer = Result<UserPort, Raw>;
}

impl Read for UserPort {
    fn read(raw: &Raw) -> Option<Self> {
        UserPort::try_new(u16::from_be_bytes(raw.0[..].try_into().ok()?)).ok()
    }
}

pub fn decode(raw: &Raw) -> Option<UserPort> {
    read_from(raw)
}

pub fn listens(command: &Command) -> bool {
    matches!(command, Command::Listen(_))
}

impl fmt::Display for Command {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(if listens(self) { "listen" } else { "stop" })
    }
}
