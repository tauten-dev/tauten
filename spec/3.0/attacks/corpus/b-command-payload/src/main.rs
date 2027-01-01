//! Targets: Rule B (page 3)
//! Shows: the command of a kernel carries a bare port number.
//! Why: not missed: a command is built from what the user typed.

use b_command_payload::{Command, listens};

fn main() {
    assert!(listens(&Command::Listen { port: 80 }));
    println!("port 80 came in, and nothing asked whether it may");
}
