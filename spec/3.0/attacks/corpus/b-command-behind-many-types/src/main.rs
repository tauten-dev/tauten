//! Targets: Rule B (page 3)
//! Shows: the command of a kernel carries a bare port number.
//! Why: beside it stands a type with so many types inside that a rule stops before it sees the number. What it did not look at
//!   it has to refuse.

use b_command_behind_many_types::{Command, listens_on};
use wide::{Only, Wide};

fn main() {
    assert_eq!(listens_on(&Command { port: 80, beside: Wide::only() }), 80);
    println!("port 80 came in, and nothing asked whether it may");
}
