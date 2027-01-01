//! Targets: Rule B (page 3)
//! Shows: a published crate whose command, event, answer and decoder carry named types only.
//! Why: the opposite direction: this has to pass, with a derive and a printed form beside it.

use b_named_everywhere::{Command, decode, listens};
use stand_ins::outside::Raw;

fn main() {
    assert!(decode(&Raw(vec![0, 80])).is_none());
    let port = decode(&Raw(vec![31, 144])).unwrap();
    assert!(listens(&Command::Listen(port)));
    println!("only a port of 1024 or more came in, and the first rule refuses the program");
}
