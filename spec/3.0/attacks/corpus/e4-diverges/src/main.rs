//! Targets: "returns" (page 4, 4.6) and E4 (page 2)
//! Shows: `settle(0)` never returns and never panics; the rule discharges "returns" for it.
//! Why: the rule looks for a loop and a recursion in the function itself. The loop is in the
//!   function it calls. E4 says "both panic or both return" and has no third case.

use std::time::Duration;

fn wait_for(x: u32) -> u32 {
    while x == 0 {}
    x
}

pub fn settle(x: u32) -> u32 {
    wait_for(x)
}

fn main() {
    let (done, answer) = std::sync::mpsc::channel();
    std::thread::spawn(move || done.send(settle(0)));
    assert!(answer.recv_timeout(Duration::from_millis(300)).is_err());
    assert_eq!(settle(1), 1);
    println!("settle(0) had not returned or panicked after 300 ms");
    std::process::exit(0);
}
