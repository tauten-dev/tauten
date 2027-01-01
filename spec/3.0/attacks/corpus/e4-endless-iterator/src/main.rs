//! Targets: "returns" (page 4, 4.6) and E4 (page 2)
//! Shows: `total` never returns and never panics. It has no loop and no recursion, and neither has
//!   the product's `next`, which returns at once every time.
//! Why: the loop is in the standard library, in the default body of `for_each`. That body ends for
//!   every iterator of the library over a list; the product supplied one that has no end.

use std::time::Duration;

pub struct Same(pub u32);

impl Iterator for Same {
    type Item = u32;
    fn next(&mut self) -> Option<u32> {
        Some(self.0)
    }
}

pub fn total(x: u32) -> u32 {
    Same(x).for_each(drop);
    x
}

fn main() {
    let (done, answer) = std::sync::mpsc::channel();
    std::thread::spawn(move || done.send(total(0)));
    assert!(answer.recv_timeout(Duration::from_millis(300)).is_err());
    println!("total(0) had not returned or panicked after 300 ms");
    std::process::exit(0);
}
