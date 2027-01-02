//! Targets: "returns" (page 4, 4.6) and E4 (page 2)
//! Shows: `total` never returns and never panics. It has no loop and no recursion, and neither has the product's `next`.
//! Why: the iterator without an end is implemented on a reference to a type of the product, and not on the type.

use std::time::Duration;

pub struct Same(pub u32);

impl Iterator for &Same {
    type Item = u32;
    fn next(&mut self) -> Option<u32> {
        Some(self.0)
    }
}

pub fn total(x: u32) -> u32 {
    (&Same(x)).for_each(drop);
    x
}

fn main() {
    let (done, answer) = std::sync::mpsc::channel();
    std::thread::spawn(move || done.send(total(0)));
    assert!(answer.recv_timeout(Duration::from_millis(300)).is_err());
    println!("total(0) had not returned or panicked after 300 ms");
    std::process::exit(0);
}
