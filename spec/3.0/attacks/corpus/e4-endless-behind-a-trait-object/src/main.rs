//! Targets: "returns" (page 4, 4.6) and E4 (page 2)
//! Shows: `total` never returns and never panics. It has no loop and no recursion.
//! Why: the iterator without an end is behind a trait object, whose type does not say which one it is.

use std::time::Duration;

pub struct Same(pub u32);

impl Iterator for Same {
    type Item = u32;
    fn next(&mut self) -> Option<u32> {
        Some(self.0)
    }
}

pub fn total(all: Box<dyn Iterator<Item = u32>>) {
    all.for_each(drop)
}

fn main() {
    let (done, answer) = std::sync::mpsc::channel();
    std::thread::spawn(move || done.send(total(Box::new(Same(1)))));
    assert!(answer.recv_timeout(Duration::from_millis(300)).is_err());
    println!("total had not returned or panicked after 300 ms");
    std::process::exit(0);
}
