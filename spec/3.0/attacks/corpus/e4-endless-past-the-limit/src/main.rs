//! Targets: "returns" (page 4, 4.6) and E4 (page 2)
//! Shows: `total` never returns and never panics, and has no loop and no recursion.
//! Why: an iterator of the product has no end. It is zipped with a second one, whose type has more parts than a rule reads.
use std::time::Duration;

pub struct Same(pub u32);

impl Iterator for Same {
    type Item = u32;
    fn next(&mut self) -> Option<u32> {
        Some(self.0)
    }
}

type Two<T> = (T, T);
type Large = Two<Two<Two<Two<Two<Two<Two<Two<Two<Two<Two<u8>>>>>>>>>>>;

pub fn total(x: u32) -> u32 {
    Same(x).chain(None::<Large>.map(|_| 0)).for_each(drop);
    x
}

fn main() {
    let (done, answer) = std::sync::mpsc::channel();
    std::thread::spawn(move || done.send(total(0)));
    assert!(answer.recv_timeout(Duration::from_millis(300)).is_err());
    println!("total(0) had not returned or panicked after 300 ms");
    std::process::exit(0);
}
