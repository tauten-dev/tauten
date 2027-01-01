//! Targets: E3 and E4 (page 2)
//! Shows: a race between two threads of the function's own, over a local.
//! Why: not missed: starting a thread has no body. No kind of page 2 names it: an entry with an
//!   empty set would be honest by the list and would break E4.

use std::sync::atomic::{AtomicU32, Ordering::Relaxed};

pub fn f(_: u32) -> u32 {
    let first = AtomicU32::new(0);
    std::thread::scope(|s| {
        for who in 1..=2 {
            let first = &first;
            s.spawn(move || first.compare_exchange(0, who, Relaxed, Relaxed));
        }
    });
    first.into_inner()
}

fn main() {
    let seen: std::collections::BTreeSet<u32> = (0..200_000).map(|_| f(1)).take_while_inclusive().collect();
    assert_eq!(seen.len(), 2);
    println!("f(1) has two answers");
}

/// Stops early once both answers were seen.
trait TakeWhileInclusive: Iterator<Item = u32> + Sized {
    fn take_while_inclusive(self) -> impl Iterator<Item = u32> {
        let (mut seen, mut done) = ([false; 3], false);
        self.take_while(move |x| {
            let go_on = !done;
            seen[*x as usize] = true;
            done = seen[1] && seen[2];
            go_on
        })
    }
}

impl<I: Iterator<Item = u32>> TakeWhileInclusive for I {}
