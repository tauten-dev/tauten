//! Targets: E4 (page 2)
//! Shows: two equal queues whose contents wrap at different places: `as_slices` shows where.
//! Why: the layout is a function of the argument's history and not of its value; no kind names
//!   that.

use std::collections::VecDeque;

pub fn first_run(queue: &VecDeque<u8>) -> usize {
    queue.as_slices().0.len()
}

fn main() {
    let straight = VecDeque::from(vec![1, 2, 3, 4]);
    let mut wrapped = VecDeque::with_capacity(4);
    wrapped.extend([0, 0, 1, 2]);
    wrapped.drain(..2);
    wrapped.extend([3, 4]);
    assert_eq!(straight, wrapped);
    assert_ne!(first_run(&straight), first_run(&wrapped));
    println!(
        "equal arguments [1, 2, 3, 4]: {} and {}",
        first_run(&straight),
        first_run(&wrapped)
    );
}
