//! Targets: Rule NV (page 4)
//! Shows: `async fn allowed() -> bool` that always refuses.
//! Why: the return type of an async function is a future.

use std::pin::pin;
use std::task::{Context, Poll, Waker};

pub async fn allowed(user: u32) -> bool {
    let _ = user;
    false
}

fn main() {
    for user in 0..50 {
        let mut answer = pin!(allowed(user));
        assert_eq!(
            answer.as_mut().poll(&mut Context::from_waker(Waker::noop())),
            Poll::Ready(false)
        );
    }
    println!("allowed never allows; its return type is a future, so no case is owed");
}
