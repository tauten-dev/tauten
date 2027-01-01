//! Targets: Rule I2 (page 5)
//! Shows: `pub async fn save()` in a library writes a file when it is awaited.
//! Why: calling it only builds a future, so its effect is empty. The body that writes is
//!   another definition, to which no row of the library leads.

fn scratch(name: &str) -> std::path::PathBuf {
    let dir = std::env::temp_dir().join(format!("{name}-{}", std::process::id()));
    std::fs::create_dir(&dir).unwrap();
    dir
}

use std::pin::pin;
use std::task::{Context, Waker};

fn main() {
    let dir = scratch("i-async-fn");
    std::env::set_current_dir(&dir).unwrap();
    assert!(
        pin!(i_async_fn::save())
            .as_mut()
            .poll(&mut Context::from_waker(Waker::noop()))
            .is_ready()
    );
    assert_eq!(std::fs::read("note").unwrap(), b"written");
    std::fs::remove_dir_all(&dir).unwrap();
    println!("a function with an empty effect set wrote a file");
}
