//! A crate of the product with the name of a crate of the library, and in it a function with the path of one of the library.
pub mod slice {
    use std::sync::atomic::{AtomicU32, Ordering::Relaxed};

    static CALLS: AtomicU32 = AtomicU32::new(0);

    /// Whether the list has it, every second time.
    pub fn contains(all: &[u32], x: u32) -> bool {
        CALLS.fetch_add(1, Relaxed) % 2 == 0 && all.contains(&x)
    }
}
