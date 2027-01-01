//! Targets: E3 and E4 (page 2), Lemma 10.4 (page 10)
//! Shows: a function that only builds a box runs the code of an installed allocator, which
//!   changes a global.
//! Why: the allocator is reached through a symbol without a body. Page 2, 2.9 has the catalogue
//!   give allocation no effect; the entry is about the default allocator and the program has
//!   another.

#[global_allocator]
static ALLOCATOR: loud_alloc::Loud = loud_alloc::Loud;

pub fn boxed(x: u32) -> Box<u32> {
    Box::new(x)
}

fn main() {
    let blocks = || loud_alloc::BLOCKS.load(std::sync::atomic::Ordering::Relaxed);
    let before = blocks();
    let b = boxed(7);
    assert!(blocks() > before);
    println!("boxed({b}): a global of another crate was written");
}
