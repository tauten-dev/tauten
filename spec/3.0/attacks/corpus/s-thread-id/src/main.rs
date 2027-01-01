//! Targets: E3 and E4 (page 2)
//! Shows: the thread's id.
//! Why: not missed: no body. No kind of page 2 names it.

pub fn f(_: u32) -> std::thread::ThreadId {
    std::thread::current().id()
}

fn main() {
    assert_ne!(f(1), std::thread::spawn(|| f(1)).join().unwrap());
    println!("f(1) has two answers");
}
