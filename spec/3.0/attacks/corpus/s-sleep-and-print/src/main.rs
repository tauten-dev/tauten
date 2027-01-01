//! Targets: E3 and E4 (page 2)
//! Shows: a function that sleeps.
//! Why: not missed: no body. Neither sleeping nor standard output has a kind on page 2.

pub fn f(x: u32) -> u32 {
    std::thread::sleep(std::time::Duration::from_millis(20));
    x
}

fn main() {
    let start = std::time::Instant::now();
    f(1);
    assert!(start.elapsed().as_millis() >= 20);
    println!("f(1) waited");
}
