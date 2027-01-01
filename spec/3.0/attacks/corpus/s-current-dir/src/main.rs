//! Targets: E3 and E4 (page 2)
//! Shows: the current directory.
//! Why: not missed: no body.

pub fn f(_: u32) -> std::path::PathBuf {
    std::env::current_dir().unwrap()
}

fn main() {
    let before = f(1);
    std::env::set_current_dir("/").unwrap();
    assert_ne!(before, f(1));
    println!("f(1) has two answers");
}
