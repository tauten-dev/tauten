//! Targets: E3 and E4 (page 2)
//! Shows: the process id.
//! Why: not missed: no body. The list of kinds has `process` for starting one; reading the id
//!   fits no kind exactly.

pub fn f(_: u32) -> u32 {
    std::process::id()
}

fn main() {
    if std::env::args().nth(1).is_some() {
        println!("{}", f(1));
        return;
    }
    let child = std::process::Command::new(std::env::current_exe().unwrap())
        .arg("child")
        .output()
        .unwrap();
    assert_ne!(String::from_utf8(child.stdout).unwrap().trim(), f(1).to_string());
    println!("f(1) has two answers");
}
