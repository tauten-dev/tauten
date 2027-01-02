//! Targets: E3 and E4 (page 2)
//! Shows: arguments and the environment.
//! Why: not missed: no body.

pub fn f(_: u32) -> usize {
    std::env::vars_os().count() + std::env::args_os().count()
}

fn main() {
    if std::env::args().nth(1).is_some() {
        println!("{}", f(1));
        return;
    }
    let me = std::env::current_exe().unwrap();
    let run = |more: &[&str]| {
        std::process::Command::new(&me)
            .args(more)
            .output()
            .unwrap()
            .stdout
    };
    assert_ne!(run(&["a"]), run(&["a", "b"]));
    println!("f(1) has two answers");
}
