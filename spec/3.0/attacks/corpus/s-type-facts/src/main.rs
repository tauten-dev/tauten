//! Targets: E3 and E4 (page 2)
//! Shows: `size_of`, `type_name` and `TypeId` inside a function.
//! Why: the theorem holds: these are constants of the instance. They differ between builds and
//!   targets, which E4 does not speak about. The program exits with "not shown".

pub fn f(x: u32) -> (usize, &'static str) {
    (size_of_val(&x), std::any::type_name::<u32>())
}

fn main() {
    if f(1) == f(1) {
        println!("not shown: equal arguments, equal answers");
        std::process::exit(3);
    }
}
