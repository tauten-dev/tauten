//! Targets: Theorem C, obligation (page 3)
//! Shows: taking an obligation apart when it has drop code.
//! Why: the compiler refuses the program.

pub struct Tx {
    name: String,
}

impl Drop for Tx {
    fn drop(&mut self) {}
}

fn main() {
    let Tx { name } = Tx { name: String::new() };
    println!("{name}");
}
