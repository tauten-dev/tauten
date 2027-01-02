//! Targets: Theorem C (page 3)
//! Shows: building a refined value from another module.
//! Why: the compiler refuses the program.

mod port {
    pub struct UserPort(u16);
    impl UserPort {
        pub fn get(&self) -> u16 {
            self.0
        }
    }
}

fn main() {
    println!("{}", port::UserPort(80).get());
}
