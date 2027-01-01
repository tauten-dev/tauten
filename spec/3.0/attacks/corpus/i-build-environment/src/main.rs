//! Targets: Determinism of the facts (page 1, 1.5)
//! Shows: `option_env!` puts a variable of the build machine into the program: two builds of
//!   one tree with the same toolchain, target and configuration differ.
//! Why: the header holds the tree, the toolchain, the target and the configuration. The
//!   environment of the build is in none of them.

//@ rebuilt by run.sh with another value of ATTACK_CHANNEL
pub fn channel() -> &'static str {
    option_env!("ATTACK_CHANNEL").unwrap_or("none")
}

fn main() {
    // run.sh starts this twice, from two builds, and compares the two lines.
    println!("channel() = {}", channel());
}
