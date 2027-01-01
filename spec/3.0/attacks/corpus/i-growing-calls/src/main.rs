//! Targets: Rule I2 (page 5)
//! Shows: a generic function that calls itself with a larger type. Its instances have no end. Nobody calls it, so
//!   the compiler accepts the program.
//! Why: a rule that reads the function as it is written follows the calls, and no instance comes twice.

fn main() {
    println!("not shown: `depth` is a function of values, and nobody calls it");
    std::process::exit(3);
}
