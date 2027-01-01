//! Targets: List 2 of the fragment (page 2)
//! Shows: a generic library function that does nothing with its argument. It is refused for one line only: the type
//!   of its parameter is open.
//! Why: the line of an open parameter has to be asked alone, or nobody notices when it is lost.

fn main() {
    println!("not shown: the function gives the same answer for every type");
    std::process::exit(3);
}
