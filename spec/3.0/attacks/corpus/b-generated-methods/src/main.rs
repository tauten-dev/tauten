//! Targets: Rule B (page 3)
//! Shows: the constructor and the getter that the design's own macro generates take and return
//!   a bare `u16`.
//! Why: the rule has no exception for the functions of a construct, so no refined type over a
//!   scalar can satisfy it.

fn main() {
    assert_eq!(b_generated_methods::UserPort::try_new(8080).unwrap().get(), &8080);
    println!("try_new(u16) and get(&self) -> &u16 are public functions of a kernel crate");
}
