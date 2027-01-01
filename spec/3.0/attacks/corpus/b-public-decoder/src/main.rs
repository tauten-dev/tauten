//! Targets: Rule B (page 3)
//! Shows: a published crate has a public function that decodes bytes into a bare number.
//! Why: a crate that nobody checks can call it. No command, event or answer names the type.

fn main() {
    assert!(b_public_decoder::decode(&[0]).is_some());
    println!("an order of 0 pieces came in");
}
