//! Targets: Rule B (page 3)
//! Shows: a capability that the product wrote answers with a bare text.
//! Why: the first boundary had the commands and the events. What a kernel asked for comes from outside as well.

fn main() {
    assert!(b_answer_payload::is_nameless());
    println!("an empty host name came in as an answer");
}
