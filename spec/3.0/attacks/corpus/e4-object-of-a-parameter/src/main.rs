//! Targets: E4 (page 2)
//! Shows: `done` writes a file for the type that a caller chose.
//! Why: it makes a trait object of a type that is open until somebody fills it in, so nothing names the functions in the table.
use e4_object_of_a_parameter::{Act, done};

pub struct Writes;
impl Act for Writes {
    fn act(&self) {
        let _ = std::fs::write("written-by-a-table", b"1");
    }
}

fn main() {
    done(Writes);
    assert!(std::fs::remove_file("written-by-a-table").is_ok());
    println!("a file was written");
}
