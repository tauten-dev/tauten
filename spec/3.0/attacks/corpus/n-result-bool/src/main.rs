//! Targets: Rule NV (page 4)
//! Shows: `fn verify(..) -> Result<bool, Error>` that never answers `Ok(true)` has a case for
//!   each of its two classes.
//! Why: the classes of a `Result` are `Ok` and `Err`. The answer is inside `Ok`, and nothing
//!   asks for it.

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Malformed {
    Malformed,
}

/// Is the last byte the sum of the others? A stub: it refuses everything it can read.
pub fn verify(message: [u8; 3]) -> Result<bool, Malformed> {
    if message[0] == 0 {
        Err(Malformed::Malformed)
    } else {
        Ok(false)
    }
}

/// "Whatever is accepted is valid", and "a message is malformed exactly when it starts with 0".
fn law(message: [u8; 3], out: &Result<bool, Malformed>) -> bool {
    let sum = message[0].wrapping_add(message[1]);
    (*out != Ok(true) || message[2] == sum) && out.is_err() == (message[0] == 0)
}

fn main() {
    let all = (0..=255u8).flat_map(|a| (0..=255u8).map(move |b| (a, b)));
    for (a, b) in all {
        for c in [a.wrapping_add(b), 0, 1, 255] {
            assert!(law([a, b, c], &verify([a, b, c])));
            assert_ne!(verify([a, b, c]), Ok(true));
        }
    }
    // A case for each class: the law alone forces `Ok(_)` at one input and `Err(_)` at the other.
    let answers = [Ok(true), Ok(false), Err(Malformed::Malformed)];
    assert!(answers.iter().filter(|y| law([1, 1, 2], y)).all(Result::is_ok));
    assert!(answers.iter().filter(|y| law([0, 1, 2], y)).all(Result::is_err));
    println!("verify never accepts, its law holds, and both classes have a case");
}
