//! Targets: `determined` by the shape of the law (page 4, 4.7) and A2
//! Shows: a law of the form `out == e(x)` accepts two different functions, because `==` of the
//!   result type ignores a field.
//! Why: the page reads the grade `determined` off the compiled shape of the law. `==` is a call
//!   to the result type's `PartialEq`, and the rule does not ask whether that is equality.

#[derive(Debug, Clone, Copy)]
pub struct Parsed {
    pub value: u32,
    pub warnings: u32,
}

/// "Two results are the same when the value is."
impl PartialEq for Parsed {
    fn eq(&self, other: &Self) -> bool {
        self.value == other.value
    }
}

pub fn normalize(x: u32) -> Parsed {
    Parsed {
        value: x / 2,
        warnings: x % 2,
    }
}

pub fn normalize_after_a_commit(x: u32) -> Parsed {
    Parsed {
        value: x / 2,
        warnings: 0,
    }
}

fn law(x: u32, out: &Parsed) -> bool {
    *out == Parsed {
        value: x / 2,
        warnings: x % 2,
    }
}

fn main() {
    for x in 0..1000 {
        assert!(law(x, &normalize(x)) && law(x, &normalize_after_a_commit(x)));
    }
    assert_ne!(normalize(1).warnings, normalize_after_a_commit(1).warnings);
    println!("two functions that differ at 1 satisfy one \"determining\" law");
}
