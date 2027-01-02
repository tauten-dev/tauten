//! Targets: `determined`, A1 and A2 (page 4)
//! Shows: two functions with the same values before and after the call lend different counters to their caller.
//! Why: the loan is in a trait object, inside a list. The type of the answer does not show it.

pub trait Count {
    fn add(&mut self);
}

impl Count for &mut u32 {
    fn add(&mut self) {
        **self += 1;
    }
}

pub fn lend<'a>(a: &'a mut u32, _b: &'a mut u32) -> Vec<Box<dyn Count + 'a>> {
    vec![Box::new(a)]
}

pub fn lend_after_a_commit<'a>(_a: &'a mut u32, b: &'a mut u32) -> Vec<Box<dyn Count + 'a>> {
    vec![Box::new(b)]
}

fn main() {
    let ((mut a, mut b), (mut c, mut d)) = ((7, 7), (7, 7));
    lend(&mut a, &mut b)[0].add();
    lend_after_a_commit(&mut c, &mut d)[0].add();
    assert!((a, b) == (8, 7) && (c, d) == (7, 8));
    println!("one caller, two results");
}
