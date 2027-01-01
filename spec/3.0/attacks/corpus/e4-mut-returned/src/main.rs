//! Targets: E4 (page 2), and what page 4 concludes from laws that determine a function
//! Shows: `first` and `second` have equal results and equal final arguments for every input. A
//!   caller that writes through the result changes one cell after `first` and the other after
//!   `second`.
//! Why: the value of a reference is the value it refers to, so a law can only compare that. Which
//!   cell a returned `&mut` leads to is no part of any value, and kernel shape lets it out.

pub fn first<'a>(a: &'a mut u32, b: &'a mut u32) -> &'a mut u32 {
    *b = *a;
    a
}

pub fn second<'a>(a: &'a mut u32, b: &'a mut u32) -> &'a mut u32 {
    *b = *a;
    b
}

fn seen(f: for<'a> fn(&'a mut u32, &'a mut u32) -> &'a mut u32, x: u32, y: u32) -> (u32, u32, u32) {
    let (mut a, mut b) = (x, y);
    let result = *f(&mut a, &mut b);
    (result, a, b)
}

fn main() {
    for (x, y) in [(0, 0), (1, 2), (2, 1), (u32::MAX, 0)] {
        assert_eq!(seen(first, x, y), seen(second, x, y));
    }
    let (mut a, mut b) = (1, 2);
    *first(&mut a, &mut b) = 9;
    let (mut c, mut d) = (1, 2);
    *second(&mut c, &mut d) = 9;
    assert_ne!((a, b), (c, d));
    println!("equal on values; after a write through the result: {:?} and {:?}", (a, b), (c, d));
}
