//! Targets: E4 (page 2)
//! Shows: as `e4-mut-returned`, and the reference leaves through an argument: both functions leave
//!   a `&mut` of equal value in the caller's place, and a later write lands in different cells.
//! Why: the function returns nothing. The place has the reference inside, and "data" goes through a
//!   reference without asking whether it is unique.

pub fn first<'a>(a: &'a mut u32, b: &'a mut u32, out: &mut Option<&'a mut u32>) {
    *b = *a;
    *out = Some(a);
}

pub fn second<'a>(a: &'a mut u32, b: &'a mut u32, out: &mut Option<&'a mut u32>) {
    *b = *a;
    *out = Some(b);
}

type Store = for<'a> fn(&'a mut u32, &'a mut u32, &mut Option<&'a mut u32>);

fn run(f: Store, write: bool) -> (u32, u32) {
    let (mut a, mut b) = (1, 2);
    let mut out = None;
    f(&mut a, &mut b, &mut out);
    assert_eq!(out.as_deref(), Some(&1));
    if let (Some(cell), true) = (out, write) {
        *cell = 9;
    }
    (a, b)
}

fn main() {
    assert_eq!(run(first, false), run(second, false));
    assert_ne!(run(first, true), run(second, true));
    println!("equal on values; after a later write: {:?} and {:?}", run(first, true), run(second, true));
}
