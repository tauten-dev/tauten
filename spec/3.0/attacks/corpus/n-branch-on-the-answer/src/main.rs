//! Targets: `determined` by the shape of the law (page 4, 4.4) and A2
//! Shows: a law of the form `out == e(x)` accepts two answers, because what it compares with was chosen by the answer.
//! Why: no assignment leads from the answer to `want`. A branch does.

pub fn same(x: u32) -> u32 {
    x
}

pub fn nothing(_: u32) -> u32 {
    0
}

pub fn is_the_input(x: &u32, out: &u32) -> bool {
    let want = if *out == 0 { 0 } else { *x };
    *out == want
}

fn main() {
    for x in 1..50 {
        assert!(is_the_input(&x, &same(x)) && is_the_input(&x, &nothing(x)));
        assert_ne!(same(x), nothing(x));
    }
    println!("two functions that differ everywhere satisfy one \"determining\" law");
}
