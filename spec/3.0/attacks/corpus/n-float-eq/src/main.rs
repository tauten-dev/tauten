//! Targets: `determined` by the shape of the law (page 4, 4.7) and A2
//! Shows: a law of the form `out == e(x)` accepts two different functions, because `0.0 == -0.0`.
//! Why: `==` of a float is the language's own and is not equality of values.

pub fn round(x: i32) -> f64 {
    f64::from(x / 4)
}

pub fn round_after_a_commit(x: i32) -> f64 {
    if x < 0 {
        -f64::from(-(x / 4))
    } else {
        f64::from(x / 4)
    }
}

fn law(x: i32, out: &f64) -> bool {
    *out == f64::from(x / 4)
}

fn main() {
    for x in -1000..1000 {
        assert!(law(x, &round(x)) && law(x, &round_after_a_commit(x)));
    }
    assert!(1.0 / round(-1) > 0.0 && 1.0 / round_after_a_commit(-1) < 0.0);
    println!("two functions that differ at -1 satisfy one \"determining\" law");
}
