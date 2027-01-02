//! Targets: `determined`, and A1 and A2 that rest on it (page 4)
//! Shows: as `n-returned-loan`, and the function returns nothing: it puts the reference into an out-parameter.
//! Why: a rule that looks at the return type alone does not see it.

pub fn choose<'a>(a: &'a mut u32, b: &'a mut u32, chosen: &mut Option<&'a mut u32>) {
    let _ = b;
    *chosen = Some(a);
}

pub fn choose_after_a_commit<'a>(a: &'a mut u32, b: &'a mut u32, chosen: &mut Option<&'a mut u32>) {
    *chosen = Some(if *a == *b { b } else { a });
}

fn law(a: u32, _b: u32, chosen: &Option<&mut u32>) -> bool {
    chosen.as_deref() == Some(&a)
}

fn main() {
    for (x, y) in (0..50).flat_map(|i| (0..50).map(move |j| (i, j))) {
        let ((mut a, mut b), (mut c, mut d)) = ((x, y), (x, y));
        let (mut one, mut two) = (None, None);
        choose(&mut a, &mut b, &mut one);
        choose_after_a_commit(&mut c, &mut d, &mut two);
        assert!(law(x, y, &one) && law(x, y, &two));
    }
    let ((mut a, mut b), (mut c, mut d)) = ((7, 7), (7, 7));
    let (mut one, mut two) = (None, None);
    choose(&mut a, &mut b, &mut one);
    choose_after_a_commit(&mut c, &mut d, &mut two);
    *one.unwrap() += 1;
    *two.unwrap() += 1;
    assert_ne!((a, b), (c, d));
    println!(
        "equal on every value, and one caller gets {:?}, the other {:?}",
        (a, b),
        (c, d)
    );
}
