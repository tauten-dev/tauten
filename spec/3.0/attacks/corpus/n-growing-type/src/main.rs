//! Targets: Rule NV (page 4)
//! Shows: an answer whose type holds a larger type of the same name, and so on without end. It always refuses.
//! Why: a rule that stops when it meets the same type again never stops here, since no type comes twice.

pub enum Nested<'a, T> {
    One(T),
    Two(&'a Nested<'a, (T, T)>),
}

pub fn answer<'a>(size: u32, limit: u32) -> Nested<'a, bool> {
    let _ = (size, limit);
    Nested::One(false)
}

fn main() {
    let law = |s, l, out: &Nested<'_, bool>| !matches!(out, Nested::One(true)) || s <= l;
    for (s, l) in (0..50).flat_map(|i| (0..50).map(move |l| (i, l))) {
        assert!(law(s, l, &answer(s, l)) && matches!(answer(s, l), Nested::One(false)));
    }
    let _ = Nested::Two(&Nested::One((true, true)));
    println!("answer never accepts, and the types inside its answer have no end");
}
