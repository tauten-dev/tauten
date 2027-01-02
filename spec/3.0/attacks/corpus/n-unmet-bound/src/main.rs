//! Targets: Rule NV (page 4)
//! Shows: an answer with a part that no implementation settles, in a program that compiles.
//! Why: the bound says "for each lifetime", and the compiler does not check such a bound where it is written. Nobody can call
//!   the function, since nothing meets the bound. A rule that takes every type of a compiled program for settled is wrong.

pub trait Part<'a> {
    type Is;
}

pub struct Answer(pub <u8 as Part<'static>>::Is)
where
    for<'a> u8: Part<'a>;

pub fn answer(accept: bool) -> Option<Answer>
where
    for<'a> u8: Part<'a>,
{
    if accept { None } else { panic!("no answer") }
}

fn main() {
    println!("the type of an answer has a part that nothing settles");
}
