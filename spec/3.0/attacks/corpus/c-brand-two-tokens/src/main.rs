//! Targets: C, generative brand (page 3)
//! Shows: the scope itself hands out two tokens of one brand.
//! Why: it is the one function that may make a token, and it does so twice.

use std::marker::PhantomData;

pub struct Brand<'b>(PhantomData<fn(&'b ()) -> &'b ()>);
#[derive(Clone, Copy)]
pub struct Id<'b>(usize, PhantomData<fn(&'b ()) -> &'b ()>);
pub struct BrandedVec<'b, X> {
    items: Vec<X>,
    _brand: Brand<'b>,
}

pub fn with_brand<R>(f: impl for<'b> FnOnce(Brand<'b>, Brand<'b>) -> R) -> R {
    f(Brand(PhantomData), Brand(PhantomData))
}

impl<'b, X> BrandedVec<'b, X> {
    pub fn new(brand: Brand<'b>) -> Self {
        BrandedVec { items: Vec::new(), _brand: brand, }
    }

    pub fn push(&mut self, x: X) -> Id<'b> {
        let id = Id(self.items.len(), PhantomData);
        self.items.push(x);
        id
    }

    pub fn get(&self, id: Id<'b>) -> Option<&X> {
        self.items.get(id.0)
    }
}

fn main() {
    with_brand(|one, two| {
        let mut long = BrandedVec::new(one);
        let mut short = BrandedVec::new(two);
        long.push('a');
        let id = long.push('b');
        short.push('c');
        assert!(short.get(id).is_none());
    });
    println!("an index issued by one vector was accepted by another, and was out of its range");
}
