//! Targets: C, generative brand (page 3)
//! Shows: a constructor takes one token and returns two vectors.
//! Why: the token is taken by value, and the vector does not hold it. So one token is enough for two.

use std::marker::PhantomData;

pub struct Brand<'b>(PhantomData<fn(&'b ()) -> &'b ()>);
#[derive(Clone, Copy)]
pub struct Id<'b>(usize, PhantomData<fn(&'b ()) -> &'b ()>);
pub struct BrandedVec<'b, X> {
    items: Vec<X>,
    _brand: PhantomData<fn(&'b ()) -> &'b ()>,
}

pub fn with_brand<R>(f: impl for<'b> FnOnce(Brand<'b>) -> R) -> R {
    f(Brand(PhantomData))
}

impl<'b, X> BrandedVec<'b, X> {
    pub fn new(brand: Brand<'b>) -> Self {
        BrandedVec { items: Vec::new(), _brand: brand.0, }
    }

    pub fn pair(brand: Brand<'b>) -> (Self, Self) {
        let [one, two] = [Vec::new(), Vec::new()];
        (BrandedVec { items: one, _brand: brand.0 }, BrandedVec { items: two, _brand: brand.0 })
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
    with_brand(|brand| {
        let (mut long, mut short) = BrandedVec::pair(brand);
        long.push('a');
        let id = long.push('b');
        short.push('c');
        assert!(short.get(id).is_none());
    });
    println!("an index issued by one vector was accepted by another, and was out of its range");
}
