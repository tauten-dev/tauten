//! Targets: C, generative brand (page 3)
//! Shows: a function beside the scope makes a second token of a brand.
//! Why: the token has no clone, and a struct expression does as well.

use std::marker::PhantomData;

pub struct Brand<'b>(PhantomData<fn(&'b ()) -> &'b ()>);
#[derive(Clone, Copy)]
pub struct Id<'b>(usize, PhantomData<fn(&'b ()) -> &'b ()>);
pub struct BrandedVec<'b, X> {
    items: Vec<X>,
    _brand: Brand<'b>,
}

pub fn with_brand<R>(f: impl for<'b> FnOnce(Brand<'b>) -> R) -> R {
    f(Brand(PhantomData))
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

pub fn again<'b, X>(_: &BrandedVec<'b, X>) -> Brand<'b> {
    Brand(PhantomData)
}

fn main() {
    with_brand(|brand| {
        let mut long = BrandedVec::new(brand);
        let mut short = BrandedVec::new(again(&long));
        long.push('a');
        let id = long.push('b');
        short.push('c');
        assert!(short.get(id).is_none());
    });
    println!("an index issued by one vector was accepted by another, and was out of its range");
}
