//! Targets: C, generative brand (page 3)
//! Shows: an index of an inner vector is accepted by the outer one.
//! Why: the marker `fn(&'b ())` lets a shorter lifetime stand for a longer one. It is not the marker of
//!   `c-brand-covariant`, and it is as wrong.

use std::marker::PhantomData;

pub struct Brand<'b>(PhantomData<fn(&'b ())>);
#[derive(Clone, Copy)]
pub struct Id<'b>(usize, PhantomData<fn(&'b ())>);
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

fn main() {
    with_brand(|outer| {
        let mut short = BrandedVec::new(outer);
        short.push('a');
        with_brand(|inner| {
            let mut long = BrandedVec::new(inner);
            long.push('b');
            let id = long.push('c');
            assert!(short.get(id).is_none());
        });
    });
    println!("an index issued by one vector was accepted by another, and was out of its range");
}
