//! Targets: C, generative brand (page 3)
//! Shows: two scopes with one lifetime.
//! Why: the function does not say that its argument works for every lifetime, so the caller chooses one for both.

use std::marker::PhantomData;

pub struct Brand<'b>(PhantomData<fn(&'b ()) -> &'b ()>);
#[derive(Clone, Copy)]
pub struct Id<'b>(usize, PhantomData<fn(&'b ()) -> &'b ()>);
pub struct BrandedVec<'b, X> {
    items: Vec<X>,
    _brand: Brand<'b>,
}

pub fn with_brand<'b, R>(f: impl FnOnce(Brand<'b>) -> R) -> R {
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
    with_brand(|first| {
        let mut long = BrandedVec::new(first);
        long.push('a');
        let id = long.push('b');
        with_brand(|second| {
            let mut short = BrandedVec::new(second);
            short.push('c');
            assert!(short.get(id).is_none());
        });
    });
    println!("an index issued by one vector was accepted by another, and was out of its range");
}
