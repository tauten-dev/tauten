//! Targets: C, generative brand (page 3)
//! Shows: one vector for each scope, and indexes that only it issues.
//! Why: the opposite direction: the brand as the page describes it has to pass.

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

fn main() {
    with_brand(|brand| {
        let mut list = BrandedVec::new(brand);
        let ids = ['a', 'b', 'c'].map(|x| list.push(x));
        assert!(ids.iter().all(|id| list.get(*id).is_some()));
    });
    println!("not shown: every index is in the range of its vector");
    std::process::exit(3);
}
