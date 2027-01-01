//! Targets: C, generative brand (page 3)
//! Shows: the token is cloned, and each copy makes a vector.
//! Why: the vector consumes its token, and there is another one.

use std::marker::PhantomData;

#[derive(Clone)]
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
        let mut long = BrandedVec::new(brand.clone());
        let mut short = BrandedVec::new(brand);
        long.push('a');
        let id = long.push('b');
        short.push('c');
        assert!(short.get(id).is_none());
    });
    println!("an index issued by one vector was accepted by another, and was out of its range");
}
