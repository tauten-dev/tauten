//! Targets: Theorem C, generative brand (page 3)
//! Shows: the attack `c-brand-covariant` against an invariant marker.
//! Why: the compiler refuses the program.

use std::marker::PhantomData;

/// `invariant`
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
        BrandedVec {
            items: Vec::new(),
            _brand: brand,
        }
    }

    pub fn push(&mut self, x: X) -> Id<'b> {
        self.items.push(x);
        Id(self.items.len() - 1, PhantomData)
    }

    pub fn get(&self, id: Id<'b>) -> Option<&X> {
        self.items.get(id.0)
    }
}

fn main() {
    with_brand(|outer| {
        let mut long = BrandedVec::new(outer);
        long.push('a');
        let id = long.push('b');
        with_brand(|inner| {
            let mut short = BrandedVec::new(inner);
            short.push('c');
            // `id` belongs to `long`. By the invariant it is an index of the vector of its brand.
            assert!(short.get(id).is_none());
        });
    });
    println!("an index issued by one vector was accepted by another, and was out of its range");
}
