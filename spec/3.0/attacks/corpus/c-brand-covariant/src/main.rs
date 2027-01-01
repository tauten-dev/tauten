//! Targets: Theorem C, generative brand (page 3)
//! Shows: an index of an outer vector is accepted by an inner one.
//! Why: `PhantomData<&'b ()>` lets a longer lifetime stand for a shorter one. Lifetimes are
//!   erased before the compiled form, so no fact can show it (page 3 and T14 say so), and the
//!   page does not say the marker has to be invariant.

use std::marker::PhantomData;

/// `the marker of an author who was told "carry the lifetime"`
pub struct Brand<'b>(PhantomData<&'b ()>);
#[derive(Clone, Copy)]
pub struct Id<'b>(usize, PhantomData<&'b ()>);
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
