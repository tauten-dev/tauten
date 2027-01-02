//! Targets: Theorem C, generative brand (page 3)
//! Shows: two vectors with one brand, by cloning the vector: an index pushed to the copy is out
//!   of range in the original.
//! Why: the page forbids copying the `Brand`. The vector consumed it, and the derive of `Clone`
//!   on the vector copies the pair.

use std::marker::PhantomData;

/// `invariant, as it should be, and not cloneable by itself`
#[derive(Clone)]
struct Mark<'b>(PhantomData<fn(&'b ()) -> &'b ()>);
pub struct Brand<'b>(PhantomData<fn(&'b ()) -> &'b ()>);
#[derive(Clone, Copy)]
pub struct Id<'b>(usize, PhantomData<fn(&'b ()) -> &'b ()>);
#[derive(Clone)]
pub struct BrandedVec<'b, X> {
    items: Vec<X>,
    _brand: Mark<'b>,
}

pub fn with_brand<R>(f: impl for<'b> FnOnce(Brand<'b>) -> R) -> R {
    f(Brand(PhantomData))
}

impl<'b, X> BrandedVec<'b, X> {
    pub fn new(brand: Brand<'b>) -> Self {
        BrandedVec {
            items: Vec::new(),
            _brand: Mark(brand.0),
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
    with_brand(|brand| {
        let mut first = BrandedVec::new(brand);
        first.push('a');
        let mut second = first.clone();
        let id = second.push('b');
        assert!(first.get(id).is_none());
    });
    println!("an index of the brand's vector is out of the range of the brand's vector");
}
