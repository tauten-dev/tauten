//! What the sweep fills the parameters of the library's types with. `Mark<N>` stands for the parameter with the number N, and
//! whatever a trait of the library makes of it is an `Out<N>` or a `Search<N>`. So a type of this crate that the compiler finds
//! in a field came from one argument, by itself or through an associated type, and it can be seen which.
//!
//! A type with a `Clone` has no `ToOwned` of its own, and a function that answers yes or no is a pattern already. So for a parameter
//! that has to be one of these there are `Copied<N>` and `Asked<N>`.
//!
//! Nothing here runs. The probe compiles it, for the types and the implementations (`probe/src/sweep.rs`).
#![feature(allocator_api, fn_traits, pattern, tuple_trait, unboxed_closures)]
#![allow(internal_features)]
extern crate alloc;
extern crate core;

use std::alloc::{AllocError, Allocator, AllocatorClone, Layout};
use std::borrow::Borrow;
use std::future::Future;
use std::hash::{BuildHasher, Hasher};
use std::marker::Tuple;
use std::io::{self, BufRead, Read, Write};
use std::ops::Deref;
use std::pin::Pin;
use std::ptr::NonNull;
use std::str::pattern::{Pattern, SearchStep, Searcher};
use std::task::{Context, Poll};

pub struct Mark<const N: usize>;
#[derive(Clone)]
pub struct Out<const N: usize>;
pub struct Search<'a, const N: usize>(&'a str);

/// A trait with an object, and a struct that can have one at its end.
pub trait Act {
    fn act(&self);
}
impl<const N: usize> Act for Mark<N> {
    fn act(&self) {}
}
pub struct Wrap<T: ?Sized>(pub u8, pub T);
pub type Object = dyn Act;

impl<const N: usize> Borrow<Mark<N>> for Out<N> {
    fn borrow(&self) -> &Mark<N> { &Mark }
}
impl<const N: usize> ToOwned for Mark<N> {
    type Owned = Out<N>;
    fn to_owned(&self) -> Out<N> { Out }
}
impl<const N: usize> Iterator for Mark<N> {
    type Item = Out<N>;
    fn next(&mut self) -> Option<Out<N>> { None }
}
impl<const N: usize> Iterator for Out<N> {
    type Item = u8;
    fn next(&mut self) -> Option<u8> { None }
}
impl<const N: usize> Future for Mark<N> {
    type Output = Out<N>;
    fn poll(self: Pin<&mut Self>, _: &mut Context<'_>) -> Poll<Out<N>> { Poll::Pending }
}
impl<const N: usize> Deref for Mark<N> {
    type Target = Out<N>;
    fn deref(&self) -> &Out<N> { &Out }
}
impl<const N: usize> Hasher for Out<N> {
    fn finish(&self) -> u64 { 0 }
    fn write(&mut self, _: &[u8]) {}
}
impl<const N: usize> BuildHasher for Mark<N> {
    type Hasher = Out<N>;
    fn build_hasher(&self) -> Out<N> { Out }
}
impl<const N: usize> Read for Mark<N> {
    fn read(&mut self, _: &mut [u8]) -> io::Result<usize> { Ok(0) }
}
impl<const N: usize> BufRead for Mark<N> {
    fn fill_buf(&mut self) -> io::Result<&[u8]> { Ok(&[]) }
    fn consume(&mut self, _: usize) {}
}
impl<const N: usize> Write for Mark<N> {
    fn write(&mut self, _: &[u8]) -> io::Result<usize> { Ok(0) }
    fn flush(&mut self) -> io::Result<()> { Ok(()) }
}
// SAFETY: it never hands out memory.
unsafe impl<const N: usize> Allocator for Mark<N> {
    fn allocate(&self, _: Layout) -> Result<NonNull<[u8]>, AllocError> { Err(AllocError) }
    unsafe fn deallocate(&self, _: NonNull<u8>, _: Layout) {}
}
impl<const N: usize> Pattern for Mark<N> {
    type Searcher<'a> = Search<'a, N>;
    fn into_searcher(self, text: &str) -> Search<'_, N> { Search(text) }
}
// SAFETY: it finds nothing, so it reports no index.
unsafe impl<'a, const N: usize> Searcher<'a> for Search<'a, N> {
    fn haystack(&self) -> &'a str { self.0 }
    fn next(&mut self) -> SearchStep { SearchStep::Done }
}

/// For a parameter that has to be cloned, hands out numbers, or is a function without an answer.
#[derive(Clone)]
pub struct Copied<const N: usize>;
impl<const N: usize> Iterator for Copied<N> {
    type Item = u16;
    fn next(&mut self) -> Option<u16> { None }
}
// SAFETY: it never hands out memory.
unsafe impl<const N: usize> Allocator for Copied<N> {
    fn allocate(&self, _: Layout) -> Result<NonNull<[u8]>, AllocError> { Err(AllocError) }
    unsafe fn deallocate(&self, _: NonNull<u8>, _: Layout) {}
}
// SAFETY: a copy hands out none either.
unsafe impl<const N: usize> AllocatorClone for Copied<N> {}
impl<const N: usize, A: Tuple> FnOnce<A> for Copied<N> {
    type Output = ();
    extern "rust-call" fn call_once(self, _: A) {}
}

/// For a parameter that is a function with the answer yes or no.
pub struct Asked<const N: usize>;
impl<const N: usize, A: Tuple> FnOnce<A> for Asked<N> {
    type Output = bool;
    extern "rust-call" fn call_once(self, _: A) -> bool { false }
}
impl<const N: usize, A: Tuple> FnMut<A> for Asked<N> {
    extern "rust-call" fn call_mut(&mut self, _: A) -> bool { false }
}
