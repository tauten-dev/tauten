//! Types for the rule of page 3 to be asked about, by `check.sh` here: what the library's macros write now, and beside it
//! what they or the library wrote before. The rule refuses each old form.
use std::marker::PhantomData;
use tauten::design::{Data, Explorer};

/// As the macros write it now. A copy goes through the constructor.
#[tauten::refined(|n: &u8| *n <= 9)]
#[derive(Debug, PartialEq, Eq, Hash, Data)]
pub struct Level(u8);

/// As `derive(Data)` wrote it before: the copy builds the value itself.
#[derive(Debug, PartialEq, Eq, Hash)]
pub struct OldLevel(u8);
impl OldLevel {
    pub fn try_new(inner: u8) -> Result<Self, tauten::Refused> { if inner <= 9 { Ok(Self(inner)) } else { Err(tauten::Refused) } }
}
impl Data for OldLevel {
    fn copy(&self, by: &Explorer) -> Self { match self { Self(part0) => Self(Data::copy(part0, by)) } }
}

/// The library's vector with a brand as it was before: it counts after the change, and a subtraction can stop there.
pub struct OldBrand<'b>(PhantomData<fn(&'b ()) -> &'b ()>);
#[derive(Debug, PartialEq, Eq)]
pub struct OldId<'b>(usize, PhantomData<fn(&'b ()) -> &'b ()>);
pub struct OldVec<'b, X>(Vec<X>, OldBrand<'b>);
pub fn with_old_brand<R>(f: impl for<'b> FnOnce(OldBrand<'b>) -> R) -> R { f(OldBrand(PhantomData)) }
impl<'b, X> OldVec<'b, X> {
    pub fn new(brand: OldBrand<'b>) -> Self { Self(Vec::new(), brand) }
    pub fn push(&mut self, x: X) -> OldId<'b> { self.0.push(x); OldId(self.0.len() - 1, PhantomData) }
}
