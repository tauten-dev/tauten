//! What a [`refined`](macro@crate::refined) type may wrap (`#336`).
//!
//! The predicate is checked once, in `try_new`. It stays true only if the value
//! cannot change behind a shared reference, and if every clone equals the original.
//! So the inner type must be [`Frozen`], at every depth.

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::ffi::OsString;
use std::rc::Rc;
use std::sync::Arc;

/// Keeps [`Frozen`] to the types listed here and to refined types.
#[doc(hidden)]
pub trait Sealed {}

/// A type without interior mutability whose `Clone`, if it has one, makes an equal
/// value. Implemented for the integers, `bool`, `char`, `str`, `String`,
/// `OsString` and `()`; for `Box`, `Rc`, `Arc`, `Option`, `Vec`, `VecDeque`,
/// `BTreeMap`, `BTreeSet`, arrays, slices, pairs, `&'static` references and
/// `Cow<'static, str>` of such types; and for every refined type. A project cannot
/// implement it for a type of its own.
#[diagnostic::on_unimplemented(
    message = "`{Self}` cannot be the inner type of `#[refined]`, or part of it: it is not `tauten::refine::Frozen`",
    label = "not `Frozen`",
    note = "interior mutability (`Cell`, `RefCell`, atomics, locks) or a `Clone` of the project's \
            own could change the value after `try_new` checked it"
)]
pub trait Frozen: Sealed {}

/// Fails to compile unless `T` is [`Frozen`].
#[doc(hidden)]
pub const fn assert_frozen<T: Frozen + ?Sized>() {}

macro_rules! frozen {
    ($([$($params:tt)*] $t:ty),* $(,)?) => {
        $(
            impl<$($params)*> Sealed for $t {}
            impl<$($params)*> Frozen for $t {}
        )*
    };
}

frozen!(
    [] u8, [] u16, [] u32, [] u64, [] u128, [] usize,
    [] i8, [] i16, [] i32, [] i64, [] i128, [] isize,
    [] bool, [] char, [] str, [] String, [] OsString, [] (),
    [T: Frozen + ?Sized] Box<T>,
    [T: Frozen + ?Sized] Rc<T>,
    [T: Frozen + ?Sized] Arc<T>,
    [T: Frozen + ?Sized] &'static T,
    [T: Frozen] Option<T>,
    [T: Frozen] Vec<T>,
    [T: Frozen] VecDeque<T>,
    [T: Frozen] BTreeSet<T>,
    [K: Frozen, V: Frozen] BTreeMap<K, V>,
    [T: Frozen] [T],
    [T: Frozen, const N: usize] [T; N],
    [A: Frozen, B: Frozen] (A, B),
    [] Cow<'static, str>,
);
