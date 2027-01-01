//! What a [`refined`](macro@crate::refined) type may wrap (`#336`).
//!
//! The predicate is checked once, in `try_new`. It stays true only if the value
//! cannot change behind a shared reference, if every clone equals the original, and if
//! `.len()` means the same each time. So the inner type must be [`Frozen`], at every
//! depth, and `.len()` in a predicate is always [`Length::len`].

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::ffi::{OsStr, OsString};
use std::net::{IpAddr, Ipv4Addr, Ipv6Addr, SocketAddr};
use std::num::NonZero;
use std::path::{Path, PathBuf};
use std::rc::Rc;
use std::sync::Arc;
use std::time::Duration;

/// Cannot be named outside this module, so nobody else can implement [`Frozen`] or
/// [`Length`].
mod private {
    pub trait Sealed {}
}
use private::Sealed;

/// A type without interior mutability whose `Clone`, if it has one, makes an equal
/// value. Implemented for these standard types only:
///
/// - the integers and their `NonZero`, `bool`, `char`, `()`, `Duration`, and the
///   addresses of `std::net`;
/// - `str`, `String`, `OsStr`, `OsString`, `Path`, `PathBuf`;
/// - `Box`, `Rc`, `Arc`, `Option`, `Result`, `Vec`, `VecDeque`, `BTreeMap`, `BTreeSet`,
///   arrays, slices, tuples of up to twelve, `&'static` references and
///   `Cow<'static, _>` of `str` and slices, if what they hold is `Frozen`.
///
/// A project cannot implement it, and a refined type is not `Frozen` either: whatever the
/// macro could write to say so, a project could write for a type with a `Cell` inside.
#[diagnostic::on_unimplemented(
    message = "`{Self}` cannot be the inner type of `#[refined]`, or part of it: it is not `tauten::refine::Frozen`",
    label = "not `Frozen`",
    note = "only standard types are: interior mutability (`Cell`, `RefCell`, atomics, locks) or a \
            `Clone` of the project's own could change the value after `try_new` checked it"
)]
pub trait Frozen: Sealed {}

/// Fails to compile unless `T` is [`Frozen`].
#[doc(hidden)]
pub const fn assert_frozen<T: Frozen + ?Sized>() {}

/// What `.len()` and `.is_empty()` mean in a predicate. The macro calls this trait by its
/// full path, so a method of the same name that a project adds to a standard type has no
/// effect. Implemented for the [`Frozen`] types that have a length.
#[diagnostic::on_unimplemented(
    message = "`{Self}` has no length that a `#[refined]` predicate can use",
    label = "`.len()` and `.is_empty()` need a standard string or collection"
)]
pub trait Length: Sealed {
    fn len(&self) -> usize;

    fn is_empty(&self) -> bool {
        self.len() == 0
    }
}

macro_rules! frozen {
    ($([$($params:tt)*] $t:ty $(, $len:expr)?;)*) => {
        $(
            impl<$($params)*> Sealed for $t {}
            impl<$($params)*> Frozen for $t {}
            frozen!(@length [$($params)*] $t $(, $len)?);
        )*
    };
    (@length [$($params:tt)*] $t:ty) => {};
    (@length [$($params:tt)*] $t:ty, $len:expr) => {
        impl<$($params)*> Length for $t {
            fn len(&self) -> usize {
                let len: fn(&Self) -> usize = $len;
                len(self)
            }
        }
    };
}

frozen!(
    [] u8; [] u16; [] u32; [] u64; [] u128; [] usize;
    [] i8; [] i16; [] i32; [] i64; [] i128; [] isize;
    [] NonZero<u8>; [] NonZero<u16>; [] NonZero<u32>; [] NonZero<u64>; [] NonZero<u128>;
    [] NonZero<usize>;
    [] NonZero<i8>; [] NonZero<i16>; [] NonZero<i32>; [] NonZero<i64>; [] NonZero<i128>;
    [] NonZero<isize>;
    [] bool; [] char; [] (); [] Duration;
    [] IpAddr; [] Ipv4Addr; [] Ipv6Addr; [] SocketAddr;
    [] Path; [] PathBuf;
    [] str, str::len;
    [] String, String::len;
    [] OsStr, OsStr::len;
    [] OsString, |s| OsStr::len(s);
    [] Cow<'static, str>, |s| str::len(s);
    [T: Frozen + Clone] Cow<'static, [T]>, |s| <[T]>::len(s);
    [T: Frozen] Option<T>;
    [T: Frozen, E: Frozen] Result<T, E>;
    [T: Frozen] Vec<T>, Vec::len;
    [T: Frozen] VecDeque<T>, VecDeque::len;
    [T: Frozen] BTreeSet<T>, BTreeSet::len;
    [K: Frozen, V: Frozen] BTreeMap<K, V>, BTreeMap::len;
    [T: Frozen] [T], <[T]>::len;
    [T: Frozen, const N: usize] [T; N], |_| N;
    [A: Frozen, B: Frozen] (A, B);
    [A: Frozen, B: Frozen, C: Frozen] (A, B, C);
    [A: Frozen, B: Frozen, C: Frozen, D: Frozen] (A, B, C, D);
    [A: Frozen, B: Frozen, C: Frozen, D: Frozen, E: Frozen] (A, B, C, D, E);
    [A: Frozen, B: Frozen, C: Frozen, D: Frozen, E: Frozen, F: Frozen] (A, B, C, D, E, F);
    [A: Frozen, B: Frozen, C: Frozen, D: Frozen, E: Frozen, F: Frozen, G: Frozen]
        (A, B, C, D, E, F, G);
    [A: Frozen, B: Frozen, C: Frozen, D: Frozen, E: Frozen, F: Frozen, G: Frozen, H: Frozen]
        (A, B, C, D, E, F, G, H);
    [A: Frozen, B: Frozen, C: Frozen, D: Frozen, E: Frozen, F: Frozen, G: Frozen, H: Frozen,
     I: Frozen] (A, B, C, D, E, F, G, H, I);
    [A: Frozen, B: Frozen, C: Frozen, D: Frozen, E: Frozen, F: Frozen, G: Frozen, H: Frozen,
     I: Frozen, J: Frozen] (A, B, C, D, E, F, G, H, I, J);
    [A: Frozen, B: Frozen, C: Frozen, D: Frozen, E: Frozen, F: Frozen, G: Frozen, H: Frozen,
     I: Frozen, J: Frozen, K: Frozen] (A, B, C, D, E, F, G, H, I, J, K);
    [A: Frozen, B: Frozen, C: Frozen, D: Frozen, E: Frozen, F: Frozen, G: Frozen, H: Frozen,
     I: Frozen, J: Frozen, K: Frozen, L: Frozen] (A, B, C, D, E, F, G, H, I, J, K, L);
);

/// Pointers have the length of what they point to, if it has one.
macro_rules! frozen_pointers {
    ($($t:ty),*) => {$(
        impl<T: Frozen + ?Sized> Sealed for $t {}
        impl<T: Frozen + ?Sized> Frozen for $t {}
        impl<T: Frozen + Length + ?Sized> Length for $t {
            fn len(&self) -> usize {
                T::len(self)
            }
        }
    )*};
}

frozen_pointers!(Box<T>, Rc<T>, Arc<T>, &'static T);
