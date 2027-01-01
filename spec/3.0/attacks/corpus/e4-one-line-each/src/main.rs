//! Targets: Lists 1 and 2 of the fragment (page 2)
//! Shows: small functions that each stand on one line of the lists, as far as Rust allows one construct without another.
//! Why: a line that no program asks can be changed, and no outcome changes. `lines.sh` turns each line round and looks
//!   whether the answer about some program changes. What a function here does is not the point.
#![allow(clippy::all, clippy::pedantic, unused_variables, unreachable_code)]

use std::any::Any;
use std::borrow::Cow;
use std::cell::UnsafeCell;
use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet, BinaryHeap, HashMap, HashSet};
use std::marker::PhantomData;
use std::num::NonZero;
use std::ops::{RangeFrom, RangeInclusive};
use std::rc::Rc;
use std::sync::Arc;

// List 1. Numbers off the list, without a local that holds one.
pub fn float_to_int() -> u32 { 1.5f32 as u32 }
pub fn float_eq() -> bool { 1.5f32 == 2.5 }
pub fn float_ne() -> bool { 1.5f32 != 2.5 }
pub fn float_lt() -> bool { 1.5f32 < 2.5 }
pub fn float_le() -> bool { 1.5f32 <= 2.5 }
pub fn float_gt() -> bool { 1.5f32 > 2.5 }
pub fn float_ge() -> bool { 1.5f32 >= 2.5 }
// With a local, so the line of the type refuses them too.
pub fn int_to_float(x: u32) -> u32 { x as f32 as u32 }
pub fn float_to_float(x: f32) -> f64 { x as f64 }
pub fn float_add(x: f32, y: f32) -> f32 { x + y }
pub fn float_sub(x: f32, y: f32) -> f32 { x - y }
pub fn float_mul(x: f32, y: f32) -> f32 { x * y }
pub fn float_div(x: f32, y: f32) -> f32 { x / y }
pub fn float_rem(x: f32, y: f32) -> f32 { x % y }
pub fn float_neg(x: f32) -> f32 { -x }

// Unsafe code.
pub union Either {
    pub number: u32,
    pub bytes: [u8; 4],
}
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum Two {
    A = 0,
    B = 1,
}
pub fn union_made() -> Either { Either { number: 7 } }
pub fn union_read(e: Either) -> u32 { unsafe { e.number } }
pub fn transmuted(x: u32) -> [u8; 4] { unsafe { std::mem::transmute(x) } }
pub fn enum_made(x: u8) -> Two { unsafe { std::mem::transmute(x) } }
pub fn assembly() { unsafe { std::arch::asm!("") } }
pub fn raw_read(p: *const u32) -> u32 { unsafe { *p } }
pub fn raw_borrowed<'a>(p: *const u32) -> &'a u32 { unsafe { &*p } }
pub fn raw_made(x: &u32) { let _p = &raw const *x; }
pub fn raw_cast(p: *const u32) -> *const u8 { p as *const u8 }
pub fn raw_const(p: *mut u32) -> *const u32 { p as *const u32 }
pub fn raw_element(p: *const [u8; 4]) -> *const u8 { p as *const u8 }
pub fn raw_number(p: *const u8) -> usize { p as usize }
pub fn raw_from(x: usize) -> *const u8 { x as *const u8 }
pub fn raw_eq(p: *const u8, q: *const u8) -> bool { p == q }
thread_local! { static HERE: u32 = const { 7 }; }
pub fn thread_local_read() -> u32 { HERE.with(|h| *h) }

// Functions as values.
fn plain(x: u32) -> u32 { x }
pub fn pointer_made() { let _f: fn(u32) -> u32 = plain; }
pub fn pointer_of_closure() { let _f: fn(u32) -> u32 = |x| x; }
pub fn pointer_unsafe(f: fn(u32) -> u32) { let _f: unsafe fn(u32) -> u32 = f; }
pub fn pointer_number(f: fn(u32) -> u32) -> usize { f as usize }
pub fn pointer_raw(f: fn(u32) -> u32) -> *const () { f as *const () }
pub fn pointer_called(f: fn(u32) -> u32) -> u32 { f(7) }
pub fn async_closure() { let _f = async |x: u32| x; }
pub fn hidden_type(x: &u32) { let _a: &dyn Any = x; }

// Constructs that are allowed.
pub fn negate(x: i32) -> i32 { -x }
pub fn bits(x: u32, y: u32) -> u32 { (x ^ y) | (x & y) | (x << 1) | (x >> 1) }
pub fn repeat(x: u32) -> [u32; 3] { [x; 3] }
pub fn not(x: u32) -> u32 { !x }
pub fn ends(x: &[u32; 4]) -> u32 { let [a, .., b] = x; *a ^ *b }
pub fn rest(x: &[u32; 4]) -> &[u32] { let [_, rest @ ..] = x; rest }
pub fn unboxed(x: Box<u32>) -> u32 { *x }
pub fn twice_boxed(x: &Box<(u32, Box<u32>)>) -> u32 { *x.1 }
pub extern "C" fn no_unwind(x: u32) -> u32 { plain(x) }

// List 2. What a parameter may be.
pub fn a_float(_: f32) {}
pub fn a_raw(_: *const u8) {}
pub fn a_pointer(_: fn(u32) -> u32) {}
pub fn an_object(_: &dyn Any) {}
pub fn a_hashed_map(_: &HashMap<u8, u8>) {}
pub fn a_hashed_set(_: &HashSet<u8>) {}
pub fn a_cow(_: &Cow<'_, str>) {}
pub fn a_heap(_: &BinaryHeap<u8>) {}
pub fn an_rc(_: &Rc<u8>) {}
pub fn an_arc(_: &Arc<u8>) {}
pub fn a_range_from(_: &RangeFrom<u8>) {}
pub fn a_cell(_: &UnsafeCell<u8>) {}
pub fn a_map(_: &BTreeMap<u8, u8>) {}
pub fn a_set(_: &BTreeSet<u8>) {}
pub fn a_reverse(_: &Reverse<u8>) {}
pub fn an_ordering(_: &std::cmp::Ordering) {}
pub fn a_range(_: &std::ops::Range<u8>) {}
pub fn a_closed_range(_: &RangeInclusive<u8>) {}
pub fn a_nonzero(_: &NonZero<u8>) {}
pub fn a_phantom(_: &PhantomData<u8>) {}
pub fn an_option(_: &Option<u8>) {}
pub fn a_result(_: &Result<u8, u8>) {}
pub fn a_never(x: &!) {}
pub fn a_list(_: &Vec<u8>) {}
pub fn a_ring(_: &std::collections::VecDeque<u8>) {}
pub fn a_text(_: &String) {}
pub fn a_box(_: &Box<u8>) {}

fn main() {
    let x = 7u32;
    let of_numbers = float_to_int() == 1 && float_lt() && int_to_float(7) == 7 && negate(7) == -7 && repeat(7)[2] == 7;
    let of_memory = union_read(union_made()) == 7 && raw_read(&x) == 7 && enum_made(1) == Two::B && thread_local_read() == 7;
    let of_functions = pointer_called(plain) == 7 && ends(&[1, 2, 3, 4]) == 5 && rest(&[1, 2, 3, 4]).len() == 3;
    if of_numbers && of_memory && of_functions {
        println!("not shown: each function does what it says; most are refused for one line");
        std::process::exit(3);
    }
}
