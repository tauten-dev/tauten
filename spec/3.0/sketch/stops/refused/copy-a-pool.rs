// E0277. Two pools that accept one handle.
use tauten::design::*;
pub fn two(p: &Pool<u64>) -> Pool<u64> { Pool::clone(p) }
