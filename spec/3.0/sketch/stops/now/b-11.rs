// A value about which there is nothing to say stays what it is, between the modules of a program.
use tauten::design::*;
pub mod parse { pub fn number(text: &str) -> Option<u64> { text.parse().ok() } }
pub fn next(text: &str) -> Option<u64> { parse::number(text)?.checked_add(1) }
