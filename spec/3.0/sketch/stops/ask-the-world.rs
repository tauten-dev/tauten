// X-01: the predicate of 05:56, whose body the page leaves out. What was there before is in no field.
use tauten::{Config, named_only::{Bytes, Store}};
pub fn old(c: &Config<Store>) -> &Bytes { &c.old }
