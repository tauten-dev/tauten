// A bound names the finite set of values that it used for each scalar type, and two bounds over two sets do not compare.
use tauten::design::*;
use tauten::design::verdict::{Coverage, Hash256};
pub fn compare(four: Hash256, all: Hash256) -> bool { Coverage::Bounded { size: 4, domain: four }.includes(&Coverage::Bounded { size: 1, domain: all }) }
