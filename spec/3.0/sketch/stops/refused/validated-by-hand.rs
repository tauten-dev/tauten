// E0451. A record called valid by whoever read it.
use tauten::design::*;
use tauten::design::verdict::{Found, ValidRecord};
pub fn valid(found: Found, by: RunId) -> ValidRecord { ValidRecord { found, by } }
