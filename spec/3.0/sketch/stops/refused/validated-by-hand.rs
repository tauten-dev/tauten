// E0423. A record called valid by whoever read it.
use tauten::design::*;
use tauten::design::verdict::{Record, ValidRecord};
pub fn valid(r: Record) -> ValidRecord { ValidRecord(r) }
