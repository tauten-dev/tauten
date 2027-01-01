// E0308. The verdict on records as they were read.
use tauten::design::*;
use tauten::design::verdict::{Obligation, Plan, Record, Verdict, verdict};
pub fn judge(plan: &Plan, owed: &[Obligation], read: &[Record]) -> Verdict { verdict(plan, owed, read, &[]) }
