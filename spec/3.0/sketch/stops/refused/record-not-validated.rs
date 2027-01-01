// E0308. The verdict on records as they were read.
use tauten::design::*;
use tauten::design::verdict::{Found, Obligation, Plan, Verdict, verdict};
pub fn judge(plan: &Plan, owed: &[Obligation], read: &[Found]) -> Verdict { verdict(plan, owed, read, &[]) }
