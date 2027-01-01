// A record counts once it fits a job of this run: its job, its key, its run or a cache that the run reads, its grant.
use tauten::design::*;
use tauten::design::verdict::{Found, Invalid, Obligation, Plan, ValidRecord, Verdict, validate, verdict};
pub fn judge(plan: &Plan, owed: &[Obligation], read: Vec<Found>) -> Result<Verdict, Invalid> {
    let records = read.into_iter().map(|r| validate(plan, r)).collect::<Result<Vec<ValidRecord>, _>>()?;
    Ok(verdict(plan, owed, &records, &[]))
}
