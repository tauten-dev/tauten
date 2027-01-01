// A record counts once it fits a job of this run: its run, its job, its key, its base.
use tauten::design::*;
use tauten::design::verdict::{Invalid, Obligation, Plan, Record, ValidRecord, Verdict, validate, verdict};
pub fn judge(plan: &Plan, owed: &[Obligation], read: Vec<Record>) -> Result<Verdict, Invalid> {
    let records = read.into_iter().map(|r| validate(plan, r)).collect::<Result<Vec<ValidRecord>, _>>()?;
    Ok(verdict(plan, owed, &records, &[]))
}
