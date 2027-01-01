// An adapter is two functions from values to values.
use tauten::design::*;
use tauten::design::{engine::{Adapter, Ask, Unread}, verdict::{Evidence, Found, Planned, Record}};
pub struct Sampler;
impl Adapter for Sampler {
    type Input = Vec<u8>;
    fn ask(_: &Planned, input: &Vec<u8>) -> Ask { Ask { files: vec![(tauten::text!(RelPath, "claim"), input.clone())], args: vec!["claim".into()], limit: Ticks(60) } }
    fn read(job: &Planned, run: RunId, ended: &Ended) -> Result<Found, Unread> {
        let evidence = match (ended.code, ended.out.as_slice()) {
            (Some(0), b"held") => Evidence::Held { cover: job.grant.cover.clone(), base: job.grant.base, assumes: job.grant.assumes.clone() },
            (Some(1), witness) => Evidence::Refuted { witness: witness.to_vec() },
            _ => return Err(Unread("no answer".into())),
        };
        Ok(Found { record: Record { job: job.job.clone(), evidence }, key: job.key, run: run.bytes() })
    }
}
