// What only has to be there is a minimum without a record, and no engine is asked for one.
use tauten::design::*;
use tauten::design::verdict::{ClaimId, Minimum, Obligation};
pub fn there(claim: ClaimId) -> Obligation { Obligation { claim, minimum: Minimum::Structural } }
