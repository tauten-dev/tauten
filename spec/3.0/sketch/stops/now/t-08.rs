// The header, the hash and the claim's name are the verdict's own; the facts use them.
use tauten::design::*;
use tauten::design::verdict::{ClaimId, Hash256, Header};
pub struct UnitFacts { pub header: Header, pub bodies: Vec<(ClaimId, Hash256)> }
