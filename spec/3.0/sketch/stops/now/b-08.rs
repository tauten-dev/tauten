// The status of a run in a model, beside the number that the real process left.
use tauten::design::*;
pub fn same<K: Kernel>(inv: &Invocation, model: &mut impl World, real: u8) -> bool { drive::<K>(inv, model).number() == real }
pub fn seen(all: &mut std::collections::HashSet<Status>, s: Status) -> bool { !all.insert(s) }
