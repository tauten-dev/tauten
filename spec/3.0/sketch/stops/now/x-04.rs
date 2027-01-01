// One explorer for every kernel: it compares and hashes any state, and it alone copies one.
use tauten::design::*;
pub fn rests<K: Kernel, W: World + Clone>(inv: &Invocation, world: &W) -> Result<usize, Status> { explore::explore::<K, W>(inv, world, &[RawEvent::Tick], 12, 4, |_| {}) }
