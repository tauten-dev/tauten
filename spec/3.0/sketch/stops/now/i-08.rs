// A kernel that keeps records in a pool: the state moves through the step.
use tauten::design::*;
#[derive(Debug, PartialEq, Eq, Hash, Data)]
pub struct State { pub records: Pool<u64>, pub last: Option<Handle<u64>> }
pub fn step(mut s: State, n: u64) -> (State, Action<Never>) {
    if let Some(old) = s.last.take() { s.records.remove(&old); }
    s.last = Some(s.records.insert(n));
    (s, Action::Wait(Wait::for_user(&[])))
}
