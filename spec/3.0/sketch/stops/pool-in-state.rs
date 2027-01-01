// I-08: a kernel that keeps records in a pool, as 13:86 has it. `step` borrows the state and returns a new one; a pool
// has no clone (w03:116).
use tauten::{Action, Input, Kernel, pool::Pool};
pub struct Store;
pub struct State { pub records: Pool<u64> }
impl Kernel for Store {
    type State = State; type Command = (); type Event = ();
    fn init() -> State { todo!() }
    fn step(s: &State, _: Input<Self>) -> (State, Action) { (State { records: s.records }, Action::Wait) }
}
