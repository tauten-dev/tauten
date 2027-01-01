// I-09: `Pool::new` needs an `Issuer`, which is minted in `main` (w03:114).
use tauten::{Action, Input, Kernel, pool::{Issuer, Pool}};
pub struct Store;
impl Kernel for Store {
    type State = Pool<u64>; type Command = (); type Event = ();
    fn init(issuer: &mut Issuer) -> Pool<u64> { Pool::new(issuer) }
    fn step(_: &Pool<u64>, _: Input<Self>) -> (Pool<u64>, Action) { todo!() }
}
