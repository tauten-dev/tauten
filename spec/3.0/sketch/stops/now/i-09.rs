// The loop lends its issuer to `init`.
use tauten::design::*;
pub struct Store;
impl Kernel for Store {
    type State = Pool<u64>; type Command = (); type Event = Never; type Pass = Never;
    const ROOTS: &'static [Root] = &[];
    fn start(_: &Invocation) -> Start<()> { Start::Run { command: (), plan: Plan::default() } }
    fn owes(_: &()) -> Owes { Owes::Nothing { because: "it keeps a pool and ends" } }
    fn decode(_: RawEvent) -> Option<Never> { None }
    fn init(issuer: &mut Issuer) -> Pool<u64> { Pool::new(issuer) }
    fn step(s: Pool<u64>, _: Input<(), Never>) -> (Pool<u64>, Action<Never>) { (s, Action::Exit(Exit::Done)) }
}
