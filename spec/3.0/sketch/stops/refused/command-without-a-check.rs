// E0004. A second command was added, and nobody said what a run of it owes.
use tauten::design::*;
#[derive(Debug, PartialEq, Eq, Hash, Data)]
pub enum Command { Check, Repair }
pub struct Tool;
impl Kernel for Tool {
    type State = ();
    type Command = Command;
    type Event = Never;
    type Pass = Never;
    const ROOTS: &'static [Root] = &[];
    fn start(_: &Invocation) -> Start<Command> { Start::Run { command: Command::Repair, plan: Plan::default() } }
    fn owes(command: &Command) -> Owes { match command { Command::Check => Owes::APass } }
    fn decode(_: RawEvent) -> Option<Never> { None }
    fn init(_: &mut Issuer) {}
    fn step((): (), _: Input<Command, Never>) -> ((), Action<Never>) { ((), Action::Exit(Exit::Done)) }
}
