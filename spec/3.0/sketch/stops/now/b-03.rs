// From the arguments to the product's own command.
use tauten::design::*;
pub struct Check { pub policy: RelPath }
pub fn start(inv: &Invocation) -> Start<Check> {
    match inv.args.iter().position(|a| a == "--policy").and_then(|n| RelPath::try_new(inv.args.get(n + 1)?.as_str()).ok()) {
        Some(policy) => Start::Run { command: Check { policy }, plan: Plan(vec![Open::root(0)]) },
        None => Start::End(End::Usage("--policy needs a file\n".into())),
    }
}
