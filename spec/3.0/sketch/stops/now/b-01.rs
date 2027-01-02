// `--help` ends before anything is opened, and a bad argument with the usage.
use tauten::design::*;
pub fn start(inv: &Invocation) -> Start<()> {
    match inv.args.iter().map(String::as_str).collect::<Vec<_>>()[..] {
        ["--help"] => Start::End(End::Told("usage: tool check\n".into())),
        ["check"] => Start::Run { command: (), plan: Plan::default() },
        _ => Start::End(End::Usage("usage: tool check\n".into())),
    }
}
