//! `main` under the proposals: it names the product and nothing else.
use sketch_proposed::{RawArgs, RawEnv, Status, Text, real::Real, run};
use std::process::ExitCode;
fn main() -> ExitCode {
    let args = RawArgs(std::env::args().skip(1).map(Text).collect());
    ExitCode::from(run::<sketch_batch::kernel::Batch>(&args, &RawEnv(vec![]), &mut Real::default()).unwrap_or(Status(2)).0)
}
