//! `cargo tauten check`: runs the reader in the place of the compiler on a workspace, hands the facts to the rules, and prints what
//! they say. Exit 0: every function of every kernel is accepted, and each that owes a law has one or a waiver. 1: something is
//! refused. 2: there is no answer, because something could not be read or there was nothing to judge.
//!
//! `cargo tauten test`: the same, and then hands each law to the verifier and what it wrote to the judge. Exit 0: the judge says
//! green. 1: red, and so is a verifier that did not finish. 2: as above.
//!
//! This program decides nothing: what is refused says `tauten-rules`, what a report shows `tauten-engines`, the colour `tauten-verdict`.
#![forbid(unsafe_code)]

mod build;
mod run;
mod test;

use clap::{Args, Parser, Subcommand};
use std::path::PathBuf;
use std::process::ExitCode;
use tauten_rules::Answer;

#[derive(Parser)]
#[command(name = "cargo", bin_name = "cargo")]
enum Cargo {
    /// The rules of tauten.
    #[command(version)]
    Tauten(Tauten),
}
#[derive(Args)]
struct Tauten {
    #[command(subcommand)]
    command: Command,
}
#[derive(Subcommand)]
enum Command {
    /// Is every function of every kernel free of effects, and made of listed functions, constructs and types only?
    Check(Check),
    /// And does every law hold for every input, as the verifier shows it?
    Test(Test),
}
#[derive(Args)]
pub struct Check {
    /// The manifest of the workspace
    #[arg(long, value_name = "PATH")]
    manifest_path: Option<PathBuf>,
    /// Where Cargo builds; the facts and the result are in `tauten` below it
    #[arg(long, value_name = "DIRECTORY")]
    target_dir: Option<PathBuf>,
    /// Handed to Cargo
    #[arg(long)]
    locked: bool,
    /// Handed to Cargo
    #[arg(long)]
    offline: bool,
}

#[derive(Args)]
pub struct Test {
    #[command(flatten)]
    check: Check,
    /// The verifier is stopped after this many seconds
    #[arg(long, value_name = "SECONDS", default_value_t = 60)]
    stop_after: u32,
}

fn main() -> ExitCode {
    let Cargo::Tauten(Tauten { command }) = Cargo::parse();
    let answer = match &command {
        Command::Check(check) => run::check(check),
        Command::Test(test) => test::test(test),
    };
    match answer {
        Ok(Answer::Accepted) => ExitCode::SUCCESS,
        Ok(Answer::Refused) => ExitCode::from(1),
        Ok(Answer::NothingJudged(_)) => ExitCode::from(2),
        Err(why) => {
            eprintln!("tauten: no answer: {why}");
            ExitCode::from(2)
        }
    }
}
