//! `cargo tauten check`: runs the reader in the place of the compiler on a workspace, hands the facts to the rules, and prints what
//! they say. It decides nothing. Exit 0: every function of every kernel is accepted. 1: something is refused. 2: there is no
//! answer, because something could not be read or there was nothing to judge.
#![forbid(unsafe_code)]

mod run;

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

fn main() -> ExitCode {
    let Cargo::Tauten(Tauten { command: Command::Check(check) }) = Cargo::parse();
    match run::check(&check) {
        Ok(Answer::Accepted) => ExitCode::SUCCESS,
        Ok(Answer::Refused) => ExitCode::from(1),
        Ok(Answer::NothingJudged(_)) => ExitCode::from(2),
        Err(why) => {
            eprintln!("tauten: no answer: {why}");
            ExitCode::from(2)
        }
    }
}
