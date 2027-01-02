use std::path::{Path, PathBuf};
use std::process::ExitCode;

fn main() -> ExitCode {
    let mut args: Vec<String> = std::env::args().skip(1).collect();
    let mut repo: PathBuf = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../..");
    // For the tests: another tree of the same layout.
    if args.first().is_some_and(|a| a == "--root") && args.len() > 1 {
        repo = PathBuf::from(&args[1]);
        args.drain(..2);
    }
    let repo = repo.canonicalize().expect("the repository");
    let (write, strict) = match args.iter().map(String::as_str).collect::<Vec<_>>()[..] {
        [] => (true, false),
        ["--check"] => (false, false),
        ["--check", "--strict"] => (false, true),
        ["--pin", ref names @ ..] if !names.is_empty() => {
            return match spec_pages::formats::pin(&repo, names) {
                Ok(n) => {
                    println!("pages: {n} rows pinned; now run build.sh");
                    ExitCode::SUCCESS
                }
                Err(e) => {
                    println!("RED  {e}");
                    ExitCode::FAILURE
                }
            };
        }
        _ => {
            eprintln!("usage: build.sh [--check [--strict] | --pin NAME...]");
            return ExitCode::from(2);
        }
    };
    let report = spec_pages::run(&repo, write);
    for e in &report.errors {
        println!("RED  {e}");
    }
    for p in &report.not_converted {
        println!("not converted: {p}");
    }
    if strict {
        for o in &report.open {
            println!("open: {o}");
        }
        for o in &report.unbacked {
            println!("said, and no row carries it: {o}");
        }
        for o in &report.owed {
            println!("owed: {o}");
        }
        for o in &report.no_case {
            println!("unwitnessed: {o}");
        }
        for o in &report.no_issue {
            println!("open, and names no issue: {o}");
        }
    }
    println!(
        "pages: {} errors; {} pages not converted; {} regression rows whose new outcome nothing shows yet; \
         {} rows that nothing shows not to be empty; {} open rows without an issue; {} sentences that no row carries",
        report.errors.len(),
        report.not_converted.len(),
        report.owed.len(),
        report.no_case.len(),
        report.no_issue.len(),
        report.unbacked.len()
    );
    let complete = report.not_converted.is_empty() && report.owed.is_empty() && report.no_case.is_empty() && report.no_issue.is_empty();
    ExitCode::from(u8::from(!report.errors.is_empty() || (strict && !complete)))
}
