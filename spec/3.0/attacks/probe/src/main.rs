//! The rules of the design pages, applied literally to one attack, by the compiler itself.
//!
//! This is a measuring instrument for the corpus and not a draft of the reader. It runs as the
//! workspace wrapper of Cargo, looks up the crate in `attacks.d/`, and writes what the page's rows
//! and rules say about it, with the compiled form of the functions concerned. README.md lists the
//! readings it had to choose where a page leaves one open.
//!
//! Cargo fixes its arguments, so `run.sh --rules old|new` reaches it as `ATTACKS_RULES`.
#![feature(rustc_private)]
extern crate rustc_abi;
extern crate rustc_driver;
extern crate rustc_hir;
extern crate rustc_infer;
extern crate rustc_interface;
extern crate rustc_middle;
extern crate rustc_span;
extern crate rustc_trait_selection;

mod graph;
mod lines;
mod rules;
mod step;
mod sweep;
mod types;
mod variants;

use rustc_driver::Compilation;
use rustc_interface::interface::{Compiler, Config};
use rustc_middle::ty::TyCtxt;
use std::fmt::Write as _;
use std::path::PathBuf;
use std::process::{Command, ExitCode};
use std::{env, fs};

/// One line of `attacks.d/<family>.tsv`, as far as the probe needs it.
pub struct Attack {
    pub query: String,
    pub show: Vec<String>,
}

fn attack(id: &str) -> Option<Attack> {
    let family = id.split('-').next()?;
    let table = PathBuf::from(env::var_os("ATTACKS_TABLES")?).join(format!("{family}.tsv"));
    let text = fs::read_to_string(table).ok()?;
    text.lines()
        .filter(|l| !l.starts_with('#'))
        .map(|l| l.split('\t').collect::<Vec<_>>())
        .find_map(|c| {
            (c.len() == 11 && c[0] == id).then(|| Attack {
                query: c[6].to_owned(),
                show: c[9].split(',').filter(|s| *s != "-").map(str::to_owned).collect(),
            })
        })
}

struct Probe {
    rules: rules::Rules,
    attack: Attack,
    out: PathBuf,
}

impl rustc_driver::Callbacks for Probe {
    fn config(&mut self, config: &mut Config) {
        // The source as written: no folding before the rows are read.
        config.opts.unstable_opts.mir_opt_level = Some(0);
    }

    fn after_analysis<'tcx>(&mut self, _: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        if tcx.dcx().has_errors().is_some() {
            return Compilation::Continue;
        }
        if env::var_os("ATTACKS_LINES").is_some() {
            let text = lines::report(|| rules::run(tcx, self.rules, &self.attack.query).0);
            fs::write(&self.out, text).expect("write the lines");
            return Compilation::Continue;
        }
        let (answer, why) = rules::run(tcx, self.rules, &self.attack.query);
        let mut text = String::new();
        writeln!(text, "query   {}\nanswer  {answer}", self.attack.query).unwrap();
        for line in why {
            writeln!(text, "        {line}").unwrap();
        }
        for name in &self.attack.show {
            for body in rules::bodies_named(tcx, name) {
                let mut mir = Vec::new();
                rustc_middle::mir::pretty::MirWriter::new(tcx)
                    .write_mir_fn(body, &mut mir)
                    .unwrap();
                let mir = String::from_utf8(mir).unwrap();
                let kept = mir.lines().filter(|l| {
                    let t = l.trim_start();
                    !t.starts_with("StorageLive") && !t.starts_with("StorageDead") && !t.starts_with("debug ")
                });
                writeln!(text, "\n{}", kept.collect::<Vec<_>>().join("\n")).unwrap();
            }
        }
        fs::write(&self.out, text).expect("write the account");
        Compilation::Continue
    }
}

/// An answer is there within this time, or the build is red: a rule that does not come to an end is a wrong rule.
fn limit() {
    let seconds = if env::var_os("ATTACKS_LINES").is_some() { 600 } else { 60 };
    std::thread::spawn(move || {
        std::thread::sleep(std::time::Duration::from_secs(seconds));
        eprintln!("the rules gave no answer about {} in {seconds} seconds", env::var("CARGO_PKG_NAME").unwrap_or_default());
        std::process::exit(2);
    });
}

/// `ATTACKS_SWEEP`: what sweep.sh asks. The crate is the one that the types of the library are filled from.
struct Sweep {
    out: PathBuf,
}

impl rustc_driver::Callbacks for Sweep {
    fn after_analysis<'tcx>(&mut self, _: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        if tcx.dcx().has_errors().is_none() {
            fs::write(&self.out, sweep::report(tcx)).expect("write the sweep");
        }
        Compilation::Continue
    }
}

struct Plain;
impl rustc_driver::Callbacks for Plain {}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().collect();
    if args.get(1).is_some_and(|a| a == "--variants") {
        for (kind, names) in variants::ALL {
            for name in *names {
                println!("{kind}\t{name}");
            }
        }
        return ExitCode::SUCCESS;
    }
    // Cargo calls `probe <rustc> <arguments>`.
    let mut args = args[1..].to_vec();
    let value = |flag: &str| {
        args.iter()
            .position(|a| a == flag)
            .and_then(|i| args.get(i + 1))
            .cloned()
    };
    let name = value("--crate-name");
    if name.is_none() || name.as_deref() == Some("___") || name.as_deref() == Some("build_script_build") {
        let status = Command::new(&args[0])
            .args(&args[1..])
            .status()
            .expect("run rustc");
        return ExitCode::from(status.code().unwrap_or(1) as u8);
    }
    let is_lib = value("--crate-type").is_some_and(|t| t != "bin");
    let found = env::var("CARGO_PKG_NAME")
        .ok()
        .and_then(|id| Some((attack(&id)?, id)));
    // `lib:` in front of a query asks it of the package's library and not of its binary.
    let probe = found.and_then(|(mut attack, id)| {
        let wants_lib = attack.query.starts_with("lib:");
        if wants_lib != is_lib {
            return None;
        }
        attack.query = attack.query.trim_start_matches("lib:").to_owned();
        let out = PathBuf::from(env::var_os("PROBE_OUT")?).join(format!("{id}.txt"));
        let rules = match env::var("ATTACKS_RULES").as_deref() {
            Ok("old") => rules::Rules::Old,
            Ok("new") => rules::Rules::New,
            other => panic!("ATTACKS_RULES is `old` or `new`, not {other:?}"),
        };
        Some(Probe { rules, attack, out })
    });
    let sysroot = Command::new(&args[0])
        .args(["--print", "sysroot"])
        .output()
        .expect("sysroot");
    args.push("--sysroot".to_owned());
    args.push(String::from_utf8(sysroot.stdout).unwrap().trim().to_owned());
    args.push("-Zalways-encode-mir".to_owned());
    if let Some(out) = env::var_os("ATTACKS_SWEEP") {
        limit();
        let out = PathBuf::from(out);
        return rustc_driver::catch_with_exit_code(|| rustc_driver::run_compiler(&args, &mut Sweep { out }));
    }
    rustc_driver::catch_with_exit_code(|| match probe {
        Some(mut probe) => {
            limit();
            rustc_driver::run_compiler(&args, &mut probe)
        }
        None => rustc_driver::run_compiler(&args, &mut Plain),
    })
}
