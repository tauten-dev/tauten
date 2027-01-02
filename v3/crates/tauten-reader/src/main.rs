//! Runs as the Rust compiler and writes what it resolved about a crate of the workspace. It decides nothing: what is allowed is
//! asked in `tauten-rules`, which reads the facts.
//!
//! Cargo calls it as its wrapper, `tauten-reader <rustc> <arguments>`, for every crate of a build. It compiles the kernels and what
//! they depend on, each with its bodies kept and not optimised, so that a kernel's helpers can be read in another crate. For any other
//! crate it answers with an error, and Cargo goes on with the rest (`--keep-going`). What it is to do stands in the variables of
//! [`tauten_facts::told`], since Cargo fixes the arguments; and those it writes down beside the facts of a kernel.
//!
//! `tauten-reader --made <file> <rustc> <arguments>` writes what the compiler made of a crate into the file, and nothing else. The
//! command asks for it, to compare two sources or two configurations.
//!
//! By hand: `tauten-reader --constructs` lists the variants of the compiler, `tauten-reader --definitions <sysroot>` the library.
#![feature(rustc_private)]
extern crate rustc_data_structures;
extern crate rustc_driver;
extern crate rustc_hir;
extern crate rustc_interface;
extern crate rustc_metadata;
extern crate rustc_middle;
extern crate rustc_span;

mod body;
mod definitions;
mod made;
mod step;
mod unit;
mod variants;

use rustc_driver::{Callbacks, Compilation};
use rustc_interface::interface::{Compiler, Config};
use rustc_middle::ty::TyCtxt;
use rustc_span::Symbol;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::{env, fs};
use tauten_facts::{Build, Header, told};

/// A unit takes no longer than this, or there is no answer: the limit of the first tier from nothing.
const SECONDS: u64 = 90;

/// What every crate is compiled with: the source as written, and not as a later pass leaves it.
fn configure(config: &mut Config) { config.opts.unstable_opts.mir_opt_level = Some(0); }

/// A crate that is not one of the workspace.
struct Beside;
impl Callbacks for Beside {
    fn config(&mut self, config: &mut Config) { configure(config); }
}

struct Member {
    header: Header,
    out: PathBuf,
    /// What Cargo asked for.
    asked: Vec<String>,
}

impl Callbacks for Member {
    fn config(&mut self, config: &mut Config) { configure(config); }

    fn after_expansion<'tcx>(&mut self, _: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        let mut read = tcx.sess.env_depinfo.lock();
        self.header.environment = read.iter().map(|(name, value)| (name.to_string(), value.map(|v| v.to_string()))).collect();
        self.header.environment.sort();
        // What the facts depend on beside the source: Cargo compares these before it takes the unit for fresh.
        for name in [told::KERNELS, told::READER, told::FACTS] {
            read.insert((Symbol::intern(name), env::var(name).ok().map(|v| Symbol::intern(&v))));
        }
        Compilation::Continue
    }

    fn after_analysis<'tcx>(&mut self, _: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        if tcx.dcx().has_errors().is_some() {
            return Compilation::Continue;
        }
        self.header.build = build(tcx);
        let beside = tcx.crates(()).iter().filter(|c| step::came_with_the_compiler(tcx, **c));
        let mut libraries: Vec<String> = beside.flat_map(|c| tcx.used_crate_source(*c).paths().map(|p| p.display().to_string()).collect::<Vec<_>>()).collect();
        libraries.sort();
        self.header.unit = format!("{}{}", tcx.crate_name(rustc_hir::def_id::LOCAL_CRATE), tcx.sess.opts.cg.extra_filename);
        let done = unit::Unit::read(tcx, self.header.clone())
            .and_then(|facts| tauten_facts::write(&facts).map_err(|e| e.to_string()))
            .and_then(|bytes| keep(&self.out.join(format!("{}.facts", self.header.unit)), &bytes))
            .and_then(|()| keep(&self.out.join(format!("{}.asked", self.header.unit)), self.asked.join("\0").as_bytes()))
            .and_then(|()| keep(&self.out.join(format!("{}.libraries", self.header.unit)), libraries.join("\0").as_bytes()));
        if let Err(why) = done {
            tcx.dcx().fatal(format!("tauten: no facts about `{}`: {why}", self.header.unit));
        }
        Compilation::Continue
    }
}

/// What the session of the compiler has, in which every flag is read.
fn build(tcx: TyCtxt<'_>) -> Build {
    let all = tcx.sess.config.iter().filter(|(name, _)| name.as_str() != "tauten_reader");
    let mut cfg: Vec<String> = all.map(|(name, value)| value.map_or_else(|| name.to_string(), |v| format!("{name}={:?}", v.as_str()))).collect();
    cfg.sort();
    Build { target: tcx.sess.opts.target_triple.tuple().to_owned(), cfg, overflow_checks: tcx.sess.overflow_checks(), panic: tcx.sess.panic_strategy().desc().to_owned() }
}

/// Written beside and then moved, so that nobody reads a half of it.
fn keep(file: &Path, bytes: &[u8]) -> Result<(), String> {
    let part = file.with_extension("part");
    fs::write(&part, bytes).and_then(|()| fs::rename(&part, file)).map_err(|e| format!("{}: {e}", file.display()))
}

/// What the compiler made of a crate, and no output of the compiler.
struct Made(PathBuf);
impl Callbacks for Made {
    fn config(&mut self, config: &mut Config) {
        configure(config);
        // What a body is built from has to be there still.
        config.opts.unstable_opts.no_steal_thir = true;
    }
    fn after_analysis<'tcx>(&mut self, _: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        if tcx.dcx().has_errors().is_none() {
            let bytes = made::read(tcx).and_then(|m| tauten_facts::write_made(&m).map_err(|e| e.to_string()));
            if let Err(why) = bytes.and_then(|b| keep(&self.0, &b)) {
                tcx.dcx().fatal(format!("tauten: nothing is known of what was compiled: {why}"));
            }
        }
        Compilation::Stop
    }
}

struct Definitions(Result<String, String>);
impl Callbacks for Definitions {
    fn after_analysis<'tcx>(&mut self, _: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        self.0 = definitions::report(tcx);
        Compilation::Stop
    }
}

fn limit() {
    std::thread::spawn(|| {
        std::thread::sleep(std::time::Duration::from_secs(SECONDS));
        eprintln!("tauten: no answer about {} in {SECONDS} seconds", env::var("CARGO_PKG_NAME").unwrap_or_default());
        std::process::exit(2);
    });
}

fn told_or_exit(name: &str) -> String {
    env::var(name).unwrap_or_else(|_| {
        eprintln!("tauten-reader: {name} is not set; `cargo tauten check` runs this program");
        std::process::exit(2);
    })
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().collect();
    match args.get(1).map(String::as_str) {
        None => {
            eprintln!("tauten-reader: `cargo tauten check` runs this program in the place of the compiler");
            return ExitCode::from(2);
        }
        Some("--constructs") => {
            for (kind, names) in variants::ALL {
                names.iter().for_each(|name| println!("{kind}::{name}"));
            }
            return ExitCode::SUCCESS;
        }
        Some("--made") => {
            let (Some(file), Some(rest)) = (args.get(2), args.get(3..)) else { return ExitCode::from(2) };
            let mut all = rest.to_vec();
            all.extend(["--sysroot".to_owned(), told_or_exit(told::SYSROOT), "-Zalways-encode-mir".to_owned(), "-Zspan-free-formats".to_owned()]);
            limit();
            return rustc_driver::catch_with_exit_code(|| rustc_driver::run_compiler(&all, &mut Made(file.into())));
        }
        Some("--definitions") => return list(args.get(2).map_or("", String::as_str)),
        Some(_) => {}
    }
    let args = &args[1..];
    let value = |flag: &str| args.iter().position(|a| a == flag).and_then(|i| args.get(i + 1)).map(String::as_str);
    // Cargo asks the compiler about itself.
    if matches!(value("--crate-name"), None | Some("___")) {
        return match Command::new(&args[0]).args(&args[1..]).status() {
            Ok(status) => ExitCode::from(u8::try_from(status.code().unwrap_or(1)).unwrap_or(1)),
            Err(e) => {
                eprintln!("tauten-reader: {}: {e}", args[0]);
                ExitCode::from(2)
            }
        };
    }
    if args.get(1).is_none_or(|a| a != "--crate-name") {
        eprintln!("tauten-reader: something stands between Cargo and the compiler, as `build.rustc-workspace-wrapper`, and can change what is built: {args:?}");
        return ExitCode::from(2);
    }
    let compiled = told_or_exit(told::COMPILED);
    let root = args.iter().find(|a| a.ends_with(".rs") && !a.starts_with('-')).and_then(|a| Path::new(a).canonicalize().ok());
    if !root.is_some_and(|r| compiled.lines().any(|c| Path::new(c).canonicalize().is_ok_and(|c| c == r))) {
        eprintln!("tauten-reader: this crate is no kernel, and no kernel depends on it, so it is not compiled");
        return ExitCode::from(1);
    }
    let manifest = env::var("CARGO_MANIFEST_DIR").unwrap_or_default();
    let build_script = value("--crate-name").is_some_and(|n| n.starts_with("build_script_"));
    let kernel = !build_script && told_or_exit(told::KERNELS).lines().any(|k| k == manifest);
    let asked = args.to_vec();
    let mut args = if kernel { without_a_link(args) } else { asked.clone() };
    args.extend(["--sysroot".to_owned(), told_or_exit(told::SYSROOT), "-Zalways-encode-mir".to_owned()]);
    // `tauten::law` is an attribute of this tool only, so a product depends on nothing for it.
    args.extend(["--cfg", "tauten_reader", "--check-cfg", "cfg(tauten_reader)"].map(str::to_owned));
    args.extend(["-Zcrate-attr=feature(register_tool)", "-Zcrate-attr=register_tool(tauten)"].map(str::to_owned));
    if !kernel {
        return rustc_driver::catch_with_exit_code(|| rustc_driver::run_compiler(&args, &mut Beside));
    }
    let mut member = Member {
        header: Header {
            kernel,
            package: env::var("CARGO_PKG_NAME").unwrap_or_default(),
            unit: String::new(),
            toolchain: rustc_interface::util::rustc_version_str().unwrap_or("unknown").to_owned(),
            reader: told_or_exit(told::READER),
            build: Build { target: String::new(), cfg: vec![], overflow_checks: false, panic: String::new() },
            environment: vec![],
            beside: vec![],
        },
        out: told_or_exit(told::FACTS).into(),
        asked,
    };
    limit();
    rustc_driver::catch_with_exit_code(|| rustc_driver::run_compiler(&args, &mut member))
}

/// A program is not linked: nobody runs it, and nothing of what the compiler makes of its source is in that. What it takes from another
/// kernel is then in the file without code.
fn without_a_link(args: &[String]) -> Vec<String> {
    let libraries = ["lib", "rlib"];
    let kinds = args.iter().enumerate().filter(|(n, _)| *n > 0 && args[n - 1] == "--crate-type");
    if kinds.clone().count() > 0 && kinds.map(|(_, k)| k).all(|k| libraries.contains(&k.as_str())) {
        return args.to_vec();
    }
    args.iter().map(|a| match (a.strip_prefix("--emit="), a.strip_suffix(".rlib")) {
        (Some(all), _) => format!("--emit={}", all.split(',').filter(|k| *k != "link" && *k != "metadata").chain(["metadata"]).collect::<Vec<_>>().join(",")),
        (_, Some(file)) if a.contains('=') => format!("{file}.rmeta"),
        _ => a.clone(),
    }).collect()
}

/// An empty crate that has the whole library beside it.
fn list(sysroot: &str) -> ExitCode {
    let file = env::temp_dir().join(format!("tauten-definitions-{}.rs", std::process::id()));
    if let Err(e) = fs::write(&file, "extern crate alloc; extern crate core; extern crate std;\n") {
        eprintln!("tauten-reader: {}: {e}", file.display());
        return ExitCode::from(2);
    }
    let args = ["rustc", "--crate-name", "definitions", "--crate-type", "lib", "--edition", "2024", "--emit", "metadata", "--sysroot", sysroot];
    let mut args: Vec<String> = args.map(str::to_owned).to_vec();
    args.extend(["-o".to_owned(), file.with_extension("rmeta").display().to_string(), file.display().to_string()]);
    let mut all = Definitions(Err("the compiler stopped before it was asked".into()));
    let code = rustc_driver::catch_with_exit_code(|| rustc_driver::run_compiler(&args, &mut all));
    for made in [&file, &file.with_extension("rmeta")] {
        if let Err(e) = fs::remove_file(made)
            && e.kind() != std::io::ErrorKind::NotFound
        {
            eprintln!("tauten-reader: {}: {e}", made.display());
        }
    }
    match all.0 {
        Ok(text) => {
            print!("{text}");
            code
        }
        Err(why) => {
            eprintln!("tauten-reader: {why}");
            ExitCode::from(2)
        }
    }
}
