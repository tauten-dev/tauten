#![feature(rustc_private)]

extern crate rustc_ast;
extern crate rustc_driver;
extern crate rustc_hir;
extern crate rustc_interface;
extern crate rustc_middle;
extern crate rustc_session;
extern crate rustc_span;

mod extract;
mod pure_lean;
mod structure_extract;

use std::env;
use std::path::PathBuf;
use std::process::{Command, ExitCode};

use rustc_driver::{Callbacks, Compilation};
use rustc_interface::interface::{Compiler, Config};
use rustc_middle::ty::TyCtxt;
use rustc_span::Symbol;
use tauten_facts::cached_file;

/// Set by `cargo tauten` for the driver.
const STAMP_VAR: &str = "TAUTEN_FACTS_STAMP";

struct TautenCallbacks {
    facts_dir: Option<PathBuf>,
    emit_lean_dir: Option<PathBuf>,
    emit_lean_predicates_only: bool,
    unit_kind: String,
    rustc_version: String,
}

impl Callbacks for TautenCallbacks {
    fn config(&mut self, config: &mut Config) {
        let Some(facts_dir) = self.facts_dir.clone() else {
            return;
        };
        // The body of an async function can only be read after rustc's optimizations
        // (`extract_crate`). At the level of an optimized profile they fold constants
        // and remove branches, and with them code that the rules look for.
        config.opts.unstable_opts.mir_opt_level = Some(0);
        // Cargo compiles a crate again when something that its compilation read has
        // changed. Here that is the stamp, which stands for this driver and the
        // directory the facts go to, and the file with the facts, which may be gone.
        config.track_state = Some(Box::new(move |sess| {
            let value = env::var(STAMP_VAR).ok();
            sess.env_depinfo.borrow_mut().insert((
                Symbol::intern(STAMP_VAR),
                value.as_deref().map(Symbol::intern),
            ));
            if let Some(name) = &sess.opts.crate_name {
                let file = cached_file(&facts_dir, &extract::artifact_name(sess, name));
                let file = Symbol::intern(&file.to_string_lossy());
                sess.file_depinfo.borrow_mut().insert(file);
            }
        }));
    }

    fn after_analysis<'tcx>(&mut self, _compiler: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        if tcx.dcx().has_errors().is_none() {
            if let Some(dir) = &self.facts_dir {
                let facts = extract::extract_crate(tcx, dir, &self.unit_kind, &self.rustc_version);
                // An error, so that Cargo does not take this compilation for done.
                if let Err(err) = facts.write_to_dir(dir) {
                    tcx.dcx().err(format!(
                        "tauten-driver: cannot write the facts of `{}`: {err}",
                        facts.crate_name
                    ));
                }
            }
            if let Some(lean_dir) = &self.emit_lean_dir
                && let Err(err) =
                    pure_lean::emit_pure_lean(tcx, lean_dir, self.emit_lean_predicates_only)
            {
                tcx.dcx()
                    .err(format!("tauten-driver: cannot emit pure Lean 4: {err}"));
            }
        }
        Compilation::Continue
    }
}

fn should_passthrough(args: &[String]) -> bool {
    let mut i = 0;
    while i < args.len() {
        let arg = args[i].as_str();
        if matches!(arg, "-vV" | "--version" | "-h" | "--help") || arg.starts_with("--print") {
            return true;
        }
        if arg == "--crate-name"
            && let Some(name) = args.get(i + 1)
            && name == "build_script_build"
        {
            return true;
        }
        i += 1;
    }
    false
}

fn infer_unit_kind(args: &[String]) -> String {
    let mut crate_type = None;
    let mut is_test = false;
    let mut i = 0;
    while i < args.len() {
        let arg = args[i].as_str();
        if arg == "--test" {
            is_test = true;
        } else if arg == "--crate-type"
            && let Some(ct) = args.get(i + 1)
        {
            crate_type = Some(ct.clone());
            i += 1;
        } else if let Some(ct) = arg.strip_prefix("--crate-type=") {
            crate_type = Some(ct.to_owned());
        }
        i += 1;
    }
    if is_test {
        "test".to_owned()
    } else {
        crate_type.unwrap_or_else(|| "bin".to_owned())
    }
}

fn detect_rustc_version(rustc_bin: &str) -> String {
    Command::new(rustc_bin)
        .arg("--version")
        .output()
        .ok()
        .filter(|o| o.status.success())
        .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_owned())
        .unwrap_or_else(|| "rustc-unknown".to_owned())
}

fn main() -> ExitCode {
    let raw_args: Vec<String> = env::args().collect();
    // When invoked as `RUSTC_WORKSPACE_WRAPPER`, Cargo passes `<self> <rustc> <args...>`.
    let (rustc_bin, compiler_args): (String, Vec<String>) = if raw_args.len() >= 2
        && (raw_args[1].ends_with("rustc") || raw_args[1].ends_with("rustc.exe"))
    {
        let mut args = Vec::with_capacity(raw_args.len() - 1);
        args.push(raw_args[1].clone());
        args.extend_from_slice(&raw_args[2..]);
        (raw_args[1].clone(), args)
    } else {
        ("rustc".to_owned(), raw_args)
    };

    if should_passthrough(&compiler_args[1..]) {
        let status = Command::new(&rustc_bin).args(&compiler_args[1..]).status();
        return match status {
            Ok(s) if s.success() => ExitCode::SUCCESS,
            Ok(s) => ExitCode::from(s.code().unwrap_or(1) as u8),
            Err(e) => {
                eprintln!("tauten-driver: failed to spawn {rustc_bin}: {e}");
                ExitCode::FAILURE
            }
        };
    }

    // Ensure sysroot is explicit so rustc_driver finds std when invoked directly.
    let mut final_args = compiler_args;
    if !final_args
        .iter()
        .any(|a| a == "--sysroot" || a.starts_with("--sysroot="))
        && let Ok(out) = Command::new(&rustc_bin)
            .args(["--print", "sysroot"])
            .output()
        && out.status.success()
    {
        let sysroot = String::from_utf8_lossy(&out.stdout).trim().to_owned();
        if !sysroot.is_empty() {
            final_args.push("--sysroot".to_owned());
            final_args.push(sysroot);
        }
    }

    let facts_dir = env::var_os("TAUTEN_FACTS_DIR").map(PathBuf::from);
    let emit_lean_dir = env::var_os("TAUTEN_EMIT_LEAN_DIR").map(PathBuf::from);
    let emit_lean_predicates_only = env::var("TAUTEN_EMIT_LEAN_PREDICATES_ONLY")
        .ok()
        .is_some_and(|v| v == "1" || v.eq_ignore_ascii_case("true"));
    let unit_kind = infer_unit_kind(&final_args[1..]);
    let rustc_version = detect_rustc_version(&rustc_bin);

    let mut callbacks = TautenCallbacks {
        facts_dir,
        emit_lean_dir,
        emit_lean_predicates_only,
        unit_kind,
        rustc_version,
    };

    rustc_driver::catch_with_exit_code(|| {
        rustc_driver::run_compiler(&final_args, &mut callbacks);
    })
}
