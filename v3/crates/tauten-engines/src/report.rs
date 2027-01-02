//! What the verifier is asked to do, and what it wrote.
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use tauten_rules::At;

/// The one version whose reports are read, as the verifier names itself. Another one is another engine.
pub const VERSION: &str = "0.2026.12.27.fb52791";
pub const COMMIT: &str = "fb5279106582f89d3b3124a4650f55c31780443c";
/// How much work the solver may do for one function, in its own count, so that the answer does not hang on how busy the machine is.
pub const WORK: &str = "30";

/// Ask for the proofs, or for the list of what is taken on trust? The verifier lists it by refusing it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Ask {
    Trusted,
    Proofs,
}

/// The arguments for a library, started in the folder of its copy.
pub fn arguments(ask: Ask, root: &str, name: &str, edition: &str) -> Vec<String> {
    let fixed = [
        "--crate-type=lib", "-Zcrate-attr=feature(proc_macro_hygiene)", "--cap-lints=allow", "--error-format=json", "--no-external-by-default", "--output-json",
        "--time-expanded", "--triggers-mode=silent", "--no-report-long-running", "--num-threads=4", "--rlimit", WORK,
    ];
    let mut all: Vec<String> = fixed.map(str::to_owned).to_vec();
    all.extend([format!("--crate-name={name}"), format!("--edition={edition}"), root.to_owned()]);
    if ask == Ask::Trusted {
        all.push("--no-cheating".into());
    }
    all
}

/// How the program ended.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Ended {
    Status(i32),
    /// By a signal: it crashed, or somebody stopped it.
    Killed,
    OutOfTime,
    NotStarted(String),
}

/// What the program left behind.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Wrote {
    pub ended: Ended,
    pub out: Vec<u8>,
    pub err: Vec<u8>,
}

/// A report that was read to its end, by the right version, about the whole crate. That it says anything good is not in this.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct Report {
    /// Each function that it names: was everything about it shown? A name that is there twice is shown if both are.
    pub shown: BTreeMap<String, bool>,
    /// What it takes on trust. Only a run with [`Ask::Trusted`] lists this.
    pub trusted: BTreeSet<At>,
    /// Where the solver reached its limit, so that it did not find out.
    pub limits: BTreeSet<At>,
    /// What it says is wrong, for the reader.
    pub messages: Vec<String>,
}

/// The report, or why there is none. Nothing here reads a total, or a word that says that all went well.
pub fn read(wrote: &Wrote) -> Result<Report, String> {
    match &wrote.ended {
        // 1 is the answer when anything was not shown, and the opposites of the laws never are.
        Ended::Status(0 | 1) => {}
        Ended::Status(n) => return Err(format!("the verifier ended with status {n}")),
        Ended::Killed => return Err("the verifier was stopped or crashed".into()),
        Ended::OutOfTime => return Err("the verifier ran out of time".into()),
        Ended::NotStarted(why) => return Err(format!("the verifier was not started: {why}")),
    }
    if wrote.out.iter().all(u8::is_ascii_whitespace) {
        return Err("the report of the verifier is empty".into());
    }
    let all: Value = serde_json::from_slice(&wrote.out).map_err(|e| format!("the report of the verifier cannot be read: {e}"))?;
    let said = |name: &str| all["verus"][name].as_str().unwrap_or("none").to_owned();
    if (said("version").as_str(), said("commit").as_str()) != (VERSION, COMMIT) {
        return Err(format!("the verifier is version {} ({}), and only {VERSION} ({COMMIT}) is read", said("version"), said("commit")));
    }
    let mut r = Report::default();
    diagnostics(&wrote.err, &mut r)?;
    if all["verification-results"]["is-verifying-entire-crate"].as_bool() == Some(false) {
        return Err("the verifier looked at a part of the crate only".into());
    }
    // What did not compile has no list of functions. Then no claim is named, and nothing is concluded.
    for module in all["times-ms"]["smt"]["smt-run-module-times"].as_array().into_iter().flatten() {
        for f in module["function-breakdown"].as_array().into_iter().flatten() {
            let (Some(name), Some(success)) = (f["def-path"].as_str(), f["success"].as_bool()) else {
                return Err("a function in the report of the verifier has no name or no answer".into());
            };
            r.shown.entry(name.to_owned()).and_modify(|all| *all &= success).or_insert(success);
        }
    }
    Ok(r)
}

/// The messages of the compiler, one on each line.
fn diagnostics(err: &[u8], r: &mut Report) -> Result<(), String> {
    let text = std::str::from_utf8(err).map_err(|e| format!("the messages of the verifier cannot be read: {e}"))?;
    for line in text.lines().filter(|l| !l.trim().is_empty()) {
        let Ok(m) = serde_json::from_str::<Value>(line) else {
            r.messages.push(line.to_owned());
            continue;
        };
        let what = m["message"].as_str().unwrap_or_default();
        let places = || {
            let main = m["spans"].as_array().into_iter().flatten().filter(|s| s["is_primary"] == true);
            main.filter_map(|s| Some(At { file: s["file_name"].as_str()?.to_owned(), line: u32::try_from(s["line_start"].as_u64()?).ok()? }))
        };
        if what.contains("not allowed with `--no-cheating`") {
            let here: Vec<At> = places().collect();
            if here.is_empty() {
                return Err(format!("the verifier lists something that it takes on trust, and not where: {what}"));
            }
            r.trusted.extend(here);
            continue;
        }
        if what.to_lowercase().contains("rlimit") {
            r.limits.extend(places());
        }
        if m["level"] == "error" && !what.starts_with("aborting due to") {
            let at = places().next().map_or_else(String::new, |at| format!("{at}: "));
            r.messages.push(format!("{at}{what}"));
        }
    }
    Ok(())
}
