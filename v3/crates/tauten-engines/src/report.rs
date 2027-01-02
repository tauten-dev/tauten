//! What the verifier is asked to do, and what it wrote.
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use tauten_rules::{At, Spot};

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
pub fn arguments(ask: Ask, root: &str, name: &str, edition: &str, features: &[String]) -> Vec<String> {
    let fixed = [
        "--crate-type=lib", "-Zcrate-attr=feature(proc_macro_hygiene)", "--cap-lints=allow", "--error-format=json", "--no-external-by-default", "--output-json",
        "--time-expanded", "--triggers-mode=silent", "--no-report-long-running", "--num-threads=4", "--rlimit", WORK,
    ];
    let mut all: Vec<String> = fixed.map(str::to_owned).to_vec();
    all.extend([format!("--crate-name={name}"), format!("--edition={edition}"), root.to_owned()]);
    // The features that Cargo builds with. No other condition is set beside the verifier's own.
    all.extend(features.iter().flat_map(|f| ["--cfg".to_owned(), format!("feature=\"{f}\"")]));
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
    /// Each function that it names, as [`joined`]: was everything about it shown? A name that is there twice is shown if both are.
    pub shown: BTreeMap<String, bool>,
    /// What it takes on trust, each by itself, by where the signature stands in the copy. Only a run with [`Ask::Trusted`] lists this.
    pub trusted: Vec<Message>,
    /// Where it is told to assume something in a body.
    pub assumed: Vec<Message>,
    /// Where the solver reached its limit, so that it did not find out.
    pub limits: BTreeSet<At>,
    /// What it says is wrong.
    pub messages: Vec<Message>,
    /// Was the compiler done with the source, and the verifier stopped of itself?
    pub late: bool,
}

/// One thing that it says, and where.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct Message {
    /// With the first place before it.
    pub text: String,
    /// Is it about a proof that failed, and not about a source that cannot be read?
    pub proof: bool,
    /// The places in the copy, the main one first.
    pub spots: Vec<Spot>,
}

/// How the messages about a failed proof are worded. One that is not in this list costs its item its text, and then a law is red.
const PROOFS: [&str; 8] = ["not satisfied", "assertion failed", "underflow/overflow", "division by zero", "function body check", "termination", "recommendation not met", "rlimit"];

impl Report {
    /// Did it read the source to its end, and look at the functions?
    pub fn looked(&self) -> bool { !self.late && !self.shown.is_empty() }
    /// Why it stopped.
    pub fn why(&self) -> &str { self.messages.iter().find(|m| !m.proof || !self.late).map_or("it does not say why", |m| m.text.as_str()) }
}

/// A name of the compiler without its lifetimes and its type arguments. The two tools write these differently, and the name of an
/// implementation is in both `<Type as Trait>::function`. Two functions that are one without them have to be shown both.
pub fn joined(name: &str) -> String {
    let (mut out, mut rest) = (String::new(), name);
    while let Some(c) = rest.chars().next() {
        let argument = c == '<' && out.chars().last().is_some_and(|b| b.is_alphanumeric() || b == '_' || b == ':');
        if argument {
            let mut depth = 0;
            let end = rest.char_indices().find(|(n, c)| {
                // `->` in the type of a function ends nothing.
                depth += match c {
                    '<' => 1,
                    '>' if !rest[..*n].ends_with('-') => -1,
                    _ => 0,
                };
                depth == 0
            });
            rest = end.map_or("", |(n, _)| &rest[n + 1..]);
            // `Type::<u32>::function` has a `::` too many then.
            if out.ends_with("::") {
                out.truncate(out.len() - 2);
            }
        } else if c == '\'' {
            rest = rest[1..].trim_start_matches(|c: char| c.is_alphanumeric() || c == '_').trim_start();
        } else {
            out.push(c);
            rest = &rest[c.len_utf8()..];
        }
    }
    out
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
    let mut r = Report { late: all["verification-results"]["encountered-vir-error"] == true, ..Report::default() };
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
            r.shown.entry(joined(name)).and_modify(|all| *all &= success).or_insert(success);
        }
    }
    Ok(r)
}

/// What is wrong, by the messages of a compiler.
pub fn messages(wrote: &Wrote) -> Vec<String> {
    let mut r = Report::default();
    match diagnostics(&wrote.err, &mut r) {
        Ok(()) => r.messages.into_iter().map(|m| m.text).collect(),
        Err(why) => vec![why],
    }
}

/// The messages of the compiler, one on each line.
fn diagnostics(err: &[u8], r: &mut Report) -> Result<(), String> {
    let text = std::str::from_utf8(err).map_err(|e| format!("the messages of the verifier cannot be read: {e}"))?;
    for line in text.lines().filter(|l| !l.trim().is_empty()) {
        let Ok(m) = serde_json::from_str::<Value>(line) else {
            r.messages.push(Message { text: line.to_owned(), ..Message::default() });
            continue;
        };
        let what = m["message"].as_str().unwrap_or_default();
        let place = |s: &Value| Some((At { file: s["file_name"].as_str()?.to_owned(), line: u32::try_from(s["line_start"].as_u64()?).ok()? }, u32::try_from(s["byte_start"].as_u64()?).ok()?));
        // Of text that a macro wrote, also each place where the macro is called.
        let called = |s: &Value| std::iter::successors(Some(s.clone()), |s| Some(s["expansion"]["span"].clone()).filter(Value::is_object)).filter_map(|s| place(&s)).collect::<Vec<_>>();
        let of = |main: bool| m["spans"].as_array().into_iter().flatten().filter(move |s| (s["is_primary"] == true) == main).flat_map(called);
        let text = of(true).next().map_or_else(|| what.to_owned(), |(at, _)| format!("{at}: {what}"));
        let message = Message { text, proof: PROOFS.iter().any(|p| what.to_lowercase().contains(p)), spots: of(true).chain(of(false)).map(|(at, byte)| Spot { file: at.file, byte }).collect() };
        if what.contains("not allowed with `--no-cheating`") {
            // Each message is about one item. What is no item that is trusted is an assumption, whatever its words are.
            if what.contains("external_body") { r.trusted.push(message) } else { r.assumed.push(message) }
            continue;
        }
        if what.to_lowercase().contains("rlimit") {
            r.limits.extend(of(true).map(|(at, _)| at));
        }
        if m["level"] == "error" && !what.starts_with("aborting due to") {
            r.messages.push(message);
        }
    }
    Ok(())
}
