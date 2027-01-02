//! Is it one program? A verdict is about one build: what Cargo hands to the compiler for the kernel, argument by argument. The verifier
//! reads a copy, with a compiler and conditions of its own. Nothing in the text can tell whether that is the same program. The compiler
//! can: it is asked what it makes of each text under the flags of the build, and the answers are held against each other ([`differs`]).
//! And the conditions that hold for the verifier are held against those of the build ([`conditions`]), one by one.
use std::collections::{BTreeMap, BTreeSet};
use tauten_facts::{Made, Row};

/// The conditions that the verifier sets and the compiler of the product does not. `examples/check.sh` asks both programs.
pub const OF_THE_VERIFIER: [&str; 3] = ["verus_keep_ghost", "verus_keep_ghost_body", "verus_only"];
/// The one that the reader of tauten sets, and that no build has either.
const OF_THE_READER: &str = "tauten_reader";

/// A source that the compiler is given.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Text {
    /// As it lies in the workspace.
    Source,
    /// With a blank for each character of an annotation.
    Bare,
    /// What the verifier reads.
    Copy,
}

/// One text, under the flags of the build.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Way {
    pub name: &'static str,
    pub text: Text,
    pub arguments: Vec<String>,
}

/// The invocation of the compiler that Cargo makes for the kernel: each argument with its value, in the order that they have there.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Asked(Vec<(String, Option<String>)>);

/// What is written and where, and how it is said. Not what the source means. Nothing is compiled from here to be used.
const OUTPUT: &[&str] = &[
    "--error-format", "--json", "--emit", "--out-dir", "-o", "--color", "--diagnostic-width", "--cap-lints", "--allow", "--warn", "--deny", "--forbid", "--force-warn", "-A", "-W", "-D", "-F", "--check-cfg",
];
/// The verifier has its own of these, and no library beside its own.
const OWN: &[&str] = &["--crate-name", "--edition", "--crate-type", "-L", "-l", "--extern", "--remap-path-prefix", "-g"];
/// Of `-C`: what is made of the compiled form, and not which one it is. Whatever else a flag does is for [`conditions`] to find.
const AFTER: &[&str] = &[
    "metadata", "extra-filename", "debuginfo", "incremental", "embed-bitcode", "split-debuginfo", "strip", "linker", "link-arg", "link-args", "lto", "codegen-units", "linker-plugin-lto", "rpath",
];
const WITHOUT_A_VALUE: &[&str] = &["-g", "-O", "-v", "--verbose", "--test"];

/// Takes the arguments apart. `all` begins with the name of the compiler.
pub fn asked(all: &[String]) -> Result<Asked, String> {
    let (mut found, mut rest) = (vec![], all.iter().skip(1));
    while let Some(arg) = rest.next() {
        if arg.starts_with('@') {
            return Err(format!("the build hands the compiler its arguments in a file, `{arg}`, and nobody compared what is in it"));
        }
        found.push(match arg.split_once('=').filter(|_| arg.starts_with("--")) {
            _ if !arg.starts_with('-') || WITHOUT_A_VALUE.contains(&arg.as_str()) => (arg.clone(), None),
            Some((flag, value)) => (flag.to_owned(), Some(value.to_owned())),
            None if arg.len() > 2 && !arg.starts_with("--") => (arg[..2].to_owned(), Some(arg[2..].to_owned())),
            None => (arg.clone(), Some(rest.next().cloned().unwrap_or_default())),
        });
    }
    Ok(Asked(found))
}

impl Asked {
    /// The value of a flag, the last one that is given.
    pub fn value(&self, flag: &str) -> Option<&str> { self.0.iter().rev().find(|(f, _)| f == flag).and_then(|(_, v)| v.as_deref()) }
    /// The value of a flag of `-C`.
    pub fn code(&self, name: &str) -> Option<&str> {
        let all = self.0.iter().rev().filter(|(f, _)| f == "-C" || f == "--codegen").filter_map(|(_, v)| v.as_deref());
        all.filter_map(|v| v.split_once('=')).find(|(n, _)| *n == name).map(|(_, v)| v)
    }
    /// The root of the crate.
    pub fn root(&self) -> Option<&str> { self.0.iter().find(|(f, v)| v.is_none() && f.ends_with(".rs")).map(|(f, _)| f.as_str()) }

    fn way(&self, name: &'static str, text: Text, more: &[&str]) -> Way {
        let mut arguments = vec!["rustc".to_owned()];
        for (flag, value) in self.0.iter().filter(|(flag, value)| !OUTPUT.contains(&flag.as_str()) && !value.as_ref().is_some_and(|v| v.starts_with("incremental="))) {
            arguments.push(flag.clone());
            arguments.extend(value.clone());
        }
        arguments.extend(["--emit=metadata", "--error-format=json", "--cap-lints=allow"].map(str::to_owned));
        arguments.extend(more.iter().map(|m| (*m).to_owned()));
        Way { name, text, arguments }
    }

    /// The program that Cargo builds and that the rules judged; each other text is held against this one.
    pub fn base(&self) -> Way { self.way("what Cargo builds", Text::Source, &READ) }

    pub fn ways(&self) -> [Way; 3] {
        // The compiler reports each use of a condition that it was told to expect with no value, after every macro is expanded, and also
        // one that is not asked because another one decides. Nobody can silence it from the source.
        let names: Vec<String> = watched().map(|n| format!("--check-cfg=cfg({n}, values())")).collect();
        let mut watch = vec!["--force-warn=unexpected_cfgs", "--check-cfg=cfg(any())", "-Zcrate-attr=feature(register_tool)", "-Zcrate-attr=register_tool(tauten)"];
        watch.extend(names.iter().map(String::as_str));
        [
            self.way("the source as it was read", Text::Source, &READ),
            self.way("the source without its annotations", Text::Bare, &watch),
            self.way("the copy for the verifier", Text::Copy, &READ),
        ]
    }

    /// What the verifier is given of it: every condition, and every flag that nobody knows to be without meaning for the source.
    pub fn for_the_verifier(&self) -> Vec<String> {
        let passed = self.0.iter().filter(|(flag, value)| {
            let value = value.as_deref().unwrap_or_default();
            let code = ["-C", "--codegen"].contains(&flag.as_str()) && AFTER.contains(&value.split('=').next().unwrap_or_default());
            // This one is Cargo's own, for the files that it keeps.
            let of_cargo = flag == "-Z" && value.starts_with("embed-metadata=");
            !OUTPUT.contains(&flag.as_str()) && !OWN.contains(&flag.as_str()) && flag.starts_with('-') && !code && !of_cargo
        });
        passed.flat_map(|(flag, value)| std::iter::once(flag.clone()).chain(value.clone())).collect()
    }
}
const READ: [&str; 4] = ["--cfg", "tauten_reader", "-Zcrate-attr=feature(register_tool)", "-Zcrate-attr=register_tool(tauten)"];

fn watched() -> impl Iterator<Item = &'static str> { OF_THE_VERIFIER.into_iter().chain([OF_THE_READER]) }

/// Holds the conditions that hold for the verifier, as it prints them, against those of the build. Beside its own ones they are the
/// same, or it reads another program.
pub fn conditions(build: &[String], printed: &str) -> Result<(), String> {
    let theirs: BTreeSet<&str> = printed.lines().map(str::trim).filter(|l| !l.is_empty() && !OF_THE_VERIFIER.contains(l)).collect();
    let ours: BTreeSet<&str> = build.iter().map(String::as_str).collect();
    let some = |all: Vec<&&str>| all.iter().take(3).map(|c| format!("`{c}`")).collect::<Vec<_>>().join(", ");
    let (without, more) = (some(ours.difference(&theirs).collect()), some(theirs.difference(&ours).collect()));
    match (without.as_str(), more.as_str()) {
        ("", "") => Ok(()),
        (w, "") => Err(format!("the verifier cannot be given this build: {w} holds in the build and not for the verifier")),
        ("", m) => Err(format!("the verifier cannot be given this build: {m} holds for the verifier and not in the build")),
        (w, m) => Err(format!("the verifier cannot be given this build: {w} holds in the build and not for the verifier, and {m} the other way round")),
    }
}

/// Where the two are not the same program, for the reader. Nothing: they are.
pub fn differs(base: &Made, other: &Made, way: &Way) -> Option<String> {
    let (a, b) = (by_name(base), by_name(other));
    for (name, rows) in &a {
        match b.get(name) {
            Some(others) if texts(rows) == texts(others) => {}
            Some(_) => return Some(format!("{}: `{name}` is another one in {}, so what is shown of the one says nothing of the other", rows[0].at, way.name)),
            None => return Some(format!("{}: `{name}` is not there in {}", rows[0].at, way.name)),
        }
    }
    b.iter().find(|(name, _)| !a.contains_key(*name)).map(|(name, rows)| format!("{}: `{name}` is there only in {}", rows[0].at, way.name))
}

fn by_name(m: &Made) -> BTreeMap<&str, Vec<&Row>> {
    let mut all: BTreeMap<&str, Vec<&Row>> = BTreeMap::new();
    m.rows.iter().for_each(|r| all.entry(&r.definition).or_default().push(r));
    all
}
fn texts<'a>(rows: &[&'a Row]) -> Vec<&'a str> {
    let mut all: Vec<&str> = rows.iter().map(|r| r.text.as_str()).collect();
    all.sort_unstable();
    all
}

/// What no comparison can find. What tauten writes into the copy calls the library of the verifier by its name. A condition that has its
/// own feature of the language may be asked of the compiler itself, as its version, and the verifier has another compiler. And with
/// `rustc_attrs` a macro of the product can be one of the compiler's own, which the table of expansions then names as the product's. With
/// `macro_attr` one could take the place of `verus_spec`, which the macros of the verifier write without a path.
pub fn unasked(made: &Made) -> Option<String> {
    let taken = ["vstd", "verus_builtin", "verus_builtin_macros"].map(|n| format!("extern crate {n}"));
    if let Some(r) = made.rows.iter().find(|r| taken.contains(&r.text)) {
        return Some(format!("{}: a crate has the name of the library of the verifier", r.at));
    }
    let f = made.features.iter().find(|f| f.starts_with("cfg_") || ["fmt_debug", "rustc_attrs", "macro_attr", "macro_derive"].contains(&f.as_str()))?;
    Some(format!("the source turns on `{f}`, with which the verifier could judge another program than the one that is built, and no comparison finds it"))
}

/// The uses of a condition of the verifier or the reader that the messages of the compiler name.
pub fn reported(messages: &str) -> Vec<String> {
    let all = messages.lines().filter_map(|l| serde_json::from_str::<serde_json::Value>(l).ok());
    // Any other condition is a part of the build that is judged, and the compiler may say of one that it has no such value.
    let named = |m: &serde_json::Value| watched().any(|n| format!("{}{}", m["message"], m["rendered"]).contains(&format!("`{n}`")));
    all.filter(|m| m["code"]["code"] == "unexpected_cfgs" && named(m)).map(|m| {
        let at = m["spans"].as_array().into_iter().flatten().find(|s| s["is_primary"] == true);
        let at = at.map_or_else(String::new, |s| format!("{}:{}: ", s["file_name"].as_str().unwrap_or("?"), s["line_start"]));
        let what = m["message"].as_str().unwrap_or("a condition");
        format!("{at}{what}: only the verifier or the reader sets it, and it stands outside the annotations that there are, each alone in its `cfg_attr`: `tauten::law` and `verus_spec(..)` on a function, `verus_spec(..)` on a loop, and `verifier::external_body` on a function or a type")
    }).collect()
}
