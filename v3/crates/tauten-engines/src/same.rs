//! Is it one program? The verifier reads a copy, under conditions of its own, and the product is built in more than one way. Nothing in
//! the text can tell whether these are the same. The compiler can: it is asked what it makes of each, and the answers are held
//! against each other ([`differs`]).
//!
//! What is compared, each time with what Cargo builds: the source in the other ways of building it ([`ways`]), the source without its
//! annotations, and the copy for the verifier. The overflow checks are on in each, since without them the compiled form is another
//! one; a function that the verifier has shown overflows nowhere.
use proc_macro2::{TokenStream, TokenTree};
use std::collections::{BTreeMap, BTreeSet};
use tauten_facts::{Made, Row};

/// The conditions that the verifier sets and the compiler of the product does not. `examples/check.sh` asks both programs.
pub const OF_THE_VERIFIER: [&str; 3] = ["verus_keep_ghost", "verus_keep_ghost_body", "verus_only"];
/// The one that the reader of tauten sets.
const OF_THE_READER: &str = "tauten_reader";

/// A source that the compiler is given.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Text {
    /// As it lies in the workspace.
    Source,
    /// With a blank for each character of an annotation.
    Bare,
    /// The same for each module that is there for tests only.
    Untested,
    /// What the verifier reads.
    Copy,
}

/// What may be in the one and not in the other.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Beside {
    Nothing,
    /// More definitions than the product has.
    More,
    /// More, and fewer: what is there in both is the same.
    Either,
}

/// One way to compile.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Way {
    pub name: String,
    pub text: Text,
    pub arguments: Vec<String>,
    beside: Beside,
}

/// What Cargo asked of the compiler, as far as it decides which program comes out.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Asked {
    /// What every way has.
    fixed: Vec<String>,
    pub features: Vec<String>,
    /// Every feature that the package has.
    known: Vec<String>,
}

/// Flags that change what is written, where, and how it is said; and not what the source means.
const SILENT: &[&str] = &["--error-format", "--json", "--emit", "--out-dir", "--cap-lints", "--color", "--diagnostic-width", "--allow", "--warn", "--deny", "--forbid", "--force-warn", "-A", "-W", "-D", "-F"];
const FIXED: &[&str] = &["--crate-name", "--edition", "--crate-type", "-L", "--extern", "--target"];
/// Of `-C`. The checks and the way to panic are set in each way, and are compared.
const SILENT_CODE: &[&str] = &[
    "metadata", "extra-filename", "debuginfo", "incremental", "opt-level", "panic", "debug-assertions", "overflow-checks", "embed-bitcode", "split-debuginfo", "strip", "linker", "link-arg", "link-args",
    "lto", "codegen-units", "linker-plugin-lto",
];

/// Takes apart what Cargo handed to the compiler. An argument that is not known here could change the program, and nobody would compare it.
pub fn asked(all: &[String]) -> Result<Asked, String> {
    let mut a = Asked { fixed: vec![], features: vec![], known: vec![] };
    let mut rest = all.iter().skip(1);
    while let Some(arg) = rest.next() {
        if !arg.starts_with('-') {
            a.fixed.push(arg.clone());
            continue;
        }
        let (flag, value) = match arg.split_once('=').filter(|_| arg.starts_with("--")) {
            Some((flag, value)) => (flag.to_owned(), value.to_owned()),
            None if arg.len() > 2 && !arg.starts_with("--") => (arg[..2].to_owned(), arg[2..].to_owned()),
            None => (arg.clone(), rest.next().cloned().unwrap_or_default()),
        };
        let code = value.split('=').next().unwrap_or_default();
        match flag.as_str() {
            f if FIXED.contains(&f) => a.fixed.extend([flag, value]),
            f if SILENT.contains(&f) => {}
            "-C" if SILENT_CODE.contains(&code) => {}
            "--check-cfg" => a.known.extend(features(&value)),
            "--cfg" => match value.strip_prefix("feature=") {
                Some(name) => a.features.push(name.trim_matches('"').to_owned()),
                None => return Err(format!("the build sets the condition `{value}`, which no source shows; only Cargo may set one, for a feature")),
            },
            _ => return Err(format!("the build hands `{flag} {value}` to the compiler, and nobody knows whether it changes the program")),
        }
    }
    a.known.sort();
    a.known.dedup();
    Ok(a)
}

/// The names in `cfg(feature, values("a", "b"))`, which is how Cargo tells the compiler about the features of a package.
fn features(check: &str) -> Vec<String> {
    let Some(values) = check.strip_prefix("cfg(feature, values(") else { return vec![] };
    values.split('"').skip(1).step_by(2).map(str::to_owned).collect()
}

/// Of so many features every combination is tried. With more the answer is red, since a program could hide in one that nobody tried.
const MANY: usize = 6;

impl Asked {
    fn way(&self, name: &str, text: Text, features: &[String], checks: bool, more: &[&str], beside: Beside) -> Way {
        let mut arguments = vec!["rustc".to_owned()];
        arguments.extend(self.fixed.iter().cloned());
        arguments.extend(features.iter().flat_map(|f| ["--cfg".to_owned(), format!("feature=\"{f}\"")]));
        arguments.extend([format!("-Cdebug-assertions={}", if checks { "on" } else { "off" }), "-Coverflow-checks=on".into(), "--emit=metadata".into()]);
        arguments.extend(["--error-format=json", "--cap-lints=allow"].map(str::to_owned));
        arguments.extend(more.iter().map(|m| (*m).to_owned()));
        Way { name: name.to_owned(), text, arguments, beside }
    }

    /// The program that Cargo builds and that the rules judged; every other way is held against this one.
    pub fn base(&self) -> Way { self.way("what Cargo builds", Text::Source, &self.features, true, &READ, Beside::Nothing) }

    /// The other ways. `files`: the source, which has the name of each feature that it asks for.
    pub fn ways(&self, files: &BTreeMap<String, String>) -> Result<Vec<Way>, String> {
        let named = self.named(files);
        if named.len() > MANY {
            return Err(format!("the source asks for {} features ({}), and only of {MANY} every combination is compared", named.len(), named.join(", ")));
        }
        // The compiler reports each use of a condition that it was told to expect with no value, after every macro is expanded, and also
        // one that is not asked because another one decides. Nobody can silence it from the source.
        let names: Vec<String> = OF_THE_VERIFIER.iter().chain([&OF_THE_READER, &"unix", &"windows"]).map(|n| format!("--check-cfg=cfg({n}, values())")).collect();
        let mut watched = vec!["--force-warn=unexpected_cfgs", "--check-cfg=cfg(any())", "-Zcrate-attr=feature(register_tool)", "-Zcrate-attr=register_tool(tauten)"];
        watched.extend(names.iter().map(String::as_str));
        let mut all = vec![
            self.way("the source as it was read", Text::Source, &self.features, true, &READ, Beside::Nothing),
            self.way("the source without its annotations", Text::Bare, &self.features, true, &watched, Beside::Nothing),
            self.way("the copy for the verifier", Text::Copy, &self.features, true, &READ, Beside::Nothing),
            self.way("the release build", Text::Source, &self.features, false, &READ, Beside::Nothing),
            self.way("the build that aborts on a panic", Text::Source, &self.features, true, &[&READ[..], &["-Cpanic=abort"]].concat(), Beside::Nothing),
            self.way("the build for tests", Text::Untested, &self.features, true, &[&READ[..], &["--cfg", "test"]].concat(), Beside::More),
        ];
        for (name, features) in self.sets(&named) {
            all.push(self.way(&name, Text::Source, &features, true, &READ, Beside::Either));
        }
        Ok(all)
    }

    /// Every combination of the features that the source names. What it does not name cannot change it.
    fn sets(&self, named: &[String]) -> Vec<(String, Vec<String>)> {
        let own: Vec<String> = named.iter().filter(|f| self.features.contains(f)).cloned().collect();
        let all = (0..1_u32 << named.len()).map(|n| named.iter().enumerate().filter(|(i, _)| n & (1 << i) != 0).map(|(_, f)| f.clone()).collect::<Vec<_>>());
        all.filter(|set| *set != own).map(|set| {
            let name = if set.is_empty() { "the build without features".to_owned() } else { format!("the build with the features {}", set.join(", ")) };
            (name, set)
        }).collect()
    }

    /// The features whose names stand somewhere in the source as a text, whatever macro puts them into a condition.
    fn named(&self, files: &BTreeMap<String, String>) -> Vec<String> {
        fn find(tokens: TokenStream, all: &mut BTreeSet<String>) {
            for t in tokens {
                match t {
                    TokenTree::Group(g) => find(g.stream(), all),
                    TokenTree::Literal(l) => all.extend(syn::parse_str::<syn::LitStr>(&l.to_string()).ok().map(|l| l.value())),
                    _ => {}
                }
            }
        }
        let mut texts = BTreeSet::new();
        files.values().filter_map(|text| text.parse().ok()).for_each(|t| find(t, &mut texts));
        self.known.iter().filter(|k| texts.contains(*k)).cloned().collect()
    }

    /// For the reader: what was compared, and what was not.
    pub fn compared(&self, files: &BTreeMap<String, String>) -> [String; 2] {
        let features = match (self.known.is_empty(), self.named(files)) {
            (true, _) => "it has no features".to_owned(),
            (false, named) if named.is_empty() => "its source asks for no feature".to_owned(),
            (false, named) => format!("every combination of the features {}", named.join(", ")),
        };
        [format!("one program for the compiler: the build for development, for release, for tests and one that aborts on a panic, and the copy for the verifier; {features}"), "not compared: another target (a condition on it is refused), and what the names mean that the library of the verifier brings into its copy".to_owned()]
    }
}
impl Way {
    /// A set of features may be one that the author rules out, and then there is no such program.
    pub fn may_fail(&self) -> bool { self.beside == Beside::Either }
}
const READ: [&str; 4] = ["--cfg", "tauten_reader", "-Zcrate-attr=feature(register_tool)", "-Zcrate-attr=register_tool(tauten)"];

/// Where the two are not the same program, for the reader. Nothing: they are.
pub fn differs(base: &Made, other: &Made, way: &Way) -> Option<String> {
    let (a, b) = (by_name(base), by_name(other));
    for (name, rows) in &a {
        match b.get(name) {
            Some(others) if texts(rows) == texts(others) => {}
            Some(_) => return Some(format!("{}: `{name}` is another one in {}, so what is shown of the one says nothing of the other", rows[0].at, way.name)),
            None if way.beside == Beside::Either => {}
            None => return Some(format!("{}: `{name}` is not there in {}", rows[0].at, way.name)),
        }
    }
    let more = b.iter().find(|(name, _)| !a.contains_key(*name)).filter(|_| way.beside == Beside::Nothing);
    more.map(|(name, rows)| format!("{}: `{name}` is there only in {}", rows[0].at, way.name))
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

/// A condition that has its own feature of the language may ask for what no way changes, as `overflow_checks`.
/// And what tauten writes into the copy calls the library of the verifier by its name.
pub fn unasked(made: &Made) -> Option<String> {
    let taken = ["vstd", "verus_builtin", "verus_builtin_macros"].map(|n| format!("extern crate {n}"));
    if let Some(r) = made.rows.iter().find(|r| taken.contains(&r.text)) {
        return Some(format!("{}: a crate has the name of the library of the verifier", r.at));
    }
    let f = made.features.iter().find(|f| f.starts_with("cfg_") || *f == "fmt_debug")?;
    Some(format!("the source turns on `{f}`, a condition of compilation that is not compared"))
}

const ON_THE_TARGET: &str = "a condition on the target: the program for another one is not compared, so nothing may ask for it";
/// The conditions on the target of which the compiler expects every value, whatever it is told. So it reports no use of them, and no
/// other target can be tried here. But a name has to stand somewhere in the source, whatever macro puts it into a condition.
const TARGET: [&str; 13] = [
    "target_abi", "target_arch", "target_endian", "target_env", "target_family", "target_feature", "target_has_atomic", "target_has_atomic_load_store", "target_has_atomic_primitive_alignment", "target_object_format", "target_os",
    "target_pointer_width", "target_vendor",
];

/// Where a source has the name of a condition on the target.
pub fn on_the_target(files: &BTreeMap<String, String>) -> Option<String> {
    fn find(tokens: TokenStream) -> Option<usize> {
        tokens.into_iter().find_map(|t| match t {
            TokenTree::Group(g) => find(g.stream()),
            TokenTree::Ident(i) if TARGET.contains(&i.to_string().trim_start_matches("r#")) => Some(i.span().start().line),
            _ => None,
        })
    }
    files.iter().find_map(|(path, text)| match text.parse() {
        Ok(tokens) => find(tokens).map(|n| format!("{path}:{n}: {ON_THE_TARGET}")),
        // As a first line `#!/it's`, which the compiler passes over.
        Err(_) => Some(format!("{path}: it cannot be taken apart into words, so nobody can tell what it has a condition on")),
    })
}

/// The message and its notes.
fn text(m: &serde_json::Value) -> String { format!("{}{}", m["message"], m["rendered"]) }

/// The uses of a condition of the verifier or the reader that the messages of the compiler name.
pub fn reported(messages: &str) -> Vec<String> {
    let all = messages.lines().filter_map(|l| serde_json::from_str::<serde_json::Value>(l).ok());
    all.filter(|m| m["code"]["code"] == "unexpected_cfgs").map(|m| {
        let at = m["spans"].as_array().into_iter().flatten().find(|s| s["is_primary"] == true);
        let at = at.map_or_else(String::new, |s| format!("{}:{}: ", s["file_name"].as_str().unwrap_or("?"), s["line_start"]));
        let what = m["message"].as_str().unwrap_or("a condition");
        if ["`unix`", "`windows`"].iter().any(|n| text(&m).contains(n)) {
            return format!("{at}{ON_THE_TARGET}");
        }
        format!("{at}{what}: only the verifier or the reader sets it, and it stands outside the annotations that there are, each alone in its `cfg_attr`: `tauten::law` and `verus_spec(..)` on a function, `verus_spec(..)` on a loop, and `verifier::external_body` on a function or a type")
    }).collect()
}
