//! What surrounds the rules: Cargo, the reader, and files.
use crate::Check;
use crate::build::{Cargo, Compiled, Released, artifacts, in_no_build, together};
use cargo_metadata::{MetadataCommand, Package};
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;
use std::hash::{DefaultHasher, Hash, Hasher};
use std::io::{ErrorKind, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::{env, fs};
use tauten_engines::names::{hash_of_all, hex};
use tauten_engines::same::{Asked, asked};
use tauten_facts::Facts;
use tauten_rules::{Answer, Duties, Fault, Lists, Outcome, State, Unit, Waiver};

/// `tauten.toml` beside the manifest of the workspace. A key that nobody reads is an error.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Policy {
    /// The packages that are kernels.
    kernels: BTreeSet<String>,
    /// The functions that owe no law, each with the reason. Each counts.
    #[serde(default)]
    waived: Vec<Waiver>,
    /// What is released. Each is judged as it is built, and nothing is said of any other build.
    #[serde(default)]
    released: Vec<Released>,
}

/// `target/tauten/result.json`.
#[derive(Serialize)]
struct Record<'a> {
    /// Goes up with every change of what is written here.
    format: u32,
    toolchain: &'a str,
    answer: &'a Answer,
    builds: &'a [One],
    /// The packages of the workspace that are not marked. Nothing is said of them.
    not_kernels: &'a [String],
}
const FORMAT: u32 = 4;

pub type Why = String;

/// What was read of a workspace, and what the rules say of it.
pub struct Read {
    /// The root of the workspace.
    pub root: PathBuf,
    /// Where the files of this tool lie.
    pub target: PathBuf,
    pub answer: Answer,
    pub builds: Vec<One>,
    /// The reader, and the toolchain that it reads for.
    pub reader: PathBuf,
    pub sysroot: String,
}
/// One build, and what the rules say of the kernels in it.
#[derive(Serialize)]
pub struct One {
    /// The artifacts in which the kernels are compiled like this.
    pub artifacts: Vec<String>,
    /// Of every argument that Cargo hands to the compiler for each kernel, and of the libraries of the toolchain.
    pub hash: String,
    /// With the laws that are missing.
    pub answer: Answer,
    /// Of the effects and the lists alone.
    #[serde(skip)]
    pub effects: Answer,
    pub kernels: Vec<Unit>,
    /// One for each unit of a kernel, with where it came from.
    pub owed: Vec<Duties>,
    #[serde(skip)]
    pub from: Vec<From>,
    /// What is wrong in the manifests and in the build.
    pub manifest: Vec<Fault>,
}
/// Where the text of a unit lies, and how it is compiled.
pub struct From {
    /// What Cargo asked of the compiler.
    pub asked: Asked,
    /// What the compiler made of that: each condition that holds, and the rest.
    pub build: tauten_facts::Build,
    /// Below the root of the workspace.
    pub source: String,
    /// The list of the files that the compiler read.
    pub files: PathBuf,
    /// The bytes of the facts.
    pub facts: Vec<u8>,
}
impl From {
    pub fn value(&self, flag: &str) -> &str { self.asked.value(flag).unwrap_or_default() }
    /// Nothing but a library can be handed to the verifier.
    pub fn library(&self) -> bool { ["lib", "rlib"].contains(&self.value("--crate-type")) }
}

/// Of several texts.
pub fn sha(parts: &[&[u8]]) -> String { hex(&hash_of_all(parts.iter().copied())) }
pub fn text_of(path: &Path) -> Result<String, Why> { fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display())) }

pub fn said_by(command: &mut Command) -> Result<String, Why> {
    let out = command.stderr(Stdio::inherit()).output().map_err(|e| format!("{command:?}: {e}"))?;
    if !out.status.success() {
        return Err(format!("{command:?}: {}", out.status));
    }
    String::from_utf8(out.stdout).map(|s| s.trim().to_owned()).map_err(|e| format!("{command:?}: {e}"))
}

pub fn check(options: &Check) -> Result<Answer, Why> {
    read(options).map(|read| read.answer)
}

/// Takes the results of older runs away, of `check` and of `test`.
fn forget(target: &Path) -> Result<(), Why> {
    let (runs, result) = (target.join("tauten").join("run"), target.join("tauten").join("result.json"));
    for (place, done) in [(&runs, fs::remove_dir_all(&runs)), (&result, fs::remove_file(&result))] {
        if let Err(e) = done
            && e.kind() != ErrorKind::NotFound
        {
            return Err(format!("{}: {e}", place.display()));
        }
    }
    Ok(())
}

/// The first thing is that the result of an older run goes. However this run ends, nobody can take that one for its own.
pub fn read(options: &Check) -> Result<Read, Why> {
    let mut metadata = MetadataCommand::new();
    if let Some(path) = &options.manifest_path {
        metadata.manifest_path(path);
    }
    let handed = [(options.locked, "--locked"), (options.offline, "--offline")];
    let handed: Vec<String> = handed.into_iter().filter(|(on, _)| *on).map(|(_, flag)| flag.to_owned()).collect();
    let metadata = metadata.no_deps().other_options(handed.clone()).exec();
    match &metadata {
        Ok(m) => forget(options.target_dir.as_deref().unwrap_or(m.target_directory.as_std_path()))?,
        // Cargo cannot say where it builds, for a manifest that it cannot read. Then the places where it would.
        Err(_) => {
            let from = options.manifest_path.as_deref().and_then(Path::parent).map_or_else(|| ".".into(), Path::to_path_buf);
            let from = from.canonicalize().unwrap_or(from);
            let above = from.ancestors().filter(|d| d.join("tauten.toml").exists()).map(|d| d.join("target"));
            let told = options.target_dir.clone().into_iter().chain(env::var_os("CARGO_TARGET_DIR").map(PathBuf::from));
            told.chain(above).try_for_each(|d| forget(&d))?;
        }
    }
    let metadata = metadata.map_err(|e| e.to_string())?;
    let root = metadata.workspace_root.as_std_path();
    let members = metadata.workspace_packages();

    let policy = root.join("tauten.toml");
    let text = fs::read_to_string(&policy).map_err(|e| format!("{}: {e}", policy.display()))?;
    let Policy { kernels, waived, released } = toml::from_str(&text).map_err(|e| format!("{}: {e}", policy.display()))?;
    if let Some(name) = kernels.iter().find(|k| !members.iter().any(|p| p.name.as_str() == k.as_str())) {
        return Err(format!("{}: the workspace has no package `{name}`", policy.display()));
    }

    let lists = Lists::built_in().map_err(|e| e.to_string())?;
    let rustc = |args: &[&str]| said_by(Command::new(env::var_os("RUSTC").unwrap_or_else(|| "rustc".into())).args(args).current_dir(root));
    let toolchain = rustc(&["--version"])?;
    if toolchain.strip_prefix("rustc ") != Some(lists.toolchain()) {
        return Err(format!("the workspace is built with {toolchain}, and this tauten reads rustc {} only", lists.toolchain()));
    }
    let sysroot = rustc(&["--print", "sysroot"])?;

    let target = options.target_dir.as_deref().unwrap_or(metadata.target_directory.as_std_path()).join("tauten");
    fs::create_dir_all(&target).map_err(|e| format!("{}: {e}", target.display()))?;
    let target = target.canonicalize().map_err(|e| format!("{}: {e}", target.display()))?;
    let result = target.join("result.json");
    // Nobody takes an older result for this one.
    if let Err(e) = fs::remove_file(&result)
        && e.kind() != ErrorKind::NotFound
    {
        return Err(format!("{}: {e}", result.display()));
    }

    let (reader, id) = reader()?;
    let cargo = Cargo { root, handed: &handed, reader: &reader, id: &id, sysroot: &sysroot, kernels: &kernels, members: &members };
    // Every unit is read again each time: then no file of an older run can be taken for one of this.
    let place = target.join("builds");
    if let Err(e) = fs::remove_dir_all(&place)
        && e.kind() != ErrorKind::NotFound
    {
        return Err(format!("{}: {e}", place.display()));
    }
    let mut all = vec![];
    let mut general = cargo.between()?;
    for (n, artifact) in artifacts(&released, &metadata)?.into_iter().enumerate() {
        let made = cargo.made(&artifact, &place.join(n.to_string()))?;
        all.push((artifact, made));
    }
    let inside: Vec<BTreeSet<String>> = all.iter().map(|(_, m)| m.inside.clone()).collect();
    general.extend(in_no_build(&kernels, &inside));
    // An artifact without a kernel has nothing to judge, as long as another one has.
    let some = inside.iter().any(|i| !i.is_empty());
    let mut builds = vec![];
    for (artifacts, made) in together(all.into_iter().filter(|(_, m)| !some || !m.inside.is_empty()).collect()) {
        let (mut units, mut owed, mut from, mut facts) = (vec![], vec![], vec![], vec![]);
        let mut manifest = made.faults;
        for k in made.kernels {
            let (unit, duties, one, read) = judged(root, k, &id, &lists, &waived, &members, &mut manifest)?;
            units.push(unit);
            owed.push(duties);
            from.push(one);
            facts.push(read);
        }
        let facts: Vec<&Facts> = facts.iter().collect();
        manifest.extend(tauten_rules::not_a_leaf(&facts));
        manifest.extend(facts.iter().flat_map(|f| tauten_rules::not_judged(f)));
        let effects = tauten_rules::answer(&made.inside, &units);
        builds.push(One { artifacts: artifacts.into_iter().map(|a| a.name).collect(), hash: made.hash, answer: effects.clone(), effects, kernels: units, owed, from, manifest });
    }
    let duties: Vec<&Duties> = builds.iter().flat_map(|b| &b.owed).collect();
    general.extend(tauten_rules::unused(&waived, &duties));
    for b in &mut builds {
        b.manifest.extend(general.iter().cloned());
        // Something in the manifests kept the compiler from a kernel, and that is said.
        if b.kernels.is_empty() && !b.manifest.is_empty() {
            b.effects = Answer::Refused;
            b.answer = Answer::Refused;
        }
        let missing = b.owed.iter().any(Duties::refused) || !b.manifest.is_empty();
        if missing && b.effects == Answer::Accepted {
            b.answer = Answer::Refused;
        }
    }
    let answer = worst(builds.iter().map(|b| &b.answer));
    let not_kernels: Vec<String> = members.iter().map(|p| p.name.to_string()).filter(|p| !kernels.contains(p)).collect();
    let record = Record { format: FORMAT, toolchain: lists.toolchain(), answer: &answer, builds: &builds, not_kernels: &not_kernels };
    let text = serde_json::to_string_pretty(&record).map_err(|e| e.to_string())?;
    fs::write(&result, text).map_err(|e| format!("{}: {e}", result.display()))?;
    print(&record).map_err(|e| format!("the output: {e}"))?;
    Ok(Read { root: root.to_owned(), target, answer, builds, reader, sysroot })
}

/// The answer of several builds: one that is refused is no better for another one that is not.
pub fn worst<'a>(all: impl Iterator<Item = &'a Answer>) -> Answer {
    let rank = |a: &Answer| match a {
        Answer::Refused => 2,
        Answer::NothingJudged(_) => 1,
        Answer::Accepted => 0,
    };
    all.max_by_key(|a| rank(a)).cloned().unwrap_or(Answer::NothingJudged(vec![]))
}

/// The files in a list of the compiler: each has a line of its own, `name:`, with a backslash before a space in the name.
pub fn sources(list: &Path) -> Result<Vec<String>, Why> {
    let text = fs::read_to_string(list).map_err(|e| format!("{}: {e}", list.display()))?;
    let names = text.lines().filter(|l| !l.starts_with('#')).filter_map(|l| l.strip_suffix(':'));
    Ok(names.map(|n| n.replace("\\ ", " ")).collect())
}

/// The files that the compiler read for a kernel and that are not of its package: nobody could say who writes them.
fn strange(root: &Path, package: &Package, files: &Path) -> Result<Vec<Fault>, Why> {
    let own = package.manifest_path.parent().map_or_else(PathBuf::new, Into::into);
    let own = own.canonicalize().map_err(|e| format!("{}: {e}", own.display()))?;
    let mut found = vec![];
    for file in sources(files)? {
        let inside = root.join(&file).canonicalize().ok().and_then(|f| f.strip_prefix(&own).ok().map(Path::to_path_buf));
        // What Cargo writes lies in `target`.
        if inside.is_none_or(|f| f.starts_with("target")) {
            found.push(Fault { at: None, text: format!("the kernel `{}` is compiled from {file}, which is no source of its package", package.name) });
        }
    }
    Ok(found)
}

/// The reader lies beside this program. What it is known by is a hash of it, so that another one reads everything again.
fn reader() -> Result<(PathBuf, String), Why> {
    let own = env::current_exe().map_err(|e| e.to_string())?;
    let reader = own.with_file_name(format!("tauten-reader{}", env::consts::EXE_SUFFIX));
    let bytes = fs::read(&reader).map_err(|e| format!("{}: {e}", reader.display()))?;
    let mut hash = DefaultHasher::new();
    bytes.hash(&mut hash);
    Ok((reader, format!("{:016x}", hash.finish())))
}

/// The judgement about one unit. That its facts are not the ones that this run asked for is an error.
fn judged(root: &Path, k: Compiled, reader: &str, lists: &Lists, waived: &[Waiver], members: &[&Package], manifest: &mut Vec<Fault>) -> Result<(Unit, Duties, From, Facts), Why> {
    let at = |why: String| format!("the facts in {}: {why}", k.facts.display());
    let bytes = fs::read(&k.facts).map_err(|e| at(e.to_string()))?;
    let facts = tauten_facts::read(&bytes).map_err(|e| at(e.to_string()))?;
    let package = members.iter().find(|p| p.name.as_str() == facts.header.package).ok_or_else(|| at("they are of no package of the workspace".into()))?;
    if (facts.header.reader.as_str(), facts.header.kernel) != (reader, true) {
        return Err(at("they are of another run".into()));
    }
    // What is in an argument that stands for more of them nobody has read.
    let asked = asked(&k.asked).map_err(at)?;
    let missing = |what: &str| at(format!("Cargo gave the compiler no {what}"));
    let source = asked.root().ok_or_else(|| missing("source"))?.to_owned();
    let (out, name) = (asked.value("--out-dir").ok_or_else(|| missing("directory"))?, asked.value("--crate-name").ok_or_else(|| missing("name"))?);
    let files = Path::new(out).join(format!("{name}{}.d", asked.code("extra-filename").unwrap_or_default()));
    manifest.extend(strange(root, package, &files)?);
    match tauten_rules::judge(&facts, lists) {
        Outcome::NotAKernel => Err(at("they are of no kernel".into())),
        Outcome::OtherToolchain { facts, lists } => Err(at(format!("they are of rustc {facts}, and the lists are for rustc {lists}"))),
        Outcome::Kernel(unit) => {
            let from = From { asked, build: facts.header.build.clone(), source, files, facts: bytes };
            Ok((unit, tauten_rules::duties(&facts, waived), from, facts))
        }
    }
}

/// What a build is, for the reader: what it is for, and how the kernels are compiled in it.
pub fn named(b: &One) -> String {
    let how: BTreeSet<String> = b.from.iter().map(|f| {
        let features: Vec<&str> = f.build.cfg.iter().filter_map(|c| c.strip_prefix("feature=")).map(|f| f.trim_matches('"')).collect();
        let features = if features.is_empty() { "no feature".to_owned() } else { format!("features {}", features.join(" ")) };
        format!("`{}` for {}, {features}, overflow checks {}, panic {}", f.value("--crate-name"), f.build.target, if f.build.overflow_checks { "on" } else { "off" }, f.build.panic)
    }).collect();
    format!("{}\n  kernels: {}\n  the invocations of the compiler: {}", b.artifacts.join("; "), how.into_iter().collect::<Vec<_>>().join("; "), b.hash.get(..16).unwrap_or("none"))
}

fn print(r: &Record<'_>) -> std::io::Result<()> {
    let mut out = std::io::BufWriter::new(std::io::stdout().lock());
    for (n, b) in r.builds.iter().enumerate() {
        writeln!(out, "build {} of {}: {}", n + 1, r.builds.len(), named(b))?;
        one(b, &mut out)?;
    }
    if !r.not_kernels.is_empty() {
        writeln!(out, "not marked as kernels, and not judged: {}", r.not_kernels.join(", "))?;
    }
    match r.answer {
        Answer::Accepted => writeln!(out, "accepted")?,
        Answer::Refused => writeln!(out, "refused")?,
        Answer::NothingJudged(p) if p.is_empty() => writeln!(out, "no answer: no package is marked as a kernel")?,
        Answer::NothingJudged(p) => writeln!(out, "no answer: no kernel function in {}", p.join(", "))?,
    }
    out.flush()
}

fn one(r: &One, out: &mut impl Write) -> std::io::Result<()> {
    for u in &r.kernels {
        for i in &u.items {
            let at = i.at.as_ref().map_or_else(|| u.package.clone(), ToString::to_string);
            writeln!(out, "{at}: {}: {} (rule C)", i.name, i.text)?;
        }
        for f in &u.functions {
            // The same thing twice on one line is said once.
            let mut said = BTreeSet::new();
            for reason in f.own.iter().chain(&f.below).chain(&f.signature) {
                let line = format!("{}: {}: {reason} (rule {:?})", reason.at, f.name, reason.rule);
                if !said.contains(&line) {
                    writeln!(out, "{line}")?;
                    said.insert(line);
                }
            }
        }
    }
    for d in &r.owed {
        for f in &d.faults {
            writeln!(out, "{}: {} (rule L)", f.at.as_ref().map_or_else(|| d.package.clone(), ToString::to_string), f.text)?;
        }
        for o in &d.owes {
            let state = match &o.state {
                State::Law(laws) => format!("law found: {}", laws.join(", ")),
                State::Waived(why) => format!("waived: {why}"),
                State::OwesALaw => "OWES A LAW (rule L)".into(),
            };
            writeln!(out, "{}: {}: {}: {state}", o.at, o.function, o.choice)?;
        }
        for (function, why) in &d.nothing {
            writeln!(out, "  {function} owes nothing: {why}")?;
        }
    }
    for f in &r.manifest {
        writeln!(out, "tauten.toml: {} (rule L)", f.text)?;
    }
    for u in &r.kernels {
        let refused = u.functions.iter().filter(|f| !f.accepted).count();
        writeln!(out, "kernel {} ({}): {} functions, {refused} refused; {} items refused", u.package, u.unit, u.functions.len(), u.items.len())?;
        for (name, value) in &u.environment {
            writeln!(out, "  compiled with the variable {name} = {value:?}, which no rule judges")?;
        }
    }
    for d in &r.owed {
        let count = |which: fn(&State) -> bool| d.owes.iter().filter(|o| which(&o.state)).count();
        let (laws, waived) = (count(|s| matches!(s, State::Law(_))), count(|s| matches!(s, State::Waived(_))));
        let missing = count(|s| *s == State::OwesALaw);
        writeln!(out, "  {} functions owe a law: {laws} have one, {waived} waived, {missing} without", d.owes.len())?;
    }
    Ok(())
}
