//! What surrounds the rules: Cargo, the reader, and files.
use crate::Check;
use cargo_metadata::{Message, MetadataCommand, TargetKind};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::hash::{DefaultHasher, Hash, Hasher};
use std::io::{BufReader, ErrorKind, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::{env, fs};
use tauten_facts::told;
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
}

/// `target/tauten/result.json`.
#[derive(Serialize)]
struct Record<'a> {
    /// Goes up with every change of what is written here.
    format: u32,
    toolchain: &'a str,
    answer: &'a Answer,
    kernels: &'a [Unit],
    owed: &'a [Duties],
    /// What is wrong in the manifest.
    manifest: &'a [Fault],
    /// The packages of the workspace that are not marked. Nothing is said of them.
    not_kernels: &'a [String],
}
const FORMAT: u32 = 3;

pub type Why = String;

/// What was read of a workspace, and what the rules say of it.
pub struct Read {
    /// The root of the workspace.
    pub root: PathBuf,
    /// Where the files of this tool lie.
    pub target: PathBuf,
    /// Of the effects and the lists alone.
    pub kernels: Answer,
    /// With the laws that are missing.
    pub answer: Answer,
    /// One for each unit of a kernel, with where it came from.
    pub duties: Vec<Duties>,
    pub from: Vec<From>,
    pub manifest: Vec<Fault>,
    /// The bytes of the facts, in the order of the units.
    pub facts: Vec<Vec<u8>>,
    /// The reader, and the toolchain that it reads for.
    pub reader: PathBuf,
    pub sysroot: String,
}
/// Where the text of a unit lies.
pub struct From {
    /// Of a library; nothing else can be handed to the verifier.
    pub library: bool,
    pub name: String,
    /// Below the root of the workspace.
    pub source: PathBuf,
    pub edition: String,
    /// The list of the files that the compiler read.
    pub files: PathBuf,
    /// The variables that the source reads while it is compiled.
    pub variables: Vec<String>,
    /// What Cargo asked of the compiler.
    pub asked: Vec<String>,
    facts: PathBuf,
    package: String,
    /// The directory of its manifest.
    directory: PathBuf,
}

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
    let members: BTreeMap<_, _> = metadata.workspace_packages().into_iter().map(|p| (p.id.clone(), p)).collect();

    let policy = root.join("tauten.toml");
    let text = fs::read_to_string(&policy).map_err(|e| format!("{}: {e}", policy.display()))?;
    let Policy { kernels, waived } = toml::from_str(&text).map_err(|e| format!("{}: {e}", policy.display()))?;
    if let Some(name) = kernels.iter().find(|k| !members.values().any(|p| p.name.as_str() == k.as_str())) {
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
    fs::create_dir_all(target.join("facts")).map_err(|e| format!("{}: {e}", target.display()))?;
    let target = target.canonicalize().map_err(|e| format!("{}: {e}", target.display()))?;
    let (facts, result) = (target.join("facts"), target.join("result.json"));
    // Nobody takes an older result for this one.
    if let Err(e) = fs::remove_file(&result)
        && e.kind() != ErrorKind::NotFound
    {
        return Err(format!("{}: {e}", result.display()));
    }

    let (reader, id) = reader()?;
    let directories = members.values().filter(|p| kernels.contains(p.name.as_str())).filter_map(|p| p.manifest_path.parent());
    let directories: Vec<&str> = directories.map(|d| d.as_str()).collect();
    let mut cargo = Command::new(env::var_os("CARGO").unwrap_or_else(|| "cargo".into()));
    cargo.args(["check", "--workspace", "--message-format=json-render-diagnostics"]).args(&handed);
    cargo.arg("--manifest-path").arg(root.join("Cargo.toml")).arg("--target-dir").arg(target.join("build"));
    cargo.env("RUSTC_WRAPPER", &reader).env_remove("RUSTC_WORKSPACE_WRAPPER");
    cargo.env(told::KERNELS, directories.join("\n")).env(told::FACTS, &facts).env(told::READER, &id).env(told::SYSROOT, &sysroot);
    let mut build = cargo.stdout(Stdio::piped()).spawn().map_err(|e| format!("cargo: {e}"))?;
    let messages = BufReader::new(build.stdout.take().ok_or("cargo has no output")?);
    let mut files: Vec<From> = vec![];
    for m in Message::parse_stream(messages) {
        let Message::CompilerArtifact(a) = m.map_err(|e| format!("cargo: {e}"))? else { continue };
        let Some(package) = members.get(&a.package_id) else { continue };
        if a.target.kind.contains(&TargetKind::CustomBuild) {
            continue;
        }
        let file = a.filenames.first().and_then(|f| f.file_stem()).ok_or_else(|| format!("cargo names no file of `{}`", a.target.name))?;
        let stem = file.strip_prefix("lib").unwrap_or(file);
        files.push(From {
            library: a.target.kind.iter().any(|k| matches!(k, TargetKind::Lib | TargetKind::RLib)),
            name: a.target.name.replace('-', "_"),
            source: a.target.src_path.strip_prefix(&metadata.workspace_root).unwrap_or(&a.target.src_path).into(),
            edition: a.target.edition.to_string(),
            files: a.filenames[0].with_file_name(format!("{stem}.d")).into(),
            variables: vec![],
            asked: vec![],
            facts: facts.join(format!("{stem}.facts")),
            package: package.name.to_string(),
            directory: package.manifest_path.parent().map_or_else(PathBuf::new, Into::into),
        });
    }
    let done = build.wait().map_err(|e| format!("cargo: {e}"))?;
    if !done.success() {
        return Err(format!("the workspace was not read to its end ({done})"));
    }

    files.sort_by(|a, b| (&a.package, &a.facts).cmp(&(&b.package, &b.facts)));
    let (mut units, mut duties, mut from, mut all) = (vec![], vec![], vec![], vec![]);
    let mut manifest: Vec<Fault> = members.values().filter(|p| kernels.contains(p.name.as_str())).filter(|p| p.targets.iter().any(|t| t.kind.contains(&TargetKind::CustomBuild))).map(|p| Fault {
        at: None,
        text: format!("the kernel `{}` has a build script, which can write its source or change how it is compiled: a kernel has none", p.name),
    }).collect();
    for mut file in files {
        if let Some((unit, owed, bytes)) = judged(&file.package, &file.facts, &id, &lists, kernels.contains(&file.package), &waived)? {
            manifest.extend(strange(root, &file)?);
            let asked = file.facts.with_extension("asked");
            let asked = fs::read_to_string(&asked).map_err(|e| format!("{}: {e}", asked.display()))?;
            file.asked = asked.split('\0').map(str::to_owned).collect();
            file.variables = unit.environment.iter().map(|(name, _)| name.clone()).collect();
            units.push(unit);
            duties.push(owed);
            from.push(file);
            all.push(bytes);
        }
    }
    manifest.extend(tauten_rules::unused(&waived, &duties));
    let kernels_answer = tauten_rules::answer(&kernels, &units);
    let missing = duties.iter().any(Duties::refused) || !manifest.is_empty();
    let answer = if missing && kernels_answer == Answer::Accepted { Answer::Refused } else { kernels_answer.clone() };
    let not_kernels: Vec<String> = members.values().map(|p| p.name.to_string()).filter(|p| !kernels.contains(p)).collect();
    let record = Record { format: FORMAT, toolchain: lists.toolchain(), answer: &answer, kernels: &units, owed: &duties, manifest: &manifest, not_kernels: &not_kernels };
    let text = serde_json::to_string_pretty(&record).map_err(|e| e.to_string())?;
    fs::write(&result, text).map_err(|e| format!("{}: {e}", result.display()))?;
    print(&record).map_err(|e| format!("the output: {e}"))?;
    Ok(Read { root: root.to_owned(), target, kernels: kernels_answer, answer, duties, from, manifest, facts: all, reader, sysroot })
}

/// The files in a list of the compiler: each has a line of its own, `name:`, with a backslash before a space in the name.
pub fn sources(list: &Path) -> Result<Vec<String>, Why> {
    let text = fs::read_to_string(list).map_err(|e| format!("{}: {e}", list.display()))?;
    let names = text.lines().filter(|l| !l.starts_with('#')).filter_map(|l| l.strip_suffix(':'));
    Ok(names.map(|n| n.replace("\\ ", " ")).collect())
}

/// The files that the compiler read for a kernel and that are not of its package: nobody could say who writes them.
fn strange(root: &Path, from: &From) -> Result<Vec<Fault>, Why> {
    let own = from.directory.canonicalize().map_err(|e| format!("{}: {e}", from.directory.display()))?;
    let mut found = vec![];
    for file in sources(&from.files)? {
        let inside = root.join(&file).canonicalize().ok().and_then(|f| f.strip_prefix(&own).ok().map(Path::to_path_buf));
        // What Cargo writes lies in `target`.
        if inside.is_none_or(|f| f.starts_with("target")) {
            found.push(Fault { at: None, text: format!("the kernel `{}` is compiled from {file}, which is no source of its package", from.package) });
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

/// The judgement about one unit, or none if its package is not marked. That there are no facts is an error, and so is it if they
/// are not the ones that this run asked for.
fn judged(package: &str, file: &Path, reader: &str, lists: &Lists, marked: bool, waived: &[Waiver]) -> Result<Option<(Unit, Duties, Vec<u8>)>, Why> {
    let at = |why: String| format!("the facts of `{package}`, {}: {why}", file.display());
    let bytes = fs::read(file).map_err(|e| at(format!("{e}; remove the directory `tauten` above them, and run again")))?;
    let facts = tauten_facts::read(&bytes).map_err(|e| at(e.to_string()))?;
    if (facts.header.package.as_str(), facts.header.reader.as_str(), facts.header.kernel) != (package, reader, marked) {
        return Err(at("they are of another run".into()));
    }
    match tauten_rules::judge(&facts, lists) {
        Outcome::NotAKernel => Ok(None),
        Outcome::OtherToolchain { facts, lists } => Err(at(format!("they are of rustc {facts}, and the lists are for rustc {lists}"))),
        Outcome::Kernel(unit) => Ok(Some((unit, tauten_rules::duties(&facts, waived), bytes))),
    }
}

fn print(r: &Record<'_>) -> std::io::Result<()> {
    let mut out = std::io::BufWriter::new(std::io::stdout().lock());
    for u in r.kernels {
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
    for d in r.owed {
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
    for f in r.manifest {
        writeln!(out, "tauten.toml: {} (rule L)", f.text)?;
    }
    for u in r.kernels {
        let refused = u.functions.iter().filter(|f| !f.accepted).count();
        writeln!(out, "kernel {} ({}): {} functions, {refused} refused; {} items refused", u.package, u.unit, u.functions.len(), u.items.len())?;
        for (name, value) in &u.environment {
            writeln!(out, "  compiled with the variable {name} = {value:?}, which no rule judges")?;
        }
    }
    for d in r.owed {
        let count = |which: fn(&State) -> bool| d.owes.iter().filter(|o| which(&o.state)).count();
        let (laws, waived) = (count(|s| matches!(s, State::Law(_))), count(|s| matches!(s, State::Waived(_))));
        let missing = count(|s| *s == State::OwesALaw);
        writeln!(out, "  {} functions owe a law: {laws} have one, {waived} waived, {missing} without", d.owes.len())?;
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
