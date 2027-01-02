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
use tauten_rules::{Answer, Lists, Outcome, Unit};

/// `tauten.toml` beside the manifest of the workspace. A key that nobody reads is an error.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Policy {
    /// The packages that are kernels.
    kernels: BTreeSet<String>,
}

/// `target/tauten/result.json`.
#[derive(Serialize)]
struct Record<'a> {
    /// Goes up with every change of what is written here.
    format: u32,
    toolchain: &'a str,
    answer: &'a Answer,
    kernels: &'a [Unit],
    /// The packages of the workspace that are not marked. Nothing is said of them.
    not_kernels: Vec<&'a str>,
}
const FORMAT: u32 = 1;

type Why = String;

fn said_by(command: &mut Command) -> Result<String, Why> {
    let out = command.stderr(Stdio::inherit()).output().map_err(|e| format!("{command:?}: {e}"))?;
    if !out.status.success() {
        return Err(format!("{command:?}: {}", out.status));
    }
    String::from_utf8(out.stdout).map(|s| s.trim().to_owned()).map_err(|e| format!("{command:?}: {e}"))
}

pub fn check(options: &Check) -> Result<Answer, Why> {
    let mut metadata = MetadataCommand::new();
    if let Some(path) = &options.manifest_path {
        metadata.manifest_path(path);
    }
    let handed = [(options.locked, "--locked"), (options.offline, "--offline")];
    let handed: Vec<String> = handed.into_iter().filter(|(on, _)| *on).map(|(_, flag)| flag.to_owned()).collect();
    let metadata = metadata.no_deps().other_options(handed.clone()).exec().map_err(|e| e.to_string())?;
    let root = metadata.workspace_root.as_std_path();
    let members: BTreeMap<_, _> = metadata.workspace_packages().into_iter().map(|p| (p.id.clone(), p)).collect();

    let policy = root.join("tauten.toml");
    let text = fs::read_to_string(&policy).map_err(|e| format!("{}: {e}", policy.display()))?;
    let Policy { kernels } = toml::from_str(&text).map_err(|e| format!("{}: {e}", policy.display()))?;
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
    cargo.env(told::KERNELS, directories.join("\n")).env(told::FACTS, &facts).env(told::READER, &id).env(told::SYSROOT, sysroot);
    let mut build = cargo.stdout(Stdio::piped()).spawn().map_err(|e| format!("cargo: {e}"))?;
    let messages = BufReader::new(build.stdout.take().ok_or("cargo has no output")?);
    let mut files: Vec<(&str, PathBuf)> = vec![];
    for m in Message::parse_stream(messages) {
        let Message::CompilerArtifact(a) = m.map_err(|e| format!("cargo: {e}"))? else { continue };
        let Some(package) = members.get(&a.package_id) else { continue };
        if a.target.kind.contains(&TargetKind::CustomBuild) {
            continue;
        }
        let file = a.filenames.first().and_then(|f| f.file_stem()).ok_or_else(|| format!("cargo names no file of `{}`", a.target.name))?;
        files.push((package.name.as_str(), facts.join(format!("{}.facts", file.strip_prefix("lib").unwrap_or(file)))));
    }
    let done = build.wait().map_err(|e| format!("cargo: {e}"))?;
    if !done.success() {
        return Err(format!("the workspace was not read to its end ({done})"));
    }

    files.sort();
    let mut units = vec![];
    for (package, file) in &files {
        units.extend(judged(package, file, &id, &lists, kernels.contains(*package))?);
    }
    let answer = tauten_rules::answer(&kernels, &units);
    let not_kernels: Vec<&str> = members.values().map(|p| p.name.as_str()).filter(|p| !kernels.contains(*p)).collect();
    let record = Record { format: FORMAT, toolchain: lists.toolchain(), answer: &answer, kernels: &units, not_kernels };
    let text = serde_json::to_string_pretty(&record).map_err(|e| e.to_string())?;
    fs::write(&result, text).map_err(|e| format!("{}: {e}", result.display()))?;
    print(&record).map_err(|e| format!("the output: {e}"))?;
    Ok(answer)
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
fn judged(package: &str, file: &Path, reader: &str, lists: &Lists, marked: bool) -> Result<Option<Unit>, Why> {
    let at = |why: String| format!("the facts of `{package}`, {}: {why}", file.display());
    let bytes = fs::read(file).map_err(|e| at(format!("{e}; remove the directory `tauten` above them, and run again")))?;
    let facts = tauten_facts::read(&bytes).map_err(|e| at(e.to_string()))?;
    if (facts.header.package.as_str(), facts.header.reader.as_str(), facts.header.kernel) != (package, reader, marked) {
        return Err(at("they are of another run".into()));
    }
    match tauten_rules::judge(&facts, lists) {
        Outcome::NotAKernel => Ok(None),
        Outcome::OtherToolchain { facts, lists } => Err(at(format!("they are of rustc {facts}, and the lists are for rustc {lists}"))),
        Outcome::Kernel(unit) => Ok(Some(unit)),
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
    for u in r.kernels {
        let refused = u.functions.iter().filter(|f| !f.accepted).count();
        writeln!(out, "kernel {} ({}): {} functions, {refused} refused; {} items refused", u.package, u.unit, u.functions.len(), u.items.len())?;
        for (name, value) in &u.environment {
            writeln!(out, "  compiled with the variable {name} = {value:?}, which no rule judges")?;
        }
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
