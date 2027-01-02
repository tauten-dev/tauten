//! Which builds are judged, and how Cargo makes them.
//!
//! For each artifact that is released Cargo is asked for its graph of units, which says which crates are in it and with which features,
//! and is then told to build it, with the reader in the place of the compiler. So what a kernel is compiled with is what Cargo hands
//! to the compiler, argument by argument, and nobody puts it together a second time. The rest of the artifact is not compiled: a
//! kernel needs nothing of it.
use crate::run::{Why, sha, text_of};
use cargo_metadata::{Metadata, Package, TargetKind};
use serde::Deserialize;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::{env, fs};
use tauten_facts::told;
use tauten_rules::Fault;

/// One `[[released]]` of `tauten.toml`. A key that nobody reads is an error.
#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "kebab-case")]
pub struct Released {
    /// Without it, every program and library of the workspace, built together: then Cargo joins what each of them wants of a kernel.
    pub package: Option<String>,
    /// One of its programs. Without it, its library.
    pub binary: Option<String>,
    #[serde(default = "release")]
    pub profile: String,
    /// The target, as the compiler names it. Without it, the machine that builds.
    pub target: Option<String>,
    #[serde(default)]
    pub features: Vec<String>,
    #[serde(default = "yes")]
    pub default_features: bool,
}
fn release() -> String { "release".into() }
fn yes() -> bool { true }

/// What Cargo is asked to build.
#[derive(Debug, Clone)]
pub struct Artifact {
    /// For the reader of the result.
    pub name: String,
    arguments: Vec<String>,
}

/// The artifacts that `tauten.toml` lists. With none, those of `cargo build --release`: each program of the workspace by itself, since
/// Cargo joins the features of what it builds together, or the libraries if there is no program.
pub fn artifacts(listed: &[Released], metadata: &Metadata) -> Result<Vec<Artifact>, Why> {
    let members = metadata.workspace_packages();
    let bins = |p: &Package| p.targets.iter().filter(|t| t.kind.contains(&TargetKind::Bin)).map(|t| t.name.clone()).collect::<Vec<_>>();
    if listed.is_empty() {
        let programs = members.iter().flat_map(|p| bins(p).into_iter().map(|b| (p.name.to_string(), b)));
        let mut all: Vec<Artifact> = programs.map(|(package, b)| artifact(&Released { package: Some(package), binary: Some(b), ..everything() })).collect();
        if all.is_empty() {
            all.push(artifact(&everything()));
        }
        return Ok(all);
    }
    for r in listed {
        let Some(name) = &r.package else {
            if let Some(b) = &r.binary {
                return Err(format!("tauten.toml: `released` names the program `{b}` and not its package"));
            }
            continue;
        };
        let Some(p) = members.iter().find(|p| p.name.as_str() == name) else {
            return Err(format!("tauten.toml: `released` names the package `{name}`, which the workspace has not"));
        };
        if let Some(b) = r.binary.as_ref().filter(|b| !bins(p).contains(b)) {
            return Err(format!("tauten.toml: the package `{name}` has no program `{b}`"));
        }
    }
    Ok(listed.iter().map(artifact).collect())
}

/// What `cargo build --release` builds.
fn everything() -> Released { Released { package: None, binary: None, profile: release(), target: None, features: vec![], default_features: true } }

fn artifact(r: &Released) -> Artifact {
    let (mut arguments, mut name) = match (&r.package, &r.binary) {
        (None, _) => (vec!["--workspace".to_owned()], "the whole workspace".to_owned()),
        (Some(p), Some(b)) => (vec!["--package".to_owned(), p.clone(), "--bin".into(), b.clone()], format!("the program `{b}` of `{p}`")),
        (Some(p), None) => (vec!["--package".to_owned(), p.clone(), "--lib".into()], format!("the library of `{p}`")),
    };
    arguments.extend(["--profile".to_owned(), r.profile.clone()]);
    name += &format!(", profile {}", r.profile);
    if let Some(t) = &r.target {
        arguments.extend(["--target".to_owned(), t.clone()]);
        name += &format!(", target {t}");
    }
    if !r.default_features {
        arguments.push("--no-default-features".into());
        name += ", without the default features";
    }
    if !r.features.is_empty() {
        arguments.push(format!("--features={}", r.features.join(",")));
        name += &format!(", features {}", r.features.join(" "));
    }
    Artifact { name, arguments }
}

/// What every build of one run has in common.
pub struct Cargo<'a> {
    pub root: &'a Path,
    /// As they were given to this program.
    pub handed: &'a [String],
    pub reader: &'a Path,
    pub id: &'a str,
    pub sysroot: &'a str,
    pub kernels: &'a BTreeSet<String>,
    pub members: &'a [&'a Package],
}

/// One kernel in one build.
pub struct Compiled {
    /// Where the facts about it lie; what was asked of the compiler has the same name.
    pub facts: PathBuf,
    /// What Cargo asked of the compiler.
    pub asked: Vec<String>,
}
pub struct Made {
    pub kernels: Vec<Compiled>,
    /// Of what Cargo handed to the compiler for each kernel, and of the libraries of the toolchain.
    pub hash: String,
    /// The kernels that are a part of the artifact, by package.
    pub inside: BTreeSet<String>,
    pub faults: Vec<Fault>,
}

#[derive(Deserialize)]
struct Graph {
    units: Vec<Node>,
}
#[derive(Deserialize)]
struct Node {
    pkg_id: String,
    target: Target,
    mode: String,
    dependencies: Vec<Dependency>,
}
#[derive(Deserialize)]
struct Target {
    kind: Vec<String>,
    name: String,
    src_path: String,
}
#[derive(Deserialize)]
struct Dependency {
    index: usize,
}

impl Cargo<'_> {
    fn command(&self, more: &[&str]) -> Command {
        let mut c = Command::new(env::var_os("CARGO").unwrap_or_else(|| "cargo".into()));
        c.args(more).args(self.handed).current_dir(self.root);
        c
    }

    /// What stands between Cargo and the compiler, or takes its place. The reader would stand where that does, and read another build.
    pub fn between(&self) -> Result<Vec<Fault>, Why> {
        let found = |what: String| Fault { at: None, text: format!("the build goes through `{what}`, which can change what the compiler is asked, and the reader takes its place: nobody knows what is released then") };
        let variables = ["RUSTC_WRAPPER", "RUSTC_WORKSPACE_WRAPPER", "CARGO_BUILD_RUSTC_WRAPPER", "CARGO_BUILD_RUSTC_WORKSPACE_WRAPPER", "CARGO_BUILD_RUSTC"];
        let mut all: Vec<Fault> = variables.into_iter().filter(|v| env::var_os(v).is_some_and(|v| !v.is_empty())).map(|v| found(v.into())).collect();
        let text = output(self.command(&["-Zunstable-options", "config", "get", "--format=json"]))?;
        let config: serde_json::Value = serde_json::from_str(&text).map_err(|e| format!("the configuration of Cargo cannot be read: {e}"))?;
        let keys = ["rustc-wrapper", "rustc-workspace-wrapper", "rustc"];
        all.extend(keys.into_iter().filter(|k| config["build"][k].as_str().is_some_and(|v| !v.is_empty())).map(|k| found(format!("build.{k}"))));
        Ok(all)
    }

    /// The artifact as far as the kernels in it. `place` is empty before.
    pub fn made(&self, artifact: &Artifact, place: &Path) -> Result<Made, Why> {
        let (facts, build) = (place.join("facts"), place.join("build"));
        fs::create_dir_all(&facts).map_err(|e| format!("{}: {e}", facts.display()))?;
        let mut graph = self.command(&["build", "-Zunstable-options", "--unit-graph"]);
        graph.args(&artifact.arguments).arg("--target-dir").arg(&build);
        let graph: Graph = serde_json::from_str(&output(graph)?).map_err(|e| format!("the units of {} cannot be read: {e}", artifact.name))?;
        let (own, mut faults) = (self.own(&graph), vec![]);
        let mut compiled = BTreeSet::new();
        for n in &own {
            self.leaf(&graph, *n, &own, &mut faults);
            let (mut seen, mut todo) = (BTreeSet::from([*n]), vec![*n]);
            while let Some(n) = todo.pop() {
                let u = &graph.units[n];
                // No program of anybody's is run while a kernel is read.
                if !["proc-macro", "custom-build"].iter().any(|k| u.target.kind.iter().any(|t| t == k)) {
                    compiled.insert(u.target.src_path.as_str());
                }
                todo.extend(u.dependencies.iter().map(|d| d.index).filter(|d| *d < graph.units.len() && seen.insert(*d)));
            }
        }
        faults.sort_by(|a, b| a.text.cmp(&b.text));
        faults.dedup();
        let inside = own.iter().filter_map(|n| self.package(&graph.units[*n])).map(|p| p.name.to_string()).collect();
        if own.is_empty() {
            return Ok(Made { kernels: vec![], hash: String::new(), inside, faults });
        }

        let directories: Vec<&str> = self.members.iter().filter(|p| self.kernels.contains(p.name.as_str())).filter_map(|p| p.manifest_path.parent()).map(|d| d.as_str()).collect();
        let mut cargo = self.command(&["build", "--keep-going"]);
        cargo.args(&artifact.arguments).arg("--target-dir").arg(&build);
        cargo.env("RUSTC_WRAPPER", self.reader).env(told::KERNELS, directories.join("\n")).env(told::COMPILED, compiled.into_iter().collect::<Vec<_>>().join("\n"));
        cargo.env(told::FACTS, &facts).env(told::READER, self.id).env(told::SYSROOT, self.sysroot);
        let done = cargo.stdin(Stdio::null()).output().map_err(|e| format!("cargo: {e}"))?;
        let mut files: Vec<PathBuf> = fs::read_dir(&facts).map_err(|e| format!("{}: {e}", facts.display()))?.filter_map(Result::ok).map(|f| f.path()).filter(|f| f.extension().is_some_and(|e| e == "facts")).collect();
        files.sort();
        // That Cargo ends with an error is what is expected, as soon as the artifact has a crate that is no kernel.
        if files.len() != own.len() && faults.is_empty() {
            eprint!("{}", String::from_utf8_lossy(&done.stderr));
            return Err(format!("{}: {} of the {} units of its kernels were compiled", artifact.name, files.len(), own.len()));
        }
        let split = |file: &Path, what: &str| text_of(&file.with_extension(what)).map(|t| t.split('\0').map(str::to_owned).collect::<Vec<_>>());
        let (mut kernels, mut parts, mut libraries) = (vec![], vec![], BTreeSet::new());
        for facts in files {
            let asked = split(&facts, "asked")?;
            // Where this run keeps its files is no part of the build, and where the workspace lies is none either.
            let places = [(build.display().to_string(), "<target>"), (self.root.display().to_string(), "<workspace>")];
            parts.extend(asked.iter().skip(1).map(|a| places.iter().fold(a.clone(), |a, (from, to)| a.replace(from, to))));
            parts.push(String::new());
            libraries.extend(split(&facts, "libraries")?);
            kernels.push(Compiled { facts, asked });
        }
        for file in &libraries {
            parts.push(sha(&[&fs::read(file).map_err(|e| format!("{file}: {e}"))?]));
        }
        let parts: Vec<&[u8]> = parts.iter().map(String::as_bytes).collect();
        Ok(Made { kernels, hash: sha(&parts), inside, faults })
    }

    fn package(&self, u: &Node) -> Option<&Package> { self.members.iter().copied().find(|p| p.id.repr == u.pkg_id) }

    /// The units of the kernels that are compiled for the artifact.
    fn own(&self, graph: &Graph) -> BTreeSet<usize> {
        let kernel = |u: &Node| u.mode == "build" && !u.target.kind.iter().any(|k| k == "custom-build") && self.package(u).is_some_and(|p| self.kernels.contains(p.name.as_str()));
        graph.units.iter().enumerate().filter(|(_, u)| kernel(u)).map(|(n, _)| n).collect()
    }

    /// A kernel depends on other kernels of the same run, and on nothing else. What a build script or a procedural macro reads of the
    /// machine cannot be seen, so there is none.
    fn leaf(&self, graph: &Graph, n: usize, own: &BTreeSet<usize>, faults: &mut Vec<Fault>) {
        let u = &graph.units[n];
        let name = self.package(u).map_or("?", |p| p.name.as_str());
        let mut fault = |why: String| faults.push(Fault { at: None, text: format!("the kernel `{name}` {why}") });
        if u.target.kind.iter().any(|k| k == "proc-macro") {
            fault("is a procedural macro, which runs in the compiler and not in the product".into());
        }
        for d in u.dependencies.iter().filter_map(|d| graph.units.get(d.index).map(|u| (d.index, u))) {
            let is = |kind: &str| d.1.target.kind.iter().any(|k| k == kind);
            if is("custom-build") || d.1.mode == "run-custom-build" {
                fault("has a build script, which can write its source or change how it is compiled: a kernel has none".into());
            } else if is("proc-macro") {
                fault(format!("depends on the procedural macro `{}`, which can read the machine that builds: a kernel has none", d.1.target.name));
            } else if !own.contains(&d.0) {
                fault(format!("depends on `{}`, which is no kernel: a kernel depends on the standard library and on other kernels of the workspace only", d.1.target.name));
            }
        }
    }
}

/// What a program writes, or what it says is wrong.
fn output(mut command: Command) -> Result<String, Why> {
    let out = command.stdin(Stdio::null()).output().map_err(|e| format!("{command:?}: {e}"))?;
    if !out.status.success() {
        return Err(format!("{}: {}", out.status, String::from_utf8_lossy(&out.stderr).trim()));
    }
    String::from_utf8(out.stdout).map_err(|e| format!("{command:?}: {e}"))
}

/// The packages that are kernels and in no build that is judged.
pub fn in_no_build(kernels: &BTreeSet<String>, builds: &[BTreeSet<String>]) -> Vec<Fault> {
    let without = kernels.iter().filter(|k| !builds.iter().any(|b| b.contains(*k)));
    without.map(|k| Fault { at: None, text: format!("the kernel `{k}` is a part of no artifact that is released, so there is no build of it to judge: list one with it under `[[released]]`") }).collect()
}

/// What is known of each artifact, those with the same build of the kernels together.
pub fn together(all: Vec<(Artifact, Made)>) -> Vec<(Vec<Artifact>, Made)> {
    let (mut found, mut by): (Vec<(Vec<Artifact>, Made)>, BTreeMap<String, usize>) = (vec![], BTreeMap::new());
    for (artifact, made) in all {
        match by.get(&made.hash) {
            Some(n) if made.faults.is_empty() && found[*n].1.faults.is_empty() => found[*n].0.push(artifact),
            _ => {
                by.insert(made.hash.clone(), found.len());
                found.push((vec![artifact], made));
            }
        }
    }
    found
}
