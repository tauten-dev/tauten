//! Build the structural-check model of a workspace from disk.

use std::fs;
use std::path::{Path, PathBuf};

use anyhow::{Context, Result};
use cargo_metadata::{
    DependencyKind, Metadata, MetadataCommand, Package, PackageId, Target, TargetKind,
};
use tauten_check::profile::DeclaredBan;
use tauten_check::structure::{
    DepLists, ManifestLint, Member, SourceFile, SourceKind, ThirdParty, Workspace,
};

/// A loaded workspace: cargo metadata plus the check model.
pub struct Loaded {
    pub metadata: Metadata,
    pub model: Workspace,
}

impl Loaded {
    pub fn root(&self) -> &Path {
        self.metadata.workspace_root.as_std_path()
    }

    pub fn package_name(&self, id: &PackageId) -> Option<&str> {
        self.metadata
            .packages
            .iter()
            .find(|p| &p.id == id)
            .map(|p| p.name.as_str())
    }
}

pub fn load(manifest_path: Option<&Path>, assume_tier: &[String]) -> Result<Loaded> {
    let assumed = assume_tier
        .iter()
        .map(|spec| {
            spec.split_once('=')
                .map(|(name, tier)| (name.to_owned(), tier.to_owned()))
                .with_context(|| format!("`--assume-tier {spec}` must look like crate=tier"))
        })
        .collect::<Result<Vec<_>>>()?;
    let mut cmd = MetadataCommand::new();
    if let Some(path) = manifest_path {
        cmd.manifest_path(path);
    }
    let metadata = cmd.no_deps().exec().context("running `cargo metadata`")?;
    let root = metadata.workspace_root.as_std_path().to_path_buf();
    let workspace_lints = read_workspace_lints(&root)?;
    let members: Vec<&Package> = metadata.workspace_packages();
    let names: Vec<&str> = members.iter().map(|p| p.name.as_str()).collect();
    let dirs: Vec<&Path> = members
        .iter()
        .filter_map(|p| p.manifest_path.as_std_path().parent())
        .collect();
    let mut model = Workspace {
        members: members
            .iter()
            .map(|p| member(&root, p, &names, &dirs, &workspace_lints))
            .collect::<Result<_>>()?,
        overflow_checks: Some(overflow_checks(&root)?),
        layers: workspace_layers(&metadata.workspace_metadata),
    };
    for m in &mut model.members {
        let named = assumed.iter().find(|(name, _)| name == &m.name);
        let wildcard = assumed
            .iter()
            .find(|(name, _)| name == "*")
            .filter(|_| m.tier_raw.is_none());
        if let Some((_, tier)) = named.or(wildcard) {
            m.tier_raw = Some(tier.clone());
        }
    }
    Ok(Loaded { metadata, model })
}

/// `[[workspace.metadata.tauten.ban]]`: the workspace's own bans, read
/// strictly (unknown keys and kinds are refused, naming the entry); the
/// profile validates the rest ([`tauten_check::Profile::declare`]).
pub fn bans(meta: &serde_json::Value) -> Result<Vec<DeclaredBan>> {
    let Some(value) = meta.get("tauten").and_then(|t| t.get("ban")) else {
        return Ok(Vec::new());
    };
    let entries = value
        .as_array()
        .context("[[workspace.metadata.tauten.ban]] must be an array of tables")?;
    entries
        .iter()
        .enumerate()
        .map(|(index, entry)| {
            serde_json::from_value(entry.clone()).with_context(|| {
                format!(
                    "[[workspace.metadata.tauten.ban]] entry {}",
                    index.saturating_add(1)
                )
            })
        })
        .collect()
}

/// `[workspace.metadata.tauten] layers`: the declared layer names, in
/// order. A value that is not a list of strings declares no usable layer,
/// so every crate's declaration is then unknown: never silently clean.
fn workspace_layers(meta: &serde_json::Value) -> Option<Vec<String>> {
    let value = meta.get("tauten")?.get("layers")?;
    let names = value.as_array().and_then(|list| {
        list.iter()
            .map(|v| v.as_str().map(str::to_owned))
            .collect::<Option<Vec<_>>>()
    });
    Some(names.unwrap_or_default())
}

fn member(
    root: &Path,
    package: &Package,
    names: &[&str],
    dirs: &[&Path],
    workspace_lints: &[ManifestLint],
) -> Result<Member> {
    let meta = package.metadata.get("tauten");
    let tier_raw = meta
        .and_then(|m| m.get("tier"))
        .and_then(|t| t.as_str())
        .map(str::to_owned);
    let dep_lists = DepLists {
        allowed: meta.and_then(|m| m.get("allowed-deps")).map(names_list),
        kernel: meta.and_then(|m| m.get("kernel-deps")).map(names_list),
    };
    let layer_raw = meta
        .and_then(|m| m.get("layer"))
        .and_then(|l| l.as_str())
        .map(str::to_owned);
    let effects_required =
        meta.and_then(|m| m.get("effects")).and_then(|e| e.as_str()) == Some("required");
    let workspace_deps: Vec<String> = package
        .dependencies
        .iter()
        .filter(|d| d.kind == DependencyKind::Normal)
        .map(|d| d.name.clone())
        .filter(|name| names.contains(&name.as_str()))
        .collect();
    let third_party = third_party(package, dirs);
    let manifest_path = package.manifest_path.as_std_path();
    let manifest_lints = read_package_lints(manifest_path, workspace_lints)?;
    let roots = Roots::of(package);
    let package_dir = manifest_path.parent().unwrap_or(root);
    let mut sources = Vec::new();
    for (dir, kind) in [
        ("src", SourceKind::Src),
        ("tests", SourceKind::Test),
        ("benches", SourceKind::Test),
        ("examples", SourceKind::Example),
    ] {
        collect_sources(root, &package_dir.join(dir), &roots, kind, &mut sources)?;
    }
    // #55: a target Cargo declares outside the conventional directories
    // (`[lib] path = "code/lib.rs"`) is checked like a conventional one:
    // its directory is walked, or just the file when it sits directly in
    // the package directory.
    for target in package.targets.iter().filter(|t| !t.is_custom_build()) {
        let path = target.src_path.as_std_path();
        if !path.is_file() || sources.iter().any(|s| s.path == relative(root, path)) {
            continue;
        }
        let kind = target_kind(target);
        match path
            .parent()
            .filter(|dir| *dir != package_dir && dir.starts_with(package_dir))
        {
            Some(dir) => collect_sources(root, dir, &roots, kind, &mut sources)?,
            None => push_source(root, path, &roots, kind, &mut sources)?,
        }
    }
    let build = package
        .targets
        .iter()
        .find(|t| t.is_custom_build())
        .map(|t| t.src_path.as_std_path().to_path_buf());
    if let Some(path) = build.filter(|p| p.is_file()) {
        let text =
            fs::read_to_string(&path).with_context(|| format!("reading {}", path.display()))?;
        sources.push(SourceFile {
            path: relative(root, &path),
            is_crate_root: false,
            is_lib_root: false,
            is_target_root: true,
            kind: SourceKind::Build,
            text,
        });
    }
    Ok(Member {
        name: package.name.to_string(),
        tier_raw,
        manifest: relative(root, manifest_path),
        workspace_deps,
        third_party,
        dep_lists,
        manifest_lints,
        sources,
        effects_required,
        layer_raw,
    })
}

/// A dependency list key's value: the names when it is a list of strings,
/// `None` otherwise (never silently a shorter list).
fn names_list(value: &serde_json::Value) -> Option<Vec<String>> {
    value.as_array().and_then(|list| {
        list.iter()
            .map(|v| v.as_str().map(str::to_owned))
            .collect::<Option<Vec<_>>>()
    })
}

/// TAU-T003's dependencies: normal and build dependencies, target-specific
/// ones included, that are not workspace members, by real package name.
/// A member is recognised by its directory, so a registry package that
/// shares a member's name is third-party. Dev-dependencies are not counted.
fn third_party(package: &Package, dirs: &[&Path]) -> Vec<ThirdParty> {
    package
        .dependencies
        .iter()
        .filter(|d| matches!(d.kind, DependencyKind::Normal | DependencyKind::Build))
        .filter(|d| {
            d.path
                .as_ref()
                .is_none_or(|p| !dirs.contains(&p.as_std_path()))
        })
        .map(|d| {
            let table = if d.kind == DependencyKind::Build {
                "build-dependencies"
            } else {
                "dependencies"
            };
            let section = match &d.target {
                Some(target) => format!("[target.'{target}'.{table}]"),
                None => format!("[{table}]"),
            };
            ThirdParty {
                name: d.name.clone(),
                section,
            }
        })
        .collect()
}

/// The target roots of one package, by Cargo's declared kind and
/// `src_path` (never by file name).
struct Roots {
    /// Library (any crate type) and binary roots.
    crates: Vec<PathBuf>,
    /// Library roots only.
    libs: Vec<PathBuf>,
    /// Every target's root, tests, benches, examples and build script too.
    targets: Vec<PathBuf>,
}

impl Roots {
    fn of(package: &Package) -> Self {
        let paths = |keep: &dyn Fn(&Target) -> bool| {
            package
                .targets
                .iter()
                .filter(|t| keep(t))
                .map(|t| t.src_path.as_std_path().to_path_buf())
                .collect()
        };
        Self {
            crates: paths(&|t| is_library(t) || t.is_bin()),
            libs: paths(&is_library),
            targets: paths(&|_| true),
        }
    }
}

/// Whether a target is the package's library, whatever its crate types
/// (`lib`, `rlib`, `cdylib`, `proc-macro`, ...).
fn is_library(target: &Target) -> bool {
    target.kind.iter().any(|k| {
        !matches!(
            k,
            TargetKind::Bin
                | TargetKind::Test
                | TargetKind::Bench
                | TargetKind::Example
                | TargetKind::CustomBuild
        )
    })
}

/// Which part of the package a declared target's files belong to.
fn target_kind(target: &Target) -> SourceKind {
    if target.is_test() || target.is_bench() {
        SourceKind::Test
    } else if target.is_example() {
        SourceKind::Example
    } else {
        SourceKind::Src
    }
}

fn collect_sources(
    root: &Path,
    dir: &Path,
    roots: &Roots,
    kind: SourceKind,
    out: &mut Vec<SourceFile>,
) -> Result<()> {
    if !dir.is_dir() {
        return Ok(());
    }
    let mut entries: Vec<PathBuf> = fs::read_dir(dir)
        .with_context(|| format!("reading {}", dir.display()))?
        .map(|e| e.map(|e| e.path()))
        .collect::<Result<_, _>>()?;
    entries.sort();
    for path in entries {
        if path.is_dir() {
            collect_sources(root, &path, roots, kind, out)?;
        } else if path.extension().is_some_and(|e| e == "rs") {
            push_source(root, &path, roots, kind, out)?;
        }
    }
    Ok(())
}

/// Add one source file, unless it is already in `out`.
fn push_source(
    root: &Path,
    path: &Path,
    roots: &Roots,
    kind: SourceKind,
    out: &mut Vec<SourceFile>,
) -> Result<()> {
    let rel = relative(root, path);
    if out.iter().any(|s| s.path == rel) {
        return Ok(());
    }
    let text = fs::read_to_string(path).with_context(|| format!("reading {}", path.display()))?;
    let path = path.to_path_buf();
    out.push(SourceFile {
        path: rel,
        is_crate_root: roots.crates.contains(&path),
        is_lib_root: roots.libs.contains(&path),
        is_target_root: roots.targets.contains(&path),
        kind,
        text,
    });
    Ok(())
}

fn relative(root: &Path, path: &Path) -> String {
    path.strip_prefix(root)
        .unwrap_or(path)
        .display()
        .to_string()
}

fn read_toml(path: &Path) -> Result<toml::Table> {
    let text = fs::read_to_string(path).with_context(|| format!("reading {}", path.display()))?;
    text.parse()
        .with_context(|| format!("parsing {}", path.display()))
}

/// TAU-H001's fact: the root manifest and the workspace's
/// `.cargo/config.toml` (or `.cargo/config`), if any.
fn overflow_checks(root: &Path) -> Result<tauten_check::manifest::Fact> {
    let manifest = toml::Value::Table(read_toml(&root.join("Cargo.toml"))?);
    let config_path = [".cargo/config.toml", ".cargo/config"]
        .into_iter()
        .map(|p| root.join(p))
        .find(|p| p.is_file());
    let config = config_path.map(|p| {
        fs::read_to_string(&p)
            .ok()
            .and_then(|text| toml::from_str::<toml::Value>(&text).ok())
    });
    let config_ref = config.as_ref().map(|c| c.as_ref().ok_or(()));
    Ok(tauten_check::manifest::overflow_checks(
        &manifest, config_ref,
    ))
}

fn read_workspace_lints(root: &Path) -> Result<Vec<ManifestLint>> {
    let table = read_toml(&root.join("Cargo.toml"))?;
    Ok(table
        .get("workspace")
        .and_then(|w| w.get("lints"))
        .map(lints_from)
        .unwrap_or_default())
}

fn read_package_lints(
    manifest: &Path,
    workspace_lints: &[ManifestLint],
) -> Result<Vec<ManifestLint>> {
    let table = read_toml(manifest)?;
    let Some(lints) = table.get("lints") else {
        return Ok(Vec::new());
    };
    if lints.get("workspace").and_then(toml::Value::as_bool) == Some(true) {
        return Ok(workspace_lints.to_vec());
    }
    Ok(lints_from(lints))
}

/// Flatten `[lints.<tool>] name = level | { level = ... }` into lint names.
fn lints_from(lints: &toml::Value) -> Vec<ManifestLint> {
    let mut out = Vec::new();
    let Some(tools) = lints.as_table() else {
        return out;
    };
    for (tool, entries) in tools {
        let Some(entries) = entries.as_table() else {
            continue;
        };
        for (name, value) in entries {
            let level = value
                .as_str()
                .or_else(|| value.get("level").and_then(toml::Value::as_str))
                .unwrap_or_default();
            let name = name.replace('-', "_");
            let name = if tool == "rust" {
                name
            } else {
                format!("{tool}::{name}")
            };
            out.push(ManifestLint {
                name,
                level: level.to_owned(),
            });
        }
    }
    out
}
