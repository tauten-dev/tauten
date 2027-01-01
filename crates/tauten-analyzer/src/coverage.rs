//! Whether a run of Cargo covered the workspace.
//!
//! The list of members and targets comes from `cargo metadata`, the list of
//! compilations from Cargo's messages, and neither from the fact files. That each
//! compilation has facts is checked when they are loaded
//! ([`tauten_facts::load_run`]).

use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsStr;
use std::path::{Path, PathBuf};
use std::process::Command;

use serde::Deserialize;
use tauten_facts::{CrateFacts, Unit, describe_target};

use crate::config::{V2Config, match_specificity, normalize_path};
use crate::deps::{CargoMetadata, MetaPackage, is_lib_like_target, read_cargo_metadata};

/// Describe the workspace of `manifest`, or of the current directory. Neither
/// resolves dependencies nor needs the network.
pub fn load_workspace(
    manifest: Option<&Path>,
    toolchain: Option<&OsStr>,
) -> Result<CargoMetadata, String> {
    let mut cmd = Command::new("cargo");
    cmd.args(["metadata", "--format-version", "1", "--no-deps"]);
    if let Some(path) = manifest {
        cmd.arg("--manifest-path").arg(path);
    }
    if let Some(toolchain) = toolchain {
        cmd.env("RUSTUP_TOOLCHAIN", toolchain);
    }
    read_cargo_metadata(cmd)
}

fn members(workspace: &CargoMetadata) -> impl Iterator<Item = &MetaPackage> {
    let ids: BTreeSet<&str> = workspace.workspace_members.iter().map(|id| &**id).collect();
    let packages = workspace.packages.iter();
    packages.filter(move |p| ids.contains(p.id.as_str()))
}

#[derive(Deserialize)]
struct Reason {
    reason: String,
}

/// A `compiler-artifact` message of Cargo.
#[derive(Deserialize)]
struct Artifact {
    package_id: String,
    target: ArtifactTarget,
    profile: ArtifactProfile,
    filenames: Vec<PathBuf>,
}

#[derive(Deserialize)]
struct ArtifactTarget {
    name: String,
    kind: Vec<String>,
}

#[derive(Deserialize)]
struct ArtifactProfile {
    test: bool,
}

/// The compilations of workspace targets that Cargo reports in `messages`, fresh
/// ones included. Build scripts are left out: the driver does not analyse them.
pub fn units_of_run(messages: &[u8], workspace: &CargoMetadata) -> Result<Vec<Unit>, String> {
    let unreadable = |e: serde_json::Error| format!("unreadable message from cargo: {e}");
    let names: BTreeMap<&str, &str> = members(workspace)
        .map(|p| (p.id.as_str(), p.name.as_str()))
        .collect();
    let mut units = Vec::new();
    for line in messages.split(|b| *b == b'\n').filter(|l| !l.is_empty()) {
        let message: Reason = serde_json::from_slice(line).map_err(unreadable)?;
        if message.reason != "compiler-artifact" {
            continue;
        }
        let message: Artifact = serde_json::from_slice(line).map_err(unreadable)?;
        let Some(package) = names.get(message.package_id.as_str()) else {
            continue;
        };
        let kind = message.target.kind.first().cloned().unwrap_or_default();
        if kind == "custom-build" {
            continue;
        }
        let krate = message.target.name.replace('-', "_");
        let artifact = artifact_name(&krate, &message.filenames).ok_or_else(|| {
            format!(
                "cannot tell the output of {} from {:?}",
                describe_target(&kind, &message.target.name, package),
                message.filenames
            )
        })?;
        // A dependency of a proc macro or a build script is built for the host, and
        // leaves more than metadata behind.
        let only_metadata = |f: &PathBuf| f.extension().is_some_and(|e| e == "rmeta");
        let for_host = !message.filenames.iter().all(only_metadata);
        let unit = Unit {
            package: (*package).to_owned(),
            target: message.target.name,
            kind,
            test: message.profile.test,
            artifact,
            is_variant: false,
        };
        units.push((for_host, unit));
    }
    // Of several compilations of one target, report on the one for the target
    // platform. The order of the messages depends on timing and must not decide.
    units.sort_by(|(x_host, x), (y_host, y)| {
        let key = |u: &Unit| (u.package.clone(), u.target.clone(), u.kind.clone(), u.test);
        (key(x), x_host, &x.artifact).cmp(&(key(y), y_host, &y.artifact))
    });
    let mut units: Vec<Unit> = units.into_iter().map(|(_, unit)| unit).collect();
    units.dedup();
    for i in 1..units.len() {
        let (before, rest) = units.split_at_mut(i);
        let (a, b) = (&before[i - 1], &mut rest[0]);
        b.is_variant =
            (&a.package, &a.target, &a.kind, a.test) == (&b.package, &b.target, &b.kind, b.test);
    }
    Ok(units)
}

/// `app-44a5de4a755940f7` from `…/libapp-44a5de4a755940f7.rmeta`: the name by which
/// the driver knows the compilation.
fn artifact_name(krate: &str, files: &[PathBuf]) -> Option<String> {
    files.iter().find_map(|file| {
        let name = file.file_name()?.to_str()?.split('.').next()?;
        // A crate may itself be called `lib…`, and Windows DLLs have no prefix.
        [Some(name), name.strip_prefix("lib")]
            .into_iter()
            .flatten()
            .find(|name| {
                name.strip_prefix(krate)
                    .is_some_and(|hash| hash.is_empty() || hash.starts_with('-'))
            })
            .map(str::to_owned)
    })
}

/// What a run left out of the workspace.
#[derive(Debug, Default, PartialEq, Eq)]
pub struct Gaps {
    /// Libraries and binaries that `cargo check --workspace` compiles and this run
    /// did not.
    pub missing: Vec<String>,
    /// Targets that Cargo leaves out by itself, each with the reason.
    pub left_out: Vec<String>,
}

/// Compare the units of a run with the libraries and binaries of every member.
pub fn gaps(workspace: &CargoMetadata, units: &[Unit]) -> Gaps {
    let mut gaps = Gaps::default();
    for package in members(workspace) {
        let checked = |t: &&crate::deps::MetaTarget| {
            is_lib_like_target(&t.kind) || t.kind.iter().any(|k| k == "bin")
        };
        if !package.targets.iter().any(|t| checked(&t)) {
            gaps.left_out.push(format!(
                "package `{}`: it has neither a library nor a binary",
                package.name
            ));
        }
        for target in package.targets.iter().filter(checked) {
            let in_run = units.iter().any(|u| {
                !u.test
                    && u.package == package.name
                    && u.target == target.name
                    && target.kind.contains(&u.kind)
            });
            if in_run {
                continue;
            }
            let kind = target.kind.first().map_or("target", |k| k);
            let name = describe_target(kind, &target.name, &package.name);
            if target.required_features.is_empty() {
                gaps.missing.push(name);
            } else {
                gaps.left_out.push(format!(
                    "{name}: it needs the features {:?}",
                    target.required_features
                ));
            }
        }
    }
    gaps
}

/// Components whose patterns match no module, which are therefore never applied.
///
/// Not those with a pattern for a target that is outside the run: a test without
/// `--all-targets`, or a binary whose features are off.
pub fn unmatched_components<'a>(
    config: &'a V2Config,
    crates: &[CrateFacts],
    workspace: &CargoMetadata,
    units: &[Unit],
) -> Vec<(&'a str, &'a [String])> {
    let modules: BTreeSet<String> = crates
        .iter()
        .flat_map(|c| &c.modules)
        .map(|m| normalize_path(m))
        .collect();
    let in_run: BTreeSet<&str> = units.iter().map(|u| u.target.as_str()).collect();
    let outside: BTreeSet<String> = members(workspace)
        .flat_map(|p| &p.targets)
        .filter(|t| !in_run.contains(t.name.as_str()))
        .map(|t| normalize_path(&t.name))
        .collect();
    let matches = |pattern: &String| {
        let krate = normalize_path(pattern.trim());
        let krate = krate.split("::").next().unwrap_or_default();
        outside.contains(krate)
            || modules
                .iter()
                .any(|m| match_specificity(m, pattern).is_some())
    };
    let components = config.components.iter();
    components
        .filter(|(_, component)| !component.patterns.iter().any(matches))
        .map(|(name, component)| (name.as_str(), component.patterns.as_slice()))
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::deps::MetaTarget;

    fn workspace(targets: Vec<MetaTarget>) -> CargoMetadata {
        CargoMetadata {
            workspace_members: vec!["id".into()],
            packages: vec![MetaPackage {
                id: "id".into(),
                name: "my-app".into(),
                targets,
                ..MetaPackage::default()
            }],
            ..CargoMetadata::default()
        }
    }

    fn target(kind: &str) -> MetaTarget {
        MetaTarget {
            name: "my-app".into(),
            kind: vec![kind.into()],
            ..MetaTarget::default()
        }
    }

    fn message(package: &str, kind: &str, files: &[&str]) -> String {
        serde_json::json!({
            "reason": "compiler-artifact",
            "package_id": package,
            "target": { "name": "my-app", "kind": [kind] },
            "profile": { "test": false },
            "filenames": files,
        })
        .to_string()
    }

    #[test]
    fn units_are_named_and_chosen_whatever_order_cargo_reports_them_in() {
        let ws = workspace(vec![]);
        let host = message(
            "id",
            "lib",
            &["/t/libmy_app-aa.rlib", "/t/libmy_app-aa.rmeta"],
        );
        let checked = message("id", "lib", &["/t/libmy_app-bb.rmeta"]);
        let others = [
            message("external", "lib", &["/t/libmy_app-cc.rmeta"]),
            message("id", "custom-build", &["/t/build-script-build"]),
            "{\"reason\":\"build-finished\",\"success\":true}".into(),
        ];
        for order in [[&host, &checked], [&checked, &host]] {
            let text = [order[0], order[1], &others[0], &others[1], &others[2]].map(|s| &**s);
            let units = units_of_run(text.join("\n").as_bytes(), &ws).expect("units");
            let got: Vec<_> = units
                .iter()
                .map(|u| (u.artifact.as_str(), u.is_variant))
                .collect();
            assert_eq!(got, [("my_app-bb", false), ("my_app-aa", true)]);
        }
    }

    #[test]
    fn an_output_that_cannot_be_named_is_an_error() {
        for bad in [
            message("id", "lib", &["/t/other-aa.rmeta"]),
            message("id", "lib", &[]),
            "{\"reason\":\"compiler-artifact\"}".into(),
            "not json".into(),
        ] {
            assert!(
                units_of_run(bad.as_bytes(), &workspace(vec![])).is_err(),
                "{bad}"
            );
        }
        // A crate called `lib…`, and an output without a hash.
        let name = |krate: &str, file: &str| artifact_name(krate, &[PathBuf::from(file)]);
        assert_eq!(name("libfoo", "liblibfoo-aa.rmeta").unwrap(), "libfoo-aa");
        assert_eq!(name("foo", "libfoo.so").unwrap(), "foo");
        assert_eq!(name("foo", "libfoo_bar-aa.rmeta"), None);
    }

    #[test]
    fn targets_outside_the_run_are_missing_unless_cargo_skips_them() {
        let mut optional = target("bin");
        optional.required_features = vec!["extra".into()];
        let ws = workspace(vec![target("lib"), optional, target("test")]);
        let gaps = gaps(&ws, &[]);
        assert_eq!(gaps.missing, ["lib `my-app` of package `my-app`"]);
        assert_eq!(gaps.left_out.len(), 1, "{gaps:?}");
    }

    /// A library and a binary may share a name, and so do a target and its tests.
    #[test]
    fn a_target_is_covered_only_by_its_own_compilation() {
        let ws = workspace(vec![target("lib"), target("bin")]);
        let unit = |kind: &str, test| Unit {
            package: "my-app".into(),
            target: "my-app".into(),
            kind: kind.into(),
            test,
            artifact: "my_app-aa".into(),
            is_variant: false,
        };
        let lib = "lib `my-app` of package `my-app`";
        let bin = "bin `my-app` of package `my-app`";
        for (units, missing) in [
            (vec![unit("lib", false), unit("bin", false)], vec![]),
            (vec![unit("lib", false)], vec![bin]),
            (vec![unit("bin", false)], vec![lib]),
            (vec![unit("lib", true), unit("bin", false)], vec![lib]),
        ] {
            assert_eq!(gaps(&ws, &units).missing, missing, "{units:?}");
        }
    }

    /// A field that Cargo stops writing is an error, not an empty list.
    #[test]
    fn metadata_without_a_field_is_refused() {
        let full = serde_json::json!({
            "workspace_root": "/w", "workspace_members": ["id"], "resolve": null,
            "packages": [{
                "id": "id", "name": "a", "manifest_path": "/w/Cargo.toml",
                "dependencies": [{ "name": "b", "kind": null, "rename": null, "target": null }],
                "targets": [{ "name": "a", "src_path": "/w/src/lib.rs", "kind": ["lib"] }],
            }],
        });
        let parse = |v: &serde_json::Value| serde_json::from_value::<CargoMetadata>(v.clone());
        parse(&full).expect("complete metadata");
        for (parent, field) in [
            ("", "workspace_root"),
            ("", "workspace_members"),
            ("", "resolve"),
            ("", "packages"),
            ("/packages/0", "targets"),
            ("/packages/0", "dependencies"),
            ("/packages/0/dependencies/0", "kind"),
            ("/packages/0/targets/0", "kind"),
            ("/packages/0/targets/0", "src_path"),
        ] {
            let mut v = full.clone();
            let object = v.pointer_mut(parent).and_then(|p| p.as_object_mut());
            object.expect("object").remove(field).expect("field");
            assert!(parse(&v).is_err(), "{parent}/{field}");
        }
    }
}
