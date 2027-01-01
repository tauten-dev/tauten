//! Lean-proved closed third-party dependency allowlists (`external_deps`,
//! `TAU-M004`) and global dependency bans (`[dependencies_policy].deny`,
//! `TAU-M005`) (`#262`).
//!
//! Every allow/deny verdict is delegated to the Lean-proved
//! [`tauten_analyzer_kernel::ext_dep_check`] function (`ClaimBasis::ProvedUnderAssumptions`).
//! `cargo metadata --format-version 1` is invoked **only** when at least one
//! component configures `external_deps` or `[dependencies_policy].deny` is
//! non-empty, adding zero overhead otherwise.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::path::{Path, PathBuf};
use std::process::Command;

use serde::{Deserialize, Deserializer, Serialize};
use tauten_analyzer_kernel::{DepRule, ExtDepVerdict, dep_allowed, ext_dep_check};
use tauten_facts::{CrateFacts, DefRef, SourceSpan};

use crate::config::V2Config;
use crate::{ClaimBasis, Diagnostic, Severity};

/// Summary of third-party dependency policy checks across the workspace.
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct DepsReport {
    /// Whether dependency policy checking was active for this run.
    pub active: bool,
    /// Number of workspace packages inspected via `cargo metadata`.
    pub checked_packages: usize,
    /// Recorded violations (unlisted external deps and globally denied packages).
    pub violations: Vec<DepViolation>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DepViolation {
    pub rule: String,
    pub workspace_crate: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub component: Option<String>,
    pub package: String,
    pub section: String,
    pub transitive: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub via: Option<String>,
}

/// Subset of `cargo metadata --format-version 1` that tauten reads.
///
/// Cargo writes every field here unless it says otherwise. None has a default: a
/// field that Cargo renames must not turn into an empty list.
#[derive(Debug, Clone, Default, Deserialize)]
pub struct CargoMetadata {
    pub workspace_root: PathBuf,
    pub packages: Vec<MetaPackage>,
    pub workspace_members: Vec<String>,
    /// `null` with `--no-deps`.
    #[serde(deserialize_with = "present")]
    pub resolve: Option<MetaResolve>,
}

/// For an `Option` that may be `null` but not missing, which the derived code
/// would accept.
fn present<'de, T: Deserialize<'de>, D: Deserializer<'de>>(d: D) -> Result<Option<T>, D::Error> {
    Option::deserialize(d)
}

#[derive(Debug, Clone, Default, Deserialize)]
pub struct MetaPackage {
    pub id: String,
    pub name: String,
    pub manifest_path: String,
    pub dependencies: Vec<MetaDependency>,
    pub targets: Vec<MetaTarget>,
}

#[derive(Debug, Clone, Default, Deserialize)]
pub struct MetaDependency {
    /// Real Cargo package name (even when `rename` is set in `Cargo.toml`).
    pub name: String,
    /// `None` = normal `[dependencies]`, `Some("build")` = `[build-dependencies]`,
    /// `Some("dev")` = `[dev-dependencies]`.
    #[serde(deserialize_with = "present")]
    pub kind: Option<String>,
    /// Local alias when `[dependencies] alias = { package = "real", ... }` is used.
    #[serde(deserialize_with = "present")]
    pub rename: Option<String>,
    /// Target cfg expression when declared under `[target.'...'.dependencies]`.
    #[serde(deserialize_with = "present")]
    pub target: Option<String>,
}

#[derive(Debug, Clone, Default, Deserialize)]
pub struct MetaTarget {
    pub name: String,
    pub src_path: PathBuf,
    pub kind: Vec<String>,
    /// Cargo leaves this out when it is empty.
    #[serde(default, rename = "required-features")]
    pub required_features: Vec<String>,
}

#[derive(Debug, Clone, Default, Deserialize)]
pub struct MetaResolve {
    pub nodes: Vec<MetaResolveNode>,
}

#[derive(Debug, Clone, Default, Deserialize)]
pub struct MetaResolveNode {
    pub id: String,
    pub deps: Vec<MetaNodeDep>,
}

#[derive(Debug, Clone, Default, Deserialize)]
pub struct MetaNodeDep {
    pub pkg: String,
    pub dep_kinds: Vec<MetaDepKind>,
}

#[derive(Debug, Clone, Default, Deserialize)]
pub struct MetaDepKind {
    #[serde(deserialize_with = "present")]
    pub kind: Option<String>,
}

fn is_normal_or_build(kind: Option<&str>) -> bool {
    matches!(kind, None | Some("build"))
}

fn is_sysroot_crate(name: &str) -> bool {
    matches!(name, "core" | "alloc" | "std" | "proc_macro" | "test")
}

fn dep_section_label(dep: &MetaDependency) -> String {
    let base = match dep.kind.as_deref() {
        Some("build") => "build-dependencies",
        Some("dev") => "dev-dependencies",
        _ => "dependencies",
    };
    match &dep.target {
        Some(t) => format!("[target.'{t}'.{base}]"),
        None => format!("[{base}]"),
    }
}

pub(crate) fn is_normal_or_build_dep(kind: Option<&str>) -> bool {
    is_normal_or_build(kind)
}

pub(crate) fn dep_section_name(dep: &MetaDependency) -> String {
    dep_section_label(dep)
}

pub(crate) fn primary_pkg_crate_name(pkg: &MetaPackage) -> String {
    primary_crate_name(pkg)
}

/// Fast offline workspace-only metadata (`cargo metadata --no-deps --format-version 1`).
pub(crate) fn load_workspace_manifest_metadata(repo_root: &Path) -> Result<CargoMetadata, String> {
    run_cargo_metadata(repo_root, &["--no-deps"])
}

fn policy_is_active(config: &V2Config) -> bool {
    !config.dependencies_policy.deny.is_empty()
        || config
            .components
            .values()
            .any(|c| c.external_deps.is_some())
}

/// `(crate name, root source file)` of every workspace target that another crate
/// can refer to. Uses `--no-deps`, so it needs neither the network nor a lock file.
pub(crate) fn workspace_libraries(repo_root: &Path) -> Result<Vec<(String, PathBuf)>, String> {
    let meta = load_workspace_manifest_metadata(repo_root)?;
    let targets = meta.packages.iter().flat_map(|p| &p.targets);
    Ok(targets
        .filter(|t| is_lib_like_target(&t.kind))
        .map(|t| (t.name.replace('-', "_"), t.src_path.clone()))
        .collect())
}

/// Load workspace metadata via `cargo metadata --format-version 1`.
fn load_cargo_metadata(repo_root: &Path) -> Result<CargoMetadata, String> {
    run_cargo_metadata(repo_root, &[])
}

fn run_cargo_metadata(repo_root: &Path, extra: &[&str]) -> Result<CargoMetadata, String> {
    let mut cmd = Command::new("cargo");
    cmd.args(["metadata", "--format-version", "1", "--manifest-path"])
        .arg(repo_root.join("Cargo.toml"))
        .args(extra);
    read_cargo_metadata(cmd)
}

pub(crate) fn read_cargo_metadata(mut cmd: Command) -> Result<CargoMetadata, String> {
    let output = cmd
        .output()
        .map_err(|e| format!("failed to spawn `cargo metadata`: {e}"))?;
    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        return Err(format!(
            "`cargo metadata` failed ({}): {}",
            output.status,
            stderr.trim()
        ));
    }
    serde_json::from_slice(&output.stdout)
        .map_err(|e| format!("failed to parse `cargo metadata` JSON: {e}"))
}

struct PkgInterner {
    ids: BTreeMap<String, u32>,
}

impl PkgInterner {
    fn new() -> Self {
        Self {
            ids: BTreeMap::new(),
        }
    }

    fn intern(&mut self, name: &str) -> u32 {
        if let Some(&id) = self.ids.get(name) {
            return id;
        }
        let next = self.ids.len() as u32;
        self.ids.insert(name.to_owned(), next);
        next
    }
}

/// Run third-party dependency policy checks (`TAU-M004`, `TAU-M005`) over the workspace.
pub fn analyze_deps(
    crates: &[CrateFacts],
    config: &V2Config,
    repo_root: Option<&Path>,
) -> (DepsReport, Vec<Diagnostic>) {
    if !policy_is_active(config) {
        return (DepsReport::default(), Vec::new());
    }

    if let Some(root) = repo_root
        && root.join("Cargo.toml").is_file()
    {
        match load_cargo_metadata(root) {
            Ok(meta) => return analyze_deps_with_metadata(crates, config, Some(&meta)),
            Err(err) => {
                let diag = Diagnostic {
                    rule: "TAU-M004".into(),
                    severity: Severity::Error,
                    claim_basis: ClaimBasis::CompilerMir,
                    item: root.join("Cargo.toml").display().to_string(),
                    span: SourceSpan::default(),
                    message: format!("cannot verify external dependency policy: {err}"),
                    detail: Some(
                        "ensure `cargo metadata --format-version 1` succeeds in this workspace"
                            .into(),
                    ),
                    help: None,
                };
                return (
                    DepsReport {
                        active: true,
                        checked_packages: 0,
                        violations: Vec::new(),
                    },
                    vec![diag],
                );
            }
        }
    }

    // Fallback when invoked without a Cargo workspace on disk (e.g. pure unit tests).
    analyze_deps_with_metadata(crates, config, None)
}

/// Pure, deterministic entry point accepting pre-parsed [`CargoMetadata`] for unit tests.
pub fn analyze_deps_with_metadata(
    crates: &[CrateFacts],
    config: &V2Config,
    metadata: Option<&CargoMetadata>,
) -> (DepsReport, Vec<Diagnostic>) {
    if !policy_is_active(config) {
        return (DepsReport::default(), Vec::new());
    }

    let mut interner = PkgInterner::new();
    let denied_ids: Vec<u32> = config
        .dependencies_policy
        .deny
        .iter()
        .map(|p| interner.intern(p.trim()))
        .collect();

    let mut diagnostics = Vec::new();
    let mut violations = Vec::new();
    let mut seen_denied: BTreeSet<(String, String)> = BTreeSet::new();
    let mut seen_unlisted: BTreeSet<(String, String, String)> = BTreeSet::new();

    // Index extracted workspace crate names & per-crate MIR modules / external references.
    let mut workspace_crate_names: BTreeSet<String> = BTreeSet::new();
    let mut crate_modules: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    // (crate_name, component_name) -> map of external_crate_name -> sample (item_path, span)
    let mut mir_ext_refs: BTreeMap<(String, String), BTreeMap<String, (String, SourceSpan)>> =
        BTreeMap::new();

    for c in crates {
        let norm_crate = c.crate_name.replace('-', "_");
        workspace_crate_names.insert(norm_crate.clone());
        let mods = crate_modules.entry(norm_crate).or_default();
        for item in &c.items {
            if !item.is_test {
                mods.insert(item.module_path.clone());
            }
        }
        for adt in &c.adts {
            if !adt.is_test {
                mods.insert(adt.module_path.clone());
            }
        }
    }

    let mut pkg_by_id: BTreeMap<&str, &MetaPackage> = BTreeMap::new();
    let mut workspace_pkg_ids: BTreeSet<&str> = BTreeSet::new();
    let mut workspace_pkg_names: BTreeSet<String> = BTreeSet::new();
    // Normalized Rust crate/target name -> Cargo package name(s).
    let mut crate_to_pkg_global: BTreeMap<String, String> = BTreeMap::new();
    // Per workspace package: normalized Rust crate/alias name -> real Cargo package name.
    let mut ws_crate_to_pkg: BTreeMap<String, BTreeMap<String, String>> = BTreeMap::new();

    if let Some(meta) = metadata {
        for p in &meta.packages {
            pkg_by_id.insert(p.id.as_str(), p);
        }
        for id in &meta.workspace_members {
            workspace_pkg_ids.insert(id.as_str());
            if let Some(p) = pkg_by_id.get(id.as_str()) {
                workspace_pkg_names.insert(p.name.clone());
                for cname in all_pkg_crate_names(p) {
                    workspace_crate_names.insert(cname);
                }
            }
        }
        for p in &meta.packages {
            crate_to_pkg_global
                .entry(p.name.replace('-', "_"))
                .or_insert_with(|| p.name.clone());
            for t in &p.targets {
                if is_lib_like_target(&t.kind) {
                    crate_to_pkg_global.insert(t.name.replace('-', "_"), p.name.clone());
                }
            }
        }
    }

    // Populate MIR external crate references per (crate_name, component_name).
    for c in crates {
        let norm_crate = c.crate_name.replace('-', "_");
        for item in &c.items {
            if item.is_test {
                continue;
            }
            let Some(comp_name) = config.match_component(&item.module_path) else {
                continue;
            };
            let entry = mir_ext_refs
                .entry((norm_crate.clone(), comp_name.to_owned()))
                .or_default();

            for call in &item.calls {
                let ext = call.callee_crate.replace('-', "_");
                if is_external_crate(&ext, &norm_crate, &workspace_crate_names) {
                    entry
                        .entry(ext)
                        .or_insert_with(|| (item.def_path.clone(), call.span.clone()));
                }
            }

            let mut record_type_ref = |defs: &[DefRef], span: &SourceSpan| {
                for d in defs {
                    if let Some(ext) = leading_crate_segment(&d.path)
                        && is_external_crate(&ext, &norm_crate, &workspace_crate_names)
                    {
                        entry
                            .entry(ext)
                            .or_insert_with(|| (item.def_path.clone(), span.clone()));
                    }
                }
            };
            for param in &item.signature.param_types {
                record_type_ref(&param.defs, &item.span);
            }
            if let Some(ret) = &item.signature.return_type {
                record_type_ref(&ret.defs, &item.span);
            }
            for cap in &item.captures {
                record_type_ref(&cap.ty.defs, &cap.span);
            }
            for dc in &item.dyn_coercions {
                record_type_ref(&dc.source_ty.defs, &dc.span);
            }
            for drop_fact in &item.drops {
                record_type_ref(&drop_fact.ty.defs, &drop_fact.span);
            }
            for live in &item.await_live_types {
                record_type_ref(&live.ty.defs, &live.span);
            }
        }

        for adt in &c.adts {
            if adt.is_test {
                continue;
            }
            let Some(comp_name) = config.match_component(&adt.module_path) else {
                continue;
            };
            let entry = mir_ext_refs
                .entry((norm_crate.clone(), comp_name.to_owned()))
                .or_default();
            for v in &adt.variants {
                for f in &v.fields {
                    for d in &f.ty.defs {
                        if let Some(ext) = leading_crate_segment(&d.path)
                            && is_external_crate(&ext, &norm_crate, &workspace_crate_names)
                        {
                            entry
                                .entry(ext)
                                .or_insert_with(|| (adt.def_path.clone(), adt.span.clone()));
                        }
                    }
                }
            }
        }
    }

    let mut checked_packages = 0usize;

    if let Some(meta) = metadata {
        let resolve_nodes: BTreeMap<&str, &MetaResolveNode> = meta
            .resolve
            .as_ref()
            .map(|r| r.nodes.iter().map(|n| (n.id.as_str(), n)).collect())
            .unwrap_or_default();

        // Build per-workspace-crate alias/lib-target -> real package name table.
        for &ws_id in &workspace_pkg_ids {
            let Some(ws_pkg) = pkg_by_id.get(ws_id).copied() else {
                continue;
            };
            let mut local_map: BTreeMap<String, String> = BTreeMap::new();
            for dep in &ws_pkg.dependencies {
                if !is_normal_or_build(dep.kind.as_deref()) {
                    continue;
                }
                local_map.insert(dep.name.replace('-', "_"), dep.name.clone());
                if let Some(alias) = &dep.rename {
                    local_map.insert(alias.replace('-', "_"), dep.name.clone());
                }
            }
            if let Some(node) = resolve_nodes.get(ws_id) {
                for nd in &node.deps {
                    if let Some(dep_pkg) = pkg_by_id.get(nd.pkg.as_str()) {
                        local_map.insert(dep_pkg.name.replace('-', "_"), dep_pkg.name.clone());
                        for t in &dep_pkg.targets {
                            if is_lib_like_target(&t.kind) {
                                local_map.insert(t.name.replace('-', "_"), dep_pkg.name.clone());
                            }
                        }
                    }
                }
            }
            for ws_crate in all_pkg_crate_names(ws_pkg) {
                ws_crate_to_pkg
                    .entry(ws_crate)
                    .or_default()
                    .extend(local_map.iter().map(|(k, v)| (k.clone(), v.clone())));
            }
        }

        // 1. Global `[dependencies_policy].deny` over full resolved graph (direct + transitive).
        if !denied_ids.is_empty() {
            for &ws_id in &workspace_pkg_ids {
                let Some(ws_pkg) = pkg_by_id.get(ws_id).copied() else {
                    continue;
                };
                if !resolve_nodes.is_empty() {
                    let reachable = collect_reachable_deps(
                        ws_id,
                        &resolve_nodes,
                        &pkg_by_id,
                        &workspace_pkg_ids,
                    );
                    for (dep_name, (depth, chain)) in reachable {
                        let pkg_id = interner.intern(&dep_name);
                        if ext_dep_check(pkg_id, false, &[], &denied_ids) == ExtDepVerdict::Denied
                            && seen_denied.insert((ws_pkg.name.clone(), dep_name.clone()))
                        {
                            let transitive = depth > 1;
                            let via = if transitive {
                                Some(chain.join(" -> "))
                            } else {
                                None
                            };
                            violations.push(DepViolation {
                                rule: "TAU-M005".into(),
                                workspace_crate: ws_pkg.name.clone(),
                                component: None,
                                package: dep_name.clone(),
                                section: "resolved dependency graph".into(),
                                transitive,
                                via: via.clone(),
                            });
                            diagnostics.push(Diagnostic {
                                rule: "TAU-M005".into(),
                                severity: Severity::Error,
                                claim_basis: ClaimBasis::ProvedUnderAssumptions,
                                item: ws_pkg.name.clone(),
                                span: SourceSpan::default(),
                                message: if transitive {
                                    format!(
                                        "workspace crate `{}` transitively depends on denied package `{}`",
                                        ws_pkg.name, dep_name
                                    )
                                } else {
                                    format!(
                                        "workspace crate `{}` depends on denied package `{}`",
                                        ws_pkg.name, dep_name
                                    )
                                },
                                detail: via.map(|c| format!("dependency chain: {c}")).or_else(|| {
                                    Some(
                                        "package is listed under `[dependencies_policy].deny`"
                                            .into(),
                                    )
                                }),
                                help: Some(format!(
                                    "remove `{dep_name}` from `{}` (or disable the feature pulling it in)",
                                    ws_pkg.name
                                )),
                            });
                        }
                    }
                } else {
                    for dep in &ws_pkg.dependencies {
                        if !is_normal_or_build(dep.kind.as_deref())
                            || workspace_pkg_names.contains(&dep.name)
                        {
                            continue;
                        }
                        let pkg_id = interner.intern(&dep.name);
                        if ext_dep_check(pkg_id, false, &[], &denied_ids) == ExtDepVerdict::Denied
                            && seen_denied.insert((ws_pkg.name.clone(), dep.name.clone()))
                        {
                            let section = dep_section_label(dep);
                            violations.push(DepViolation {
                                rule: "TAU-M005".into(),
                                workspace_crate: ws_pkg.name.clone(),
                                component: None,
                                package: dep.name.clone(),
                                section: section.clone(),
                                transitive: false,
                                via: None,
                            });
                            diagnostics.push(Diagnostic {
                                rule: "TAU-M005".into(),
                                severity: Severity::Error,
                                claim_basis: ClaimBasis::ProvedUnderAssumptions,
                                item: ws_pkg.name.clone(),
                                span: SourceSpan::default(),
                                message: format!(
                                    "workspace crate `{}` depends on denied package `{}` in {section}",
                                    ws_pkg.name, dep.name
                                ),
                                detail: Some(
                                    "package is listed under `[dependencies_policy].deny`".into(),
                                ),
                                help: None,
                            });
                        }
                    }
                }
            }
        }

        // 2. Per-component `[components.<name>].external_deps` checks.
        let comp_names_list: Vec<String> = config.components.keys().cloned().collect();
        let comp_idx: BTreeMap<&str, usize> = comp_names_list
            .iter()
            .enumerate()
            .map(|(i, n)| (n.as_str(), i))
            .collect();
        let mut dep_rules: Vec<DepRule> = Vec::new();
        for (name, cfg) in &config.components {
            let from_c = comp_idx[name.as_str()];
            if let Some(deps) = &cfg.allowed_deps {
                for dep in deps {
                    if let Some(&to_c) = comp_idx.get(dep.as_str()) {
                        dep_rules.push(DepRule {
                            from_comp: from_c,
                            to_comp: to_c,
                        });
                    }
                }
            }
        }

        let claiming_comps_of = |pkg: &MetaPackage| -> (BTreeSet<String>, bool) {
            let mut comps: BTreeSet<String> = BTreeSet::new();
            let mut has_unclaimed = false;
            let cnames = all_pkg_crate_names(pkg);
            for cname in &cnames {
                if let Some(mods) = crate_modules.get(cname) {
                    for m in mods {
                        if let Some(c) = config.match_component(m) {
                            comps.insert(c.to_owned());
                        } else {
                            has_unclaimed = true;
                        }
                    }
                }
            }
            if comps.is_empty() {
                for cname in &cnames {
                    if let Some(c) = config.match_component(cname) {
                        comps.insert(c.to_owned());
                    }
                }
            }
            (comps, has_unclaimed)
        };

        let mut matched_closed_comps: BTreeSet<String> = BTreeSet::new();
        let mut declared_ext_by_comp: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        let mut matched_pkgs_by_comp: BTreeMap<String, Vec<String>> = BTreeMap::new();

        for &ws_id in &workspace_pkg_ids {
            let Some(ws_pkg) = pkg_by_id.get(ws_id).copied() else {
                continue;
            };
            checked_packages += 1;
            let ws_crates = all_pkg_crate_names(ws_pkg);

            // Direct normal+build external dependencies declared by this package.
            let direct_ext_pkgs: BTreeSet<String> = ws_pkg
                .dependencies
                .iter()
                .filter(|d| {
                    is_normal_or_build(d.kind.as_deref()) && !workspace_pkg_names.contains(&d.name)
                })
                .map(|d| d.name.clone())
                .collect();

            // Determine all components claiming any target/module of this workspace package (#267.4).
            let (claiming_comps, has_unclaimed_mod) = claiming_comps_of(ws_pkg);

            if claiming_comps.is_empty() {
                continue;
            }

            for comp_name in &claiming_comps {
                if config.components[comp_name].external_deps.is_some() {
                    matched_closed_comps.insert(comp_name.clone());
                    declared_ext_by_comp
                        .entry(comp_name.clone())
                        .or_default()
                        .extend(direct_ext_pkgs.iter().cloned());
                    matched_pkgs_by_comp
                        .entry(comp_name.clone())
                        .or_default()
                        .push(ws_pkg.name.clone());
                }
            }

            if claiming_comps.len() == 1 && !has_unclaimed_mod {
                // Single crate-level component owns this entire workspace package.
                let comp_name = claiming_comps.iter().next().unwrap().clone();
                let Some(allowed) = &config.components[&comp_name].external_deps else {
                    continue;
                };
                let allowed_ids: Vec<u32> =
                    allowed.iter().map(|p| interner.intern(p.trim())).collect();
                check_manifest_deps(
                    ws_pkg,
                    &comp_name,
                    &allowed_ids,
                    &denied_ids,
                    &workspace_pkg_names,
                    &mut interner,
                    &mut seen_denied,
                    &mut seen_unlisted,
                    &mut violations,
                    &mut diagnostics,
                );
            } else {
                // Crate is partitioned across multiple intra-crate components:
                // (a) Check each sub-component's MIR external crate references against its own list.
                //     A transitive re-export crate (not a direct dep of `ws_pkg`, reachable in
                //     `resolve` from one of the component's listed `external_deps`, e.g.
                //     `serde -> serde_core`, `sha2 -> digest`, `parking_lot -> lock_api`) is
                //     permitted without polluting `external_deps` (#267.3).
                let direct_resolved_by_name: BTreeMap<String, Vec<&str>> = resolve_nodes
                    .get(ws_id)
                    .map(|node| {
                        let mut m: BTreeMap<String, Vec<&str>> = BTreeMap::new();
                        for nd in &node.deps {
                            let active = nd.dep_kinds.is_empty()
                                || nd
                                    .dep_kinds
                                    .iter()
                                    .any(|dk| is_normal_or_build(dk.kind.as_deref()));
                            if active && let Some(p) = pkg_by_id.get(nd.pkg.as_str()) {
                                m.entry(p.name.clone()).or_default().push(p.id.as_str());
                            }
                        }
                        m
                    })
                    .unwrap_or_default();

                for comp_name in &claiming_comps {
                    let Some(allowed) = &config.components[comp_name].external_deps else {
                        continue;
                    };
                    let allowed_ids: Vec<u32> =
                        allowed.iter().map(|p| interner.intern(p.trim())).collect();

                    let mut allowed_transitive: BTreeSet<String> = BTreeSet::new();
                    if !resolve_nodes.is_empty() {
                        // (i) Non-direct packages re-exported through a listed external dep (#267.3).
                        for listed in allowed {
                            if let Some(pkg_ids) = direct_resolved_by_name.get(listed.trim()) {
                                for &pid in pkg_ids {
                                    let reach = collect_reachable_deps(
                                        pid,
                                        &resolve_nodes,
                                        &pkg_by_id,
                                        &workspace_pkg_ids,
                                    );
                                    allowed_transitive.extend(reach.into_keys());
                                }
                            }
                        }

                        // (ii) Non-direct packages re-exported through a workspace crate that
                        //      this component is permitted to depend on (#272). The workspace
                        //      crate's own `external_deps` governs what it may pull in.
                        if let Some(node) = resolve_nodes.get(ws_id) {
                            let from_cfg = &config.components[comp_name];
                            let enforce_ws = from_cfg.allowed_deps.is_some()
                                || config.modules.require_component_coverage;
                            let from_id = comp_idx[comp_name.as_str()];
                            for nd in &node.deps {
                                let active = nd.dep_kinds.is_empty()
                                    || nd
                                        .dep_kinds
                                        .iter()
                                        .any(|dk| is_normal_or_build(dk.kind.as_deref()));
                                if !active || !workspace_pkg_ids.contains(nd.pkg.as_str()) {
                                    continue;
                                }
                                let Some(dep_ws_pkg) = pkg_by_id.get(nd.pkg.as_str()).copied()
                                else {
                                    continue;
                                };
                                let ws_permitted = if !enforce_ws {
                                    true
                                } else {
                                    let (dep_comps, _) = claiming_comps_of(dep_ws_pkg);
                                    dep_comps.iter().any(|tc| {
                                        dep_allowed(from_id, comp_idx[tc.as_str()], &dep_rules)
                                    })
                                };
                                if ws_permitted {
                                    let reach = collect_reachable_deps(
                                        dep_ws_pkg.id.as_str(),
                                        &resolve_nodes,
                                        &pkg_by_id,
                                        &workspace_pkg_ids,
                                    );
                                    allowed_transitive.extend(reach.into_keys());
                                }
                            }
                        }
                    }

                    for ws_crate in &ws_crates {
                        let Some(ext_map) =
                            mir_ext_refs.get(&(ws_crate.clone(), comp_name.clone()))
                        else {
                            continue;
                        };
                        for (ext_crate, (item_path, span)) in ext_map {
                            let pkg_name = ws_crate_to_pkg
                                .get(ws_crate)
                                .and_then(|m| m.get(ext_crate))
                                .or_else(|| crate_to_pkg_global.get(ext_crate))
                                .cloned()
                                .unwrap_or_else(|| ext_crate.clone());
                            if workspace_pkg_names.contains(&pkg_name) {
                                continue;
                            }
                            let is_allowed_reexport = !direct_ext_pkgs.contains(&pkg_name)
                                && allowed_transitive.contains(&pkg_name);
                            let pkg_id = interner.intern(&pkg_name);
                            let verdict = if is_allowed_reexport {
                                ext_dep_check(pkg_id, false, &[], &denied_ids)
                            } else {
                                ext_dep_check(pkg_id, true, &allowed_ids, &denied_ids)
                            };
                            match verdict {
                                ExtDepVerdict::Allowed => {}
                                ExtDepVerdict::NotInClosedList => {
                                    if seen_unlisted.insert((
                                        ws_pkg.name.clone(),
                                        comp_name.clone(),
                                        pkg_name.clone(),
                                    )) {
                                        violations.push(DepViolation {
                                            rule: "TAU-M004".into(),
                                            workspace_crate: ws_pkg.name.clone(),
                                            component: Some(comp_name.clone()),
                                            package: pkg_name.clone(),
                                            section: "MIR".into(),
                                            transitive: false,
                                            via: None,
                                        });
                                        diagnostics.push(Diagnostic {
                                            rule: "TAU-M004".into(),
                                            severity: Severity::Error,
                                            claim_basis: ClaimBasis::ProvedUnderAssumptions,
                                            item: item_path.clone(),
                                            span: span.clone(),
                                            message: format!(
                                                "component `{comp_name}` in crate `{}` references external package `{pkg_name}`, which is not in `external_deps`",
                                                ws_pkg.name
                                            ),
                                            detail: Some(format!(
                                                "allowed external_deps for `{comp_name}`: {:?}",
                                                allowed
                                            )),
                                            help: Some(format!(
                                                "remove the `{pkg_name}` reference or add \"{pkg_name}\" to `[components.{comp_name}].external_deps`"
                                            )),
                                        });
                                    }
                                }
                                ExtDepVerdict::Denied => {
                                    if seen_denied.insert((ws_pkg.name.clone(), pkg_name.clone())) {
                                        violations.push(DepViolation {
                                            rule: "TAU-M005".into(),
                                            workspace_crate: ws_pkg.name.clone(),
                                            component: Some(comp_name.clone()),
                                            package: pkg_name.clone(),
                                            section: "MIR".into(),
                                            transitive: false,
                                            via: None,
                                        });
                                        diagnostics.push(Diagnostic {
                                            rule: "TAU-M005".into(),
                                            severity: Severity::Error,
                                            claim_basis: ClaimBasis::ProvedUnderAssumptions,
                                            item: item_path.clone(),
                                            span: span.clone(),
                                            message: format!(
                                                "component `{comp_name}` in crate `{}` uses denied external package `{pkg_name}`",
                                                ws_pkg.name
                                            ),
                                            detail: Some(
                                                "package is listed under `[dependencies_policy].deny`"
                                                    .into(),
                                            ),
                                            help: None,
                                        });
                                    }
                                }
                            }
                        }
                    }
                }

                // (b) If every module in this crate is claimed by a component with a closed
                // `external_deps` list, also check `Cargo.toml` deps against their union so
                // unused/build deps cannot sneak into `Cargo.toml`.
                let all_closed = !has_unclaimed_mod
                    && claiming_comps
                        .iter()
                        .all(|c| config.components[c].external_deps.is_some());
                if all_closed {
                    let mut union_ids: Vec<u32> = Vec::new();
                    let mut union_names: BTreeSet<&str> = BTreeSet::new();
                    for c in &claiming_comps {
                        if let Some(list) = &config.components[c].external_deps {
                            for p in list {
                                let trimmed = p.trim();
                                if union_names.insert(trimmed) {
                                    union_ids.push(interner.intern(trimmed));
                                }
                            }
                        }
                    }
                    let joined = claiming_comps.iter().cloned().collect::<Vec<_>>().join("+");
                    check_manifest_deps(
                        ws_pkg,
                        &joined,
                        &union_ids,
                        &denied_ids,
                        &workspace_pkg_names,
                        &mut interner,
                        &mut seen_denied,
                        &mut seen_unlisted,
                        &mut violations,
                        &mut diagnostics,
                    );
                }
            }
        }

        // 3. Fail-closed checks (#267.4 & #267.5):
        //    - A component declaring `external_deps` that matched ZERO workspace packages
        //      must fail instead of passing silently.
        //    - A stale `external_deps` entry no longer declared by any matched package's
        //      Cargo.toml (normal or build deps) must fail so allowances cannot linger.
        for (comp_name, comp_cfg) in &config.components {
            let Some(allowed) = &comp_cfg.external_deps else {
                continue;
            };
            if !matched_closed_comps.contains(comp_name) {
                violations.push(DepViolation {
                    rule: "TAU-M004".into(),
                    workspace_crate: comp_name.clone(),
                    component: Some(comp_name.clone()),
                    package: "<unmatched-component>".into(),
                    section: "config".into(),
                    transitive: false,
                    via: None,
                });
                diagnostics.push(Diagnostic {
                    rule: "TAU-M004".into(),
                    severity: Severity::Error,
                    claim_basis: ClaimBasis::CompilerMir,
                    item: comp_name.clone(),
                    span: SourceSpan::default(),
                    message: format!(
                        "component `{comp_name}` declares `external_deps` but matched no workspace package"
                    ),
                    detail: Some(format!("configured match patterns: {:?}", comp_cfg.patterns)),
                    help: Some(
                        "check `[components.<name>].match` against the package's lib/bin target names"
                            .into(),
                    ),
                });
                continue;
            }
            let declared = declared_ext_by_comp.get(comp_name);
            let pkg_list = matched_pkgs_by_comp
                .get(comp_name)
                .map(|v| v.join(", "))
                .unwrap_or_default();
            for raw_pkg in allowed {
                let pkg = raw_pkg.trim();
                if pkg.is_empty() {
                    continue;
                }
                if !declared.is_some_and(|s| s.contains(pkg)) {
                    violations.push(DepViolation {
                        rule: "TAU-M004".into(),
                        workspace_crate: pkg_list.clone(),
                        component: Some(comp_name.clone()),
                        package: pkg.to_owned(),
                        section: "stale".into(),
                        transitive: false,
                        via: None,
                    });
                    diagnostics.push(Diagnostic {
                        rule: "TAU-M004".into(),
                        severity: Severity::Error,
                        claim_basis: ClaimBasis::CompilerMir,
                        item: comp_name.clone(),
                        span: SourceSpan::default(),
                        message: format!(
                            "stale `external_deps` entry `{pkg}` on component `{comp_name}` (`{pkg_list}`): no matched crate declares `{pkg}` in normal or build dependencies"
                        ),
                        detail: Some(
                            "remove unused allowances from `external_deps` so closed dependency lists stay tight"
                                .into(),
                        ),
                        help: Some(format!(
                            "remove \"{pkg}\" from `[components.{comp_name}].external_deps`"
                        )),
                    });
                }
            }
        }
    } else {
        // Metadata-less fallback (pure MIR checks over synthetic CrateFacts in tests).
        for ((crate_name, comp_name), ext_map) in &mir_ext_refs {
            let has_closed = config
                .components
                .get(comp_name)
                .and_then(|c| c.external_deps.as_ref());
            let allowed_ids: Vec<u32> = has_closed
                .map(|list| list.iter().map(|p| interner.intern(p.trim())).collect())
                .unwrap_or_default();
            for (ext_crate, (item_path, span)) in ext_map {
                let pkg_id = interner.intern(ext_crate);
                match ext_dep_check(pkg_id, has_closed.is_some(), &allowed_ids, &denied_ids) {
                    ExtDepVerdict::Allowed => {}
                    ExtDepVerdict::NotInClosedList => {
                        if seen_unlisted.insert((
                            crate_name.clone(),
                            comp_name.clone(),
                            ext_crate.clone(),
                        )) {
                            violations.push(DepViolation {
                                rule: "TAU-M004".into(),
                                workspace_crate: crate_name.clone(),
                                component: Some(comp_name.clone()),
                                package: ext_crate.clone(),
                                section: "MIR".into(),
                                transitive: false,
                                via: None,
                            });
                            diagnostics.push(Diagnostic {
                                rule: "TAU-M004".into(),
                                severity: Severity::Error,
                                claim_basis: ClaimBasis::ProvedUnderAssumptions,
                                item: item_path.clone(),
                                span: span.clone(),
                                message: format!(
                                    "component `{comp_name}` in crate `{crate_name}` references external crate `{ext_crate}`, which is not in `external_deps`"
                                ),
                                detail: None,
                                help: None,
                            });
                        }
                    }
                    ExtDepVerdict::Denied => {
                        if seen_denied.insert((crate_name.clone(), ext_crate.clone())) {
                            violations.push(DepViolation {
                                rule: "TAU-M005".into(),
                                workspace_crate: crate_name.clone(),
                                component: Some(comp_name.clone()),
                                package: ext_crate.clone(),
                                section: "MIR".into(),
                                transitive: false,
                                via: None,
                            });
                            diagnostics.push(Diagnostic {
                                rule: "TAU-M005".into(),
                                severity: Severity::Error,
                                claim_basis: ClaimBasis::ProvedUnderAssumptions,
                                item: item_path.clone(),
                                span: span.clone(),
                                message: format!(
                                    "component `{comp_name}` in crate `{crate_name}` uses denied external crate `{ext_crate}`"
                                ),
                                detail: None,
                                help: None,
                            });
                        }
                    }
                }
            }
        }
    }

    (
        DepsReport {
            active: true,
            checked_packages,
            violations,
        },
        diagnostics,
    )
}

#[allow(clippy::too_many_arguments)]
fn check_manifest_deps(
    ws_pkg: &MetaPackage,
    comp_label: &str,
    allowed_ids: &[u32],
    denied_ids: &[u32],
    workspace_pkg_names: &BTreeSet<String>,
    interner: &mut PkgInterner,
    seen_denied: &mut BTreeSet<(String, String)>,
    seen_unlisted: &mut BTreeSet<(String, String, String)>,
    violations: &mut Vec<DepViolation>,
    diagnostics: &mut Vec<Diagnostic>,
) {
    for dep in &ws_pkg.dependencies {
        if !is_normal_or_build(dep.kind.as_deref()) {
            continue;
        }
        if workspace_pkg_names.contains(&dep.name) {
            continue;
        }
        let pkg_id = interner.intern(&dep.name);
        let section = dep_section_label(dep);
        match ext_dep_check(pkg_id, true, allowed_ids, denied_ids) {
            ExtDepVerdict::Allowed => {}
            ExtDepVerdict::NotInClosedList => {
                if seen_unlisted.insert((
                    ws_pkg.name.clone(),
                    comp_label.to_owned(),
                    dep.name.clone(),
                )) {
                    let rename_note = dep
                        .rename
                        .as_ref()
                        .map(|r| format!(" (renamed as `{r}`)"))
                        .unwrap_or_default();
                    violations.push(DepViolation {
                        rule: "TAU-M004".into(),
                        workspace_crate: ws_pkg.name.clone(),
                        component: Some(comp_label.to_owned()),
                        package: dep.name.clone(),
                        section: section.clone(),
                        transitive: false,
                        via: None,
                    });
                    diagnostics.push(Diagnostic {
                        rule: "TAU-M004".into(),
                        severity: Severity::Error,
                        claim_basis: ClaimBasis::ProvedUnderAssumptions,
                        item: ws_pkg.name.clone(),
                        span: SourceSpan::default(),
                        message: format!(
                            "component `{comp_label}` (`{}`) declares third-party dependency `{}`{rename_note} in {section}, which is not in `external_deps`",
                            ws_pkg.name, dep.name
                        ),
                        detail: Some(
                            "normal and build dependencies (including target-specific tables) are checked against the component's closed `external_deps` list"
                                .into(),
                        ),
                        help: Some(format!(
                            "remove `{}` from `{}` or add \"{}\" to `[components.{comp_label}].external_deps`",
                            dep.name, ws_pkg.name, dep.name
                        )),
                    });
                }
            }
            ExtDepVerdict::Denied => {
                if seen_denied.insert((ws_pkg.name.clone(), dep.name.clone())) {
                    violations.push(DepViolation {
                        rule: "TAU-M005".into(),
                        workspace_crate: ws_pkg.name.clone(),
                        component: Some(comp_label.to_owned()),
                        package: dep.name.clone(),
                        section: section.clone(),
                        transitive: false,
                        via: None,
                    });
                    diagnostics.push(Diagnostic {
                        rule: "TAU-M005".into(),
                        severity: Severity::Error,
                        claim_basis: ClaimBasis::ProvedUnderAssumptions,
                        item: ws_pkg.name.clone(),
                        span: SourceSpan::default(),
                        message: format!(
                            "workspace crate `{}` depends on denied package `{}` in {section}",
                            ws_pkg.name, dep.name
                        ),
                        detail: Some("package is listed under `[dependencies_policy].deny`".into()),
                        help: None,
                    });
                }
            }
        }
    }
}

pub(crate) fn is_lib_like_target(kinds: &[String]) -> bool {
    kinds.iter().any(|k| {
        matches!(
            k.as_str(),
            "lib" | "rlib" | "dylib" | "cdylib" | "staticlib" | "proc-macro"
        )
    })
}

fn is_lib_or_bin_target(kinds: &[String]) -> bool {
    is_lib_like_target(kinds) || kinds.iter().any(|k| k == "bin")
}

/// All normalized Rust crate names produced by `pkg` (every lib/proc-macro/bin
/// target plus the package name itself), so binary-only packages whose `[[bin]]`
/// name differs from `package.name` (e.g. `gripsack` -> `grip`) are never
/// skipped (`#267.4`).
pub(crate) fn all_pkg_crate_names(pkg: &MetaPackage) -> Vec<String> {
    let mut out = Vec::new();
    let mut seen = BTreeSet::new();
    for t in &pkg.targets {
        if is_lib_or_bin_target(&t.kind) {
            let norm = t.name.replace('-', "_");
            if seen.insert(norm.clone()) {
                out.push(norm);
            }
        }
    }
    let pkg_norm = pkg.name.replace('-', "_");
    if seen.insert(pkg_norm.clone()) {
        out.push(pkg_norm);
    }
    out
}

fn primary_crate_name(pkg: &MetaPackage) -> String {
    for t in &pkg.targets {
        if is_lib_like_target(&t.kind) {
            return t.name.replace('-', "_");
        }
    }
    for t in &pkg.targets {
        if t.kind.iter().any(|k| k == "bin") {
            return t.name.replace('-', "_");
        }
    }
    pkg.name.replace('-', "_")
}

fn is_external_crate(
    crate_name: &str,
    current_crate: &str,
    workspace_crates: &BTreeSet<String>,
) -> bool {
    !crate_name.is_empty()
        && !crate_name.starts_with('<')
        && !crate_name.starts_with('{')
        && crate_name != current_crate
        && !is_sysroot_crate(crate_name)
        && !workspace_crates.contains(crate_name)
}

fn leading_crate_segment(path: &str) -> Option<String> {
    let seg = path.split("::").next()?.trim();
    if seg.is_empty() || seg.starts_with('<') || seg.starts_with('{') {
        return None;
    }
    Some(seg.replace('-', "_"))
}

/// BFS over resolved normal+build dependencies from `root_id`, returning each
/// reachable non-workspace package name along with `(depth, shortest_chain)`.
fn collect_reachable_deps<'a>(
    root_id: &'a str,
    nodes: &BTreeMap<&'a str, &'a MetaResolveNode>,
    pkg_by_id: &BTreeMap<&'a str, &'a MetaPackage>,
    workspace_pkg_ids: &BTreeSet<&'a str>,
) -> BTreeMap<String, (usize, Vec<String>)> {
    let mut visited: BTreeSet<&'a str> = BTreeSet::new();
    let mut out: BTreeMap<String, (usize, Vec<String>)> = BTreeMap::new();
    let Some(root_pkg) = pkg_by_id.get(root_id) else {
        return out;
    };
    let mut queue: VecDeque<(&'a str, usize, Vec<String>)> = VecDeque::new();
    visited.insert(root_id);
    queue.push_back((root_id, 0, vec![root_pkg.name.clone()]));

    while let Some((cur_id, depth, chain)) = queue.pop_front() {
        let Some(node) = nodes.get(cur_id) else {
            continue;
        };
        for dep in &node.deps {
            let active_dep = dep.dep_kinds.is_empty()
                || dep
                    .dep_kinds
                    .iter()
                    .any(|dk| is_normal_or_build(dk.kind.as_deref()));
            if !active_dep {
                continue;
            }
            let dep_id = dep.pkg.as_str();
            if !visited.insert(dep_id) {
                continue;
            }
            let Some(dep_pkg) = pkg_by_id.get(dep_id) else {
                continue;
            };
            let mut next_chain = chain.clone();
            next_chain.push(dep_pkg.name.clone());
            let next_depth = depth + 1;
            if !workspace_pkg_ids.contains(dep_id) {
                out.entry(dep_pkg.name.clone())
                    .or_insert_with(|| (next_depth, next_chain.clone()));
            }
            queue.push_back((dep_id, next_depth, next_chain));
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `check` refuses such a component before it gets here, unless a pattern names
    /// a target outside the run.
    #[test]
    fn a_closed_list_for_no_package_is_an_error() {
        let config: V2Config =
            toml::from_str("[components.ghost]\nmatch = [\"nowhere\"]\nexternal_deps = []\n")
                .expect("config");
        let metadata = CargoMetadata::default();
        let (_, found) = analyze_deps_with_metadata(&[], &config, Some(&metadata));
        let found: Vec<_> = found.iter().map(|d| (&*d.rule, &*d.item)).collect();
        assert_eq!(found, [("TAU-M004", "ghost")]);
    }
}
