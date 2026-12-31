//! Intra-crate module dependency cycles, declared component boundaries, and
//! shrink-only violation ratchets (`#193`).
//!
//! Built directly on compiler-resolved MIR calls and ADT field types so `use`
//! groups, renames, re-exports, `super::`, `self::`, and inline modules never
//! fool the graph. Cross-component boundary checks delegate to the Lean-proved
//! `tauten_analyzer_kernel::dep_allowed`.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io;
use std::path::Path;

use serde::{Deserialize, Serialize};
use tauten_analyzer_kernel::{DepRule, RatchetVerdict, dep_allowed, ratchet_check};
use tauten_facts::{CrateFacts, SourceSpan};

use crate::config::V2Config;
use crate::{ClaimBasis, Diagnostic, Severity};

/// Summary of intra-crate module dependency structure across the workspace.
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct ModulesReport {
    pub crates: Vec<CrateModulesReport>,
    pub boundary_violations: Vec<BoundaryViolation>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CrateModulesReport {
    pub crate_name: String,
    pub total_modules: usize,
    pub estimated_lines: usize,
    pub modules_in_cycles: usize,
    pub cycle_line_share: f64,
    pub cycles: Vec<ModuleCycle>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ModuleCycle {
    pub modules: Vec<String>,
    pub estimated_lines: usize,
    pub line_share: f64,
    /// Lowest-weight edges inside the SCC (candidates to break the cycle).
    pub breaking_edges: Vec<ModuleEdgeSummary>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ModuleEdgeSummary {
    pub from: String,
    pub to: String,
    pub count: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct BoundaryViolation {
    pub from_module: String,
    pub to_module: String,
    pub from_component: String,
    pub to_component: String,
    pub count: usize,
    pub sample_span: SourceSpan,
}

/// Shrink-only baseline ratchet file (`tauten-modules-ratchet.toml`).
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct ModuleRatchet {
    /// Map of `"<from_module> -> <to_module>"` to allowed violation count.
    #[serde(default)]
    pub violations: BTreeMap<String, usize>,
}

impl ModuleRatchet {
    pub fn load_file(path: &Path) -> io::Result<Self> {
        let text = fs::read_to_string(path)?;
        toml::from_str(&text).map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))
    }

    pub fn write_file(&self, path: &Path) -> io::Result<()> {
        if let Some(parent) = path.parent()
            && !parent.as_os_str().is_empty()
        {
            fs::create_dir_all(parent)?;
        }
        let text = toml::to_string_pretty(self)
            .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))?;
        fs::write(path, text)
    }

    /// Return any entries that grew or were newly added relative to `previous` (`#252`).
    pub fn check_shrink_from(&self, previous: &Self) -> Vec<String> {
        crate::check_ratchet_map_shrink("violations", &previous.violations, &self.violations)
    }
}

/// Analyze intra-crate module cycles and cross-component dependencies.
pub fn analyze_modules(
    crates: &[CrateFacts],
    config: &V2Config,
    repo_root: Option<&Path>,
) -> (ModulesReport, Vec<Diagnostic>) {
    // Map every workspace item & ADT -> owning module_path & crate_name.
    // Key calls by `(crate_name, def_path)` as well as `def_path` so two crates
    // defining identically named local types/impls never collide (#231).
    let mut item_by_crate_and_path: BTreeMap<(String, String), (String, String)> = BTreeMap::new();
    let mut item_to_mod: BTreeMap<String, (String, String)> = BTreeMap::new();
    for c in crates {
        for item in &c.items {
            if !item.is_test {
                item_by_crate_and_path.insert(
                    (c.crate_name.clone(), item.def_path.clone()),
                    (c.crate_name.clone(), item.module_path.clone()),
                );
                item_to_mod.insert(
                    item.def_path.clone(),
                    (c.crate_name.clone(), item.module_path.clone()),
                );
            }
        }
        for adt in &c.adts {
            if adt.is_test {
                continue;
            }
            item_by_crate_and_path.insert(
                (c.crate_name.clone(), adt.def_path.clone()),
                (c.crate_name.clone(), adt.module_path.clone()),
            );
            item_to_mod.insert(
                adt.def_path.clone(),
                (c.crate_name.clone(), adt.module_path.clone()),
            );
        }
    }

    let mut diagnostics = Vec::new();
    let mut crate_reports = Vec::new();

    // Cross-component edge counts: (from_mod, to_mod) -> (count, sample_span).
    let mut all_mod_edges: BTreeMap<(String, String), (usize, SourceSpan)> = BTreeMap::new();
    let mut all_modules: BTreeSet<String> = BTreeSet::new();

    for c in crates {
        let mut crate_mods: BTreeSet<String> = BTreeSet::new();
        let mut mod_lines: BTreeMap<String, usize> = BTreeMap::new();
        let mut intra_edges: BTreeMap<(String, String), usize> = BTreeMap::new();

        for item in &c.items {
            if item.is_test {
                continue;
            }
            crate_mods.insert(item.module_path.clone());
            all_modules.insert(item.module_path.clone());
            let span_lines = item
                .span
                .end_line
                .saturating_sub(item.span.line)
                .saturating_add(1) as usize;
            *mod_lines.entry(item.module_path.clone()).or_default() += span_lines;

            for call in &item.calls {
                let target = item_by_crate_and_path
                    .get(&(call.callee_crate.clone(), call.callee.clone()))
                    .or_else(|| {
                        if call.callee_crate.is_empty() {
                            item_to_mod.get(&call.callee)
                        } else {
                            None
                        }
                    });
                if let Some((dst_crate, dst_mod)) = target
                    && dst_mod != &item.module_path
                {
                    if dst_crate == &c.crate_name {
                        *intra_edges
                            .entry((item.module_path.clone(), dst_mod.clone()))
                            .or_default() += 1;
                    }
                    let entry = all_mod_edges
                        .entry((item.module_path.clone(), dst_mod.clone()))
                        .or_insert_with(|| (0, call.span.clone()));
                    entry.0 += 1;
                }
            }
        }

        for adt in &c.adts {
            if adt.is_test {
                continue;
            }
            crate_mods.insert(adt.module_path.clone());
            all_modules.insert(adt.module_path.clone());
            let span_lines = adt
                .span
                .end_line
                .saturating_sub(adt.span.line)
                .saturating_add(1) as usize;
            *mod_lines.entry(adt.module_path.clone()).or_default() += span_lines;

            for v in &adt.variants {
                for f in &v.fields {
                    for p in &f.ty.adt_paths {
                        if let Some((dst_crate, dst_mod)) = item_to_mod.get(p)
                            && dst_mod != &adt.module_path
                        {
                            if dst_crate == &c.crate_name {
                                *intra_edges
                                    .entry((adt.module_path.clone(), dst_mod.clone()))
                                    .or_default() += 1;
                            }
                            let entry = all_mod_edges
                                .entry((adt.module_path.clone(), dst_mod.clone()))
                                .or_insert_with(|| (0, adt.span.clone()));
                            entry.0 += 1;
                        }
                    }
                }
            }
        }

        let mod_list: Vec<String> = crate_mods.into_iter().collect();
        let total_lines: usize = if !c.files.is_empty() {
            c.files.iter().map(|f| f.prod_sloc as usize).sum()
        } else {
            mod_lines.values().sum()
        };
        let sccs = tarjan_sccs(&mod_list, &intra_edges);

        let mut cycles = Vec::new();
        let mut mods_in_cycles = 0usize;
        let mut lines_in_cycles = 0usize;

        for mut scc in sccs {
            if scc.len() < 2 {
                continue;
            }
            scc.sort();
            let scc_set: BTreeSet<&str> = scc.iter().map(String::as_str).collect();
            let scc_lines: usize = scc
                .iter()
                .map(|m| mod_lines.get(m).copied().unwrap_or(0))
                .sum();
            mods_in_cycles += scc.len();
            lines_in_cycles += scc_lines;

            let mut internal_edges: Vec<ModuleEdgeSummary> = intra_edges
                .iter()
                .filter(|((u, v), _)| scc_set.contains(u.as_str()) && scc_set.contains(v.as_str()))
                .map(|((u, v), &count)| ModuleEdgeSummary {
                    from: u.clone(),
                    to: v.clone(),
                    count,
                })
                .collect();
            internal_edges.sort_by(|a, b| {
                a.count
                    .cmp(&b.count)
                    .then_with(|| a.from.cmp(&b.from))
                    .then_with(|| a.to.cmp(&b.to))
            });
            internal_edges.truncate(5);

            let share = if total_lines > 0 {
                scc_lines as f64 / total_lines as f64
            } else {
                0.0
            };
            cycles.push(ModuleCycle {
                modules: scc,
                estimated_lines: scc_lines,
                line_share: share,
                breaking_edges: internal_edges,
            });
        }
        cycles.sort_by(|a, b| b.modules.len().cmp(&a.modules.len()));

        let cycle_line_share = if total_lines > 0 {
            lines_in_cycles as f64 / total_lines as f64
        } else {
            0.0
        };

        // Heuristic warning (never an error): large crate with majority in a cycle (#193 #1).
        if total_lines >= config.modules.cycle_warn_lines
            && let Some(biggest) = cycles.first()
            && biggest.line_share >= config.modules.cycle_warn_share
        {
            let sample_breaks: Vec<String> = biggest
                .breaking_edges
                .iter()
                .take(3)
                .map(|e| format!("{} -> {} ({})", e.from, e.to, e.count))
                .collect();
            diagnostics.push(Diagnostic {
                rule: "TAU-M001".into(),
                severity: Severity::Warning,
                claim_basis: ClaimBasis::Heuristic,
                item: c.crate_name.clone(),
                span: SourceSpan::default(),
                message: format!(
                    "crate `{}` has a dependency cycle spanning {}/{} modules ({:.0}% of ~{} lines)",
                    c.crate_name,
                    biggest.modules.len(),
                    mod_list.len(),
                    biggest.line_share * 100.0,
                    total_lines
                ),
                detail: Some(format!(
                    "smallest edges in cycle: {}",
                    sample_breaks.join("; ")
                )),
                help: None,
            });
        }

        crate_reports.push(CrateModulesReport {
            crate_name: c.crate_name.clone(),
            total_modules: mod_list.len(),
            estimated_lines: total_lines,
            modules_in_cycles: mods_in_cycles,
            cycle_line_share,
            cycles,
        });
    }

    // 2. Declared component boundary checks using Lean-proved `dep_allowed` (#193 #2, #212).
    let mut boundary_violations = Vec::new();
    if !config.components.is_empty() {
        let comp_names: Vec<String> = config.components.keys().cloned().collect();
        let comp_idx: BTreeMap<&str, usize> = comp_names
            .iter()
            .enumerate()
            .map(|(i, n)| (n.as_str(), i))
            .collect();

        let mut rules: Vec<DepRule> = Vec::new();
        for (name, cfg) in &config.components {
            let from_c = comp_idx[name.as_str()];
            if let Some(deps) = &cfg.allowed_deps {
                for dep in deps {
                    if let Some(&to_c) = comp_idx.get(dep.as_str()) {
                        rules.push(DepRule {
                            from_comp: from_c,
                            to_comp: to_c,
                        });
                    } else {
                        diagnostics.push(Diagnostic {
                            rule: "TAU-M002".into(),
                            severity: Severity::Error,
                            claim_basis: ClaimBasis::CompilerMir,
                            item: name.clone(),
                            span: SourceSpan::default(),
                            message: format!(
                                "component `{name}` lists unknown component `{dep}` in `allowed_deps`"
                            ),
                            detail: Some(
                                "declare `[components.<name>]` or fix the typo in `allowed_deps`"
                                    .into(),
                            ),
                            help: None,
                        });
                    }
                }
            }
        }

        // Optional coverage check (#193 #4): flag unclaimed non-test modules.
        if config.modules.require_component_coverage {
            for m in &all_modules {
                if config.match_component(m).is_none() {
                    diagnostics.push(Diagnostic {
                        rule: "TAU-M003".into(),
                        severity: Severity::Error,
                        claim_basis: ClaimBasis::CompilerMir,
                        item: m.clone(),
                        span: SourceSpan::default(),
                        message: format!("module `{m}` is not claimed by any declared component"),
                        detail: Some(
                            "add a `[components.<name>]` `match` pattern covering this module"
                                .into(),
                        ),
                        help: None,
                    });
                }
            }
        }

        // Selective component boundaries (#239):
        // - `allowed_deps: Some(deps)` opts that component into `TAU-M002` via
        //   Lean-proved `dep_allowed` (including `allowed_deps = []`).
        // - `allowed_deps: None` (omitted) leaves outgoing edges unconstrained
        //   unless `require_component_coverage = true` is explicitly enabled
        //   alongside active boundary rules / ratchet.
        // - Reserve `unclaimed_id = comp_names.len()` so a locked component
        //   depending on an unclaimed module is still caught by `dep_allowed`.
        let any_allowed_deps = config.components.values().any(|c| c.allowed_deps.is_some());
        let boundary_active = any_allowed_deps || config.modules.ratchet_file.is_some();
        let unclaimed_id = comp_names.len();

        if boundary_active {
            for ((from_mod, to_mod), (count, span)) in &all_mod_edges {
                let Some(from_comp_name) = config.match_component(from_mod) else {
                    continue;
                };
                let from_cfg = &config.components[from_comp_name];
                let enforce_from =
                    from_cfg.allowed_deps.is_some() || config.modules.require_component_coverage;
                if !enforce_from {
                    continue;
                }
                let from_id = comp_idx[from_comp_name];
                let (to_id, to_comp_name) = match config.match_component(to_mod) {
                    Some(name) => (comp_idx[name], name),
                    None => (unclaimed_id, "<unclaimed>"),
                };
                // Call Lean-proved `tauten_analyzer_kernel::dep_allowed`!
                if !dep_allowed(from_id, to_id, &rules) {
                    boundary_violations.push(BoundaryViolation {
                        from_module: from_mod.clone(),
                        to_module: to_mod.clone(),
                        from_component: from_comp_name.to_owned(),
                        to_component: to_comp_name.to_owned(),
                        count: *count,
                        sample_span: span.clone(),
                    });
                }
            }
        }

        // Apply optional shrink-only ratchet (#193 #3).
        let ratchet = match config
            .modules
            .ratchet_file
            .as_ref()
            .and_then(|rel| repo_root.map(|r| r.join(rel)))
        {
            None => None,
            Some(path) => match ModuleRatchet::load_file(&path) {
                Ok(r) => Some(r),
                Err(e) if e.kind() == io::ErrorKind::NotFound => None,
                Err(e) => {
                    diagnostics.push(Diagnostic {
                        rule: "TAU-M002".into(),
                        severity: Severity::Error,
                        claim_basis: ClaimBasis::CompilerMir,
                        item: path.display().to_string(),
                        span: SourceSpan::default(),
                        message: format!(
                            "failed to parse module ratchet file `{}`: {e}",
                            path.display()
                        ),
                        detail: Some(
                            "fix or regenerate the ratchet file with `cargo tauten modules --write-ratchet`"
                                .into(),
                        ),
                        help: None,
                    });
                    None
                }
            },
        };

        let mut actual_counts: BTreeMap<String, &BoundaryViolation> = BTreeMap::new();
        for v in &boundary_violations {
            let key = format!("{} -> {}", v.from_module, v.to_module);
            actual_counts.insert(key, v);
        }

        // Also check declared Cargo.toml workspace dependencies against `allowed_deps`
        // so unused workspace crate edges (star topology violations) are caught even
        // when no MIR call reaches them yet (`#266`), delegating to Lean-proved `dep_allowed`.
        if boundary_active
            && let Some(root) = repo_root
            && root.join("Cargo.toml").is_file()
            && let Ok(meta) = crate::deps::load_workspace_manifest_metadata(root)
        {
            let mut crate_mods_map: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
            for m in &all_modules {
                let c_name = m.split("::").next().unwrap_or(m).replace('-', "_");
                crate_mods_map.entry(c_name).or_default().insert(m.clone());
            }

            let pkg_by_id: BTreeMap<&str, &crate::deps::MetaPackage> =
                meta.packages.iter().map(|p| (p.id.as_str(), p)).collect();
            let mut ws_pkg_by_name: BTreeMap<&str, &crate::deps::MetaPackage> = BTreeMap::new();
            for id in &meta.workspace_members {
                if let Some(&pkg) = pkg_by_id.get(id.as_str()) {
                    ws_pkg_by_name.insert(pkg.name.as_str(), pkg);
                }
            }

            let mut covered_crate_pairs: BTreeSet<(String, String)> = BTreeSet::new();
            for v in &boundary_violations {
                let fc = v
                    .from_module
                    .split("::")
                    .next()
                    .unwrap_or(&v.from_module)
                    .replace('-', "_");
                let tc = v
                    .to_module
                    .split("::")
                    .next()
                    .unwrap_or(&v.to_module)
                    .replace('-', "_");
                covered_crate_pairs.insert((fc, tc));
            }
            if let Some(ref baseline) = ratchet {
                for key in baseline.violations.keys() {
                    if let Some((lhs, rhs)) = key.split_once(" -> ") {
                        let fc = lhs.split("::").next().unwrap_or(lhs).replace('-', "_");
                        let tc = rhs.split("::").next().unwrap_or(rhs).replace('-', "_");
                        covered_crate_pairs.insert((fc, tc));
                    }
                }
            }

            let claiming_components = |pkg: &crate::deps::MetaPackage| -> (BTreeSet<String>, bool) {
                let mut comps = BTreeSet::new();
                let mut has_unclaimed = false;
                let cnames = crate::deps::all_pkg_crate_names(pkg);
                for cname in &cnames {
                    if let Some(mods) = crate_mods_map.get(cname) {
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

            let mut seen_manifest_edges: BTreeSet<(String, String)> = BTreeSet::new();
            for &ws_pkg in ws_pkg_by_name.values() {
                let from_crate = crate::deps::primary_pkg_crate_name(ws_pkg);
                let (from_comps, from_unclaimed) = claiming_components(ws_pkg);
                if from_comps.is_empty() || from_unclaimed {
                    continue;
                }
                let all_enforced = from_comps.iter().all(|c| {
                    config.components[c].allowed_deps.is_some()
                        || config.modules.require_component_coverage
                });
                if !all_enforced {
                    continue;
                }
                for dep in &ws_pkg.dependencies {
                    if !crate::deps::is_normal_or_build_dep(dep.kind.as_deref()) {
                        continue;
                    }
                    let Some(&dep_pkg) = ws_pkg_by_name.get(dep.name.as_str()) else {
                        continue;
                    };
                    let to_crate = crate::deps::primary_pkg_crate_name(dep_pkg);
                    if to_crate == from_crate
                        || covered_crate_pairs.contains(&(from_crate.clone(), to_crate.clone()))
                        || !seen_manifest_edges.insert((ws_pkg.name.clone(), dep_pkg.name.clone()))
                    {
                        continue;
                    }
                    let (to_comps, to_unclaimed) = claiming_components(dep_pkg);
                    let to_ids: Vec<(usize, &str)> = if to_comps.is_empty() || to_unclaimed {
                        let mut v: Vec<(usize, &str)> = to_comps
                            .iter()
                            .map(|c| (comp_idx[c.as_str()], c.as_str()))
                            .collect();
                        if to_comps.is_empty() {
                            v.push((unclaimed_id, "<unclaimed>"));
                        }
                        v
                    } else {
                        to_comps
                            .iter()
                            .map(|c| (comp_idx[c.as_str()], c.as_str()))
                            .collect()
                    };

                    // Allowed if any claiming component of `from_crate` is allowed by
                    // Lean-proved `dep_allowed` to depend on any component of `to_crate`.
                    let permitted = from_comps.iter().any(|fc| {
                        let from_id = comp_idx[fc.as_str()];
                        to_ids
                            .iter()
                            .any(|&(to_id, _)| dep_allowed(from_id, to_id, &rules))
                    });
                    if !permitted {
                        let section = crate::deps::dep_section_name(dep);
                        let from_label = from_comps.iter().cloned().collect::<Vec<_>>().join("+");
                        let to_label = if to_comps.is_empty() {
                            "<unclaimed>".to_owned()
                        } else {
                            to_comps.iter().cloned().collect::<Vec<_>>().join("+")
                        };
                        diagnostics.push(Diagnostic {
                            rule: "TAU-M002".into(),
                            severity: Severity::Error,
                            claim_basis: ClaimBasis::ProvedUnderAssumptions,
                            item: ws_pkg.name.clone(),
                            span: SourceSpan::default(),
                            message: format!(
                                "component `{from_label}` (`{}`) declares workspace dependency `{}` (`{to_label}`) in {section}, which is not in `allowed_deps`",
                                ws_pkg.name, dep_pkg.name
                            ),
                            detail: Some(format!(
                                "remove `{}` from `{}` or allow `{to_label}` in `[components.{from_label}].allowed_deps`",
                                dep_pkg.name, ws_pkg.name
                            )),
                            help: None,
                        });
                    }
                }
            }
        }

        match ratchet {
            None => {
                for v in &boundary_violations {
                    diagnostics.push(Diagnostic {
                        rule: "TAU-M002".into(),
                        severity: Severity::Error,
                        claim_basis: ClaimBasis::ProvedUnderAssumptions,
                        item: v.from_module.clone(),
                        span: v.sample_span.clone(),
                        message: format!(
                            "component `{}` (`{}`) may not depend on `{}` (`{}`) ({} reference(s))",
                            v.from_component, v.from_module, v.to_component, v.to_module, v.count
                        ),
                        detail: Some(if v.to_component == "<unclaimed>" {
                            format!(
                                "remove the dependency or claim `{}` in a `[components.<name>]` entry and allow it in `[components.{}].allowed_deps`",
                                v.to_module, v.from_component
                            )
                        } else {
                            format!(
                                "remove the dependency or allow `{}` in `[components.{}].allowed_deps`",
                                v.to_component, v.from_component
                            )
                        }),
                        help: None,
                    });
                }
            }
            Some(baseline) => {
                // Judge every actual edge and baseline entry via Lean-proved `ratchet_check` (#242).
                let mut all_keys: BTreeSet<&str> = BTreeSet::new();
                for k in actual_counts.keys() {
                    all_keys.insert(k.as_str());
                }
                for k in baseline.violations.keys() {
                    all_keys.insert(k.as_str());
                }
                for key in all_keys {
                    let actual_v = actual_counts.get(key).copied();
                    let actual_u32 = actual_v
                        .map(|v| v.count.min(u32::MAX as usize) as u32)
                        .unwrap_or(0);
                    let recorded = baseline
                        .violations
                        .get(key)
                        .map(|&n| n.min(u32::MAX as usize) as u32);
                    match ratchet_check(actual_u32, 0, recorded) {
                        RatchetVerdict::Clean | RatchetVerdict::Ratcheted => {}
                        RatchetVerdict::ExceededLimit | RatchetVerdict::Regressed => {
                            if let Some(v) = actual_v {
                                let allowed = recorded.unwrap_or(0);
                                diagnostics.push(Diagnostic {
                                    rule: "TAU-M002".into(),
                                    severity: Severity::Error,
                                    claim_basis: ClaimBasis::ProvedUnderAssumptions,
                                    item: v.from_module.clone(),
                                    span: v.sample_span.clone(),
                                    message: format!(
                                        "boundary violation `{key}` grew from ratchet {allowed} to {} (`{}` -> `{}`)",
                                        v.count, v.from_component, v.to_component
                                    ),
                                    detail: Some(
                                        "ratchet violations may only shrink; remove the new dependency"
                                            .into(),
                                    ),
                                    help: None,
                                });
                            }
                        }
                        RatchetVerdict::StaleBaseline => {
                            let allowed = recorded.unwrap_or(0);
                            diagnostics.push(Diagnostic {
                                rule: "TAU-M002".into(),
                                severity: Severity::Error,
                                claim_basis: ClaimBasis::ProvedUnderAssumptions,
                                item: key.to_owned(),
                                span: actual_v.map(|v| v.sample_span.clone()).unwrap_or_default(),
                                message: format!(
                                    "ratchet entry `{key}` is stale (recorded {allowed}, now {actual_u32})"
                                ),
                                detail: Some(
                                    "shrink or remove the entry in the ratchet file so the baseline locks in the progress"
                                        .into(),
                                ),
                                help: Some(
                                    "run `cargo tauten modules --write-ratchet` to tighten the baseline"
                                        .into(),
                                ),
                            });
                        }
                    }
                }
            }
        }
    }

    (
        ModulesReport {
            crates: crate_reports,
            boundary_violations,
        },
        diagnostics,
    )
}

/// Standard Tarjan strongly connected components algorithm over module indices.
fn tarjan_sccs(nodes: &[String], edges: &BTreeMap<(String, String), usize>) -> Vec<Vec<String>> {
    let n = nodes.len();
    let idx_of: BTreeMap<&str, usize> = nodes
        .iter()
        .enumerate()
        .map(|(i, s)| (s.as_str(), i))
        .collect();
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (u, v) in edges.keys() {
        if let (Some(&ui), Some(&vi)) = (idx_of.get(u.as_str()), idx_of.get(v.as_str())) {
            adj[ui].push(vi);
        }
    }

    struct State<'a> {
        nodes: &'a [String],
        adj: &'a [Vec<usize>],
        index: usize,
        indices: Vec<Option<usize>>,
        lowlink: Vec<usize>,
        on_stack: Vec<bool>,
        stack: Vec<usize>,
        sccs: Vec<Vec<String>>,
    }

    fn strongconnect(v: usize, st: &mut State<'_>) {
        st.indices[v] = Some(st.index);
        st.lowlink[v] = st.index;
        st.index += 1;
        st.stack.push(v);
        st.on_stack[v] = true;

        for &w in &st.adj[v] {
            if st.indices[w].is_none() {
                strongconnect(w, st);
                st.lowlink[v] = st.lowlink[v].min(st.lowlink[w]);
            } else if st.on_stack[w] {
                st.lowlink[v] = st.lowlink[v].min(st.indices[w].unwrap_or(usize::MAX));
            }
        }

        if st.lowlink[v] == st.indices[v].unwrap_or(usize::MAX) {
            let mut comp = Vec::new();
            while let Some(w) = st.stack.pop() {
                st.on_stack[w] = false;
                comp.push(st.nodes[w].clone());
                if w == v {
                    break;
                }
            }
            st.sccs.push(comp);
        }
    }

    let mut st = State {
        nodes,
        adj: &adj,
        index: 0,
        indices: vec![None; n],
        lowlink: vec![0; n],
        on_stack: vec![false; n],
        stack: Vec::new(),
        sccs: Vec::new(),
    };
    for v in 0..n {
        if st.indices[v].is_none() {
            strongconnect(v, &mut st);
        }
    }
    st.sccs
}
