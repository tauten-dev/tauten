//! Non-blocking MIR opportunity radar (`cargo tauten advise`, `#246`).
//!
//! Always strictly advisory (never fails CI, never ratcheted). Surfaces
//! concrete, high-precision "Road to Valhalla" opportunities organized into
//! three burn-down phases:
//! - **Phase 1 — Boundary & Policy Locks (`compiler-mir`):**
//!   `ADV-POLICY` (unlocked pure crates / disabled policy guards),
//!   `ADV-PERSISTED` (uncovered local ADTs crossing serialization boundaries).
//! - **Phase 2 — Ratchet & Ambient I/O Burn-Down (`compiler-mir`):**
//!   `ADV-RATCHET` (active debt across modules/startup/persisted/structure ratchets),
//!   `ADV-CAP` (ambient I/O outside `#[tauten::startup]` grouped by component + cap).
//! - **Phase 3 — Domain Primitives & Lean Proofs (MIR co-signals):**
//!   `ADV-MUST-FINISH` (`has_drop_impl` + consuming by-value `self` finisher),
//!   `ADV-REFINED` (deserialized/persisted ADTs with raw scalar/String fields),
//!   `ADV-STAMPED` (struct with `revision`/`rev`/`epoch` int field + `&mut self`),
//!   `ADV-POOL` (struct with `Vec<Option<T>>` + free-list/generation or slot methods),
//!   `ADV-PURE-LEAN` (pure value-only modules ready for `#[tauten::pure]` + `emit-lean`).

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt::Write as _;
use std::path::Path;

use serde::{Deserialize, Serialize};
use tauten_facts::{
    AdtFacts, AdtKind, CallEdge, CrateFacts, DefKey, DefRef, ItemFacts, ItemKind, SerdeDirection,
    SourceSpan, reported, transitive_adt_graph,
};

use crate::config::{StructureRatchet, V2Config};
use crate::effects::split_trait_impl_callee;
use crate::identity::Names;
use crate::modules::ModuleRatchet;
use crate::persisted::PersistedRatchet;
use crate::startup::StartupRatchet;
use crate::{AnalysisReport, ClaimBasis};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum AdvisePhase {
    Phase1BoundaryLocks,
    Phase2RatchetBurndown,
    Phase3DomainPrimitives,
}

impl AdvisePhase {
    pub fn title(self) -> &'static str {
        match self {
            Self::Phase1BoundaryLocks => "Phase 1 — Boundary & Policy Locks",
            Self::Phase2RatchetBurndown => "Phase 2 — Ratchet & Ambient I/O Burn-Down",
            Self::Phase3DomainPrimitives => "Phase 3 — Domain Primitives & Lean Proofs",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AdviseItem {
    pub id: String,
    pub phase: AdvisePhase,
    pub claim_basis: ClaimBasis,
    pub target: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub span: Option<SourceSpan>,
    pub summary: String,
    pub action: String,
    /// Higher priority items surface first within each phase.
    pub priority: u32,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct RatchetDebtSummary {
    pub modules_entries: usize,
    pub modules_total: usize,
    pub startup_entries: usize,
    pub startup_total: u32,
    pub persisted_entries: usize,
    pub structure_cognitive: usize,
    pub structure_nesting: usize,
    pub structure_file_sloc: usize,
    pub structure_adts: usize,
    pub structure_panics: usize,
}

impl RatchetDebtSummary {
    pub fn total_entries(&self) -> usize {
        self.modules_entries
            + self.startup_entries
            + self.persisted_entries
            + self.structure_cognitive
            + self.structure_nesting
            + self.structure_file_sloc
            + self.structure_adts
            + self.structure_panics
    }
}

/// One advisory opportunity explicitly waived in `[advise.accepted]` (`#254`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AcceptedAdviseItem {
    pub id: String,
    pub target: String,
    pub reason: String,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct AdviseReport {
    pub crates: usize,
    pub total_opportunities: usize,
    pub phase1_count: usize,
    pub phase2_count: usize,
    pub phase3_count: usize,
    #[serde(default)]
    pub accepted_count: usize,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub accepted_items: Vec<AcceptedAdviseItem>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub stale_accepted: Vec<String>,
    pub ratchet_debt: RatchetDebtSummary,
    pub items: Vec<AdviseItem>,
}

fn has_attr(attrs: &[String], needle: &str) -> bool {
    attrs.iter().any(|a| {
        let a = a.as_str();
        a == needle || a == format!("tauten::{needle}") || a.ends_with(&format!("::{needle}"))
    })
}

fn is_consuming_self(item: &ItemFacts) -> bool {
    item.inherent_self_adt.is_some()
        && item
            .signature
            .param_types
            .first()
            .is_some_and(|p| !p.display.trim_start().starts_with('&'))
}

fn is_mut_self(item: &ItemFacts) -> bool {
    item.inherent_self_adt.is_some()
        && item
            .signature
            .param_types
            .first()
            .is_some_and(|p| p.display.trim_start().starts_with("&mut "))
}

fn short_method_name(def_path: &str) -> &str {
    def_path.rsplit("::").next().unwrap_or(def_path)
}

fn is_finisher_method_name(name: &str) -> bool {
    matches!(
        name,
        "finish"
            | "commit"
            | "complete"
            | "publish"
            | "apply"
            | "finalize"
            | "close"
            | "flush"
            | "submit"
            | "end"
            | "dispose"
    ) || name.starts_with("finish_")
        || name.starts_with("commit_")
        || name.starts_with("complete_")
        || name.starts_with("publish_")
        || name.starts_with("finalize_")
        || name.starts_with("close_")
}

fn is_raw_scalar_or_string(display: &str) -> bool {
    let t = display.trim();
    matches!(
        t,
        "u8" | "u16"
            | "u32"
            | "u64"
            | "u128"
            | "usize"
            | "i8"
            | "i16"
            | "i32"
            | "i64"
            | "i128"
            | "isize"
            | "String"
            | "alloc::string::String"
            | "std::string::String"
    )
}

fn is_bounded_quantity_field_name(name: &str) -> bool {
    let n = name.to_ascii_lowercase();
    matches!(
        n.as_str(),
        "port"
            | "width"
            | "height"
            | "limit"
            | "capacity"
            | "percent"
            | "pct"
            | "bps"
            | "timeout"
            | "timeout_ms"
            | "timeout_secs"
            | "retries"
            | "max_retries"
            | "concurrency"
            | "depth"
            | "max_depth"
    ) || n.ends_with("_bps")
        || n.ends_with("_pct")
        || n.ends_with("_port")
        || n.ends_with("_width")
        || n.ends_with("_height")
        || n.ends_with("_limit")
        || n.ends_with("_max")
        || n.ends_with("_min")
        || n.starts_with("max_")
        || n.starts_with("min_")
}

fn is_revision_field_name(name: &str) -> bool {
    let n = name.to_ascii_lowercase();
    matches!(
        n.as_str(),
        "revision" | "rev" | "epoch" | "generation" | "gen"
    )
}

fn is_interior_mut_or_sync_path(path: &str) -> bool {
    if path.starts_with("core::cell::")
        || path.starts_with("std::cell::")
        || path.starts_with("core::sync::atomic::")
        || path.starts_with("std::sync::atomic::")
        || path.starts_with("portable_atomic::")
        || path.starts_with("crossbeam_utils::atomic::")
        || path.starts_with("parking_lot::")
        || path.starts_with("lock_api::")
        || path.starts_with("tokio::sync::")
        || path.starts_with("async_lock::")
        || path.starts_with("crossbeam_channel::")
        || path.starts_with("flume::")
        || path.starts_with("dashmap::")
        || path.starts_with("arc_swap::")
        || (path.starts_with("futures") && path.contains("::lock::"))
    {
        return true;
    }
    if path.starts_with("std::sync::") {
        // `Arc` / `Weak` alone are immutable shared ownership; locks, atomics,
        // channels, `OnceLock`, `Barrier`, `Condvar`, etc. carry shared mutable state.
        let is_plain_arc = path == "std::sync::Arc"
            || path == "std::sync::Weak"
            || path.starts_with("std::sync::Arc::")
            || path.starts_with("std::sync::Weak::");
        return !is_plain_arc;
    }
    false
}

fn is_non_pure_lean_callee(callee: &str) -> bool {
    if callee.starts_with("std::thread::") {
        return true;
    }
    if let Some((self_ty, trait_path, _)) = split_trait_impl_callee(callee) {
        return is_interior_mut_or_sync_path(self_ty) || is_interior_mut_or_sync_path(trait_path);
    }
    is_interior_mut_or_sync_path(callee)
}

fn signature_has_interior_mutability(
    item: &ItemFacts,
    adt_closure: &BTreeMap<DefKey, BTreeSet<&DefRef>>,
) -> bool {
    let all_tys = item
        .signature
        .param_types
        .iter()
        .chain(item.signature.return_type.iter());
    for ty in all_tys {
        if ty.is_raw_ptr {
            return true;
        }
        for d in &ty.defs {
            let mut reach = adt_closure.get(&d.key).into_iter().flatten();
            if is_interior_mut_or_sync_path(&d.path)
                || reach.any(|r| is_interior_mut_or_sync_path(&r.path))
            {
                return true;
            }
        }
    }
    false
}

fn crate_already_extracted_in_proofs(repo_root: Option<&Path>, crate_name: &str) -> bool {
    let Some(root) = repo_root else {
        return false;
    };
    let extracted_dir = root.join("proofs").join("Extracted");
    let Ok(rd) = std::fs::read_dir(&extracted_dir) else {
        return false;
    };
    let needle: String = crate_name
        .chars()
        .filter(|c| c.is_ascii_alphanumeric())
        .map(|c| c.to_ascii_lowercase())
        .collect();
    for entry in rd.flatten() {
        let path = entry.path();
        if path.extension().and_then(|s| s.to_str()) != Some("lean") {
            continue;
        }
        if let Some(stem) = path.file_stem().and_then(|s| s.to_str()) {
            let norm: String = stem
                .chars()
                .filter(|c| c.is_ascii_alphanumeric())
                .map(|c| c.to_ascii_lowercase())
                .collect();
            if norm == needle {
                return true;
            }
        }
    }
    false
}

fn is_int_scalar(display: &str) -> bool {
    matches!(
        display.trim(),
        "u8" | "u16" | "u32" | "u64" | "u128" | "usize" | "i32" | "i64" | "isize"
    )
}

/// Run the non-blocking 3-phase MIR opportunity radar (`cargo tauten advise`, `#246`).
pub fn analyze_advise(
    crates: &[CrateFacts],
    config: &V2Config,
    analysis: &AnalysisReport,
    repo_root: Option<&Path>,
) -> AdviseReport {
    let mut items: Vec<AdviseItem> = Vec::new();

    // Index ADTs and inherent methods.
    let mut adts_by_path: BTreeMap<&str, &AdtFacts> = BTreeMap::new();
    let mut refined_adts: BTreeSet<&str> = BTreeSet::new();
    let mut marked_adts: BTreeSet<&str> = BTreeSet::new();
    let mut inherent_methods: BTreeMap<&str, Vec<&ItemFacts>> = BTreeMap::new();

    for c in reported(crates) {
        for adt in &c.adts {
            if adt.is_test || adt.is_macro_generated {
                continue;
            }
            adts_by_path.insert(adt.def_path.as_str(), adt);
            if has_attr(&adt.attrs, "refined") {
                refined_adts.insert(adt.def_path.as_str());
            }
        }
        for item in &c.items {
            if item.is_test || item.is_macro_generated {
                continue;
            }
            if let Some(self_adt) = &item.inherent_self_adt {
                inherent_methods
                    .entry(self_adt.as_str())
                    .or_default()
                    .push(item);
            }
            if item.def_path.contains("tauten::stamped::Marked>::")
                && let Some(owner) = item
                    .def_path
                    .split(" as ")
                    .next()
                    .and_then(|s| s.strip_prefix('<'))
            {
                marked_adts.insert(owner);
            }
        }
    }

    // =========================================================================
    // Phase 1 — Boundary & Policy Locks (`compiler-mir`)
    // =========================================================================
    let any_comp_strict = config
        .components
        .values()
        .any(|c| c.strict_ambient == Some(true));
    if !config.startup.strict_ambient && !any_comp_strict {
        items.push(AdviseItem {
            id: "ADV-POLICY".into(),
            phase: AdvisePhase::Phase1BoundaryLocks,
            claim_basis: ClaimBasis::CompilerMir,
            target: "[startup].strict_ambient".into(),
            span: None,
            summary: format!(
                "`strict_ambient` is disabled ({} ambient call site(s) outside startup)",
                analysis.startup.ambient_sites.len()
            ),
            action: "enable `[startup] strict_ambient = true` (or per-component `strict_ambient = true`) with `cargo tauten startup --write-ratchet tauten-startup-ratchet.toml` so new code automatically uses `tauten::cap::*`".into(),
            priority: 100,
        });
    }
    if !config.structure.deny_panics {
        items.push(AdviseItem {
            id: "ADV-POLICY".into(),
            phase: AdvisePhase::Phase1BoundaryLocks,
            claim_basis: ClaimBasis::CompilerMir,
            target: "[structure].deny_panics".into(),
            span: None,
            summary: format!(
                "`[structure].deny_panics` is disabled ({} production panic/unwrap site(s) detected)",
                analysis.structure.panic_sites.len()
            ),
            action: "enable `[structure] deny_panics = true` with `cargo tauten structure --write-ratchet` to stop new `.unwrap()`/`panic!` in production code".into(),
            priority: 95,
        });
    }
    if !config.protocol.deny_join_handle_drop {
        items.push(AdviseItem {
            id: "ADV-POLICY".into(),
            phase: AdvisePhase::Phase1BoundaryLocks,
            claim_basis: ClaimBasis::CompilerMir,
            target: "[protocol].deny_join_handle_drop".into(),
            span: None,
            summary: "`[protocol].deny_join_handle_drop` is disabled".into(),
            action: "supervise/join detached task handles and set `deny_join_handle_drop = true`"
                .into(),
            priority: 90,
        });
    }
    if !config.persisted.require_boundary_annotations {
        let uncovered = analysis.persisted.uncovered_boundaries.len();
        items.push(AdviseItem {
            id: "ADV-POLICY".into(),
            phase: AdvisePhase::Phase1BoundaryLocks,
            claim_basis: ClaimBasis::CompilerMir,
            target: "[persisted].require_boundary_annotations".into(),
            span: None,
            summary: format!(
                "`TAU-P002` serialization boundary check is disabled ({uncovered} uncovered local serde ADT(s))"
            ),
            action: "enable `[persisted] require_boundary_annotations = true` with `exempt_types` and/or `cargo tauten persisted --write-ratchet tauten-persisted-ratchet.toml`".into(),
            priority: 88,
        });
    }

    // Pure crates not yet locked to `effects = []`.
    for (crate_name, effects) in &analysis.effects.by_crate {
        if effects.is_empty() {
            let locked_pure = config
                .match_component(crate_name)
                .and_then(|c| config.components.get(c))
                .is_some_and(|cfg| cfg.effects.is_empty() && !cfg.allow_unsafe);
            if !locked_pure {
                items.push(AdviseItem {
                    id: "ADV-POLICY".into(),
                    phase: AdvisePhase::Phase1BoundaryLocks,
                    claim_basis: ClaimBasis::CompilerMir,
                    target: crate_name.clone(),
                    span: None,
                    summary: format!(
                        "crate `{crate_name}` is currently effect-free (pure) but not locked to `effects = []`"
                    ),
                    action: format!(
                        "lock `[components.{crate_name}] match = [\"{crate_name}\"] effects = []` in `tauten.v2.toml`"
                    ),
                    priority: 85,
                });
            }
        }
    }

    // Uncovered serialization boundaries (`ADV-PERSISTED`).
    for b in &analysis.persisted.uncovered_boundaries {
        let dirs: Vec<&str> = b
            .directions
            .iter()
            .map(|d| match d {
                SerdeDirection::Serialize => "serialize",
                SerdeDirection::Deserialize => "deserialize",
            })
            .collect();
        items.push(AdviseItem {
            id: "ADV-PERSISTED".into(),
            phase: AdvisePhase::Phase1BoundaryLocks,
            claim_basis: ClaimBasis::CompilerMir,
            target: b.adt_path.clone(),
            span: Some(
                adts_by_path
                    .get(b.adt_path.as_str())
                    .map(|a| a.span.clone())
                    .unwrap_or_else(|| b.span.clone()),
            ),
            summary: format!(
                "local ADT `{}` crosses {} boundary via `{}` without `#[tauten::persisted]`",
                b.adt_path,
                dirs.join("/"),
                b.sample_callee
            ),
            action: "mark schema root with `#[tauten::persisted]` + `cargo tauten persisted --record`, or add an intentional ephemeral DTO glob to `[persisted].exempt_types`".into(),
            priority: 80,
        });
    }

    // =========================================================================
    // Phase 2 — Ratchet & Ambient I/O Burn-Down (`compiler-mir`)
    // =========================================================================
    let mut debt = RatchetDebtSummary::default();
    if let Some(root) = repo_root {
        if let Some(rel) = &config.modules.ratchet_file
            && let Ok(r) = ModuleRatchet::load_file(&root.join(rel))
        {
            debt.modules_entries = r.violations.len();
            debt.modules_total = r.violations.values().sum();
            if !r.violations.is_empty() {
                let mut smallest: Vec<(&String, &usize)> = r.violations.iter().collect();
                smallest.sort_by_key(|(k, v)| (**v, k.as_str()));
                let sample: Vec<String> = smallest
                    .iter()
                    .take(3)
                    .map(|(k, v)| format!("`{k}` ({v})"))
                    .collect();
                items.push(AdviseItem {
                    id: "ADV-RATCHET".into(),
                    phase: AdvisePhase::Phase2RatchetBurndown,
                    claim_basis: ClaimBasis::CompilerMir,
                    target: rel.clone(),
                    span: None,
                    summary: format!(
                        "{} module boundary ratchet edge(s) ({} total refs); easiest wins: {}",
                        debt.modules_entries,
                        debt.modules_total,
                        sample.join(", ")
                    ),
                    action: "remove the smallest cross-component edges and tighten via `cargo tauten modules --write-ratchet`".into(),
                    priority: 75,
                });
            }
        }
        if let Some(rel) = &config.startup.ratchet_file
            && let Ok(r) = StartupRatchet::load_file(&root.join(rel))
        {
            debt.startup_entries = r.ambient.len();
            debt.startup_total = r.ambient.values().sum();
            if !r.ambient.is_empty() {
                items.push(AdviseItem {
                    id: "ADV-RATCHET".into(),
                    phase: AdvisePhase::Phase2RatchetBurndown,
                    claim_basis: ClaimBasis::CompilerMir,
                    target: rel.clone(),
                    span: None,
                    summary: format!(
                        "{} item(s) ({} ambient site(s)) in startup ambient ratchet",
                        debt.startup_entries, debt.startup_total
                    ),
                    action: "thread `tauten::cap::*` handles from `#[tauten::startup]` and tighten via `cargo tauten startup --write-ratchet`".into(),
                    priority: 74,
                });
            }
        }
        if let Some(rel) = &config.persisted.ratchet_file
            && let Ok(r) = PersistedRatchet::load_file(&root.join(rel))
        {
            debt.persisted_entries = r.unmarked_boundaries.len();
            if !r.unmarked_boundaries.is_empty() {
                items.push(AdviseItem {
                    id: "ADV-RATCHET".into(),
                    phase: AdvisePhase::Phase2RatchetBurndown,
                    claim_basis: ClaimBasis::CompilerMir,
                    target: rel.clone(),
                    span: None,
                    summary: format!(
                        "{} unmarked serialization ADT(s) remaining in persisted ratchet",
                        debt.persisted_entries
                    ),
                    action: "annotate real schemas with `#[tauten::persisted]`, exempt ephemeral DTOs, and tighten via `cargo tauten persisted --write-ratchet`".into(),
                    priority: 73,
                });
            }
        }
        let mut s_ratchet = StructureRatchet::default();
        if let Some(rel) = &config.structure.ratchet_file
            && let Ok(r) = StructureRatchet::load_file(&root.join(rel))
        {
            s_ratchet.merge_from(&r);
        }
        s_ratchet.merge_from(&config.structure.ratchet);
        debt.structure_cognitive = s_ratchet.cognitive_complexity.len();
        debt.structure_nesting = s_ratchet.nesting_depth.len();
        debt.structure_file_sloc = s_ratchet.file_prod_sloc.len();
        debt.structure_adts = s_ratchet.adts.len();
        debt.structure_panics = s_ratchet.panics.len();
        let s_total = debt.structure_cognitive
            + debt.structure_nesting
            + debt.structure_file_sloc
            + debt.structure_adts
            + debt.structure_panics;
        if s_total > 0 {
            items.push(AdviseItem {
                id: "ADV-RATCHET".into(),
                phase: AdvisePhase::Phase2RatchetBurndown,
                claim_basis: ClaimBasis::CompilerMir,
                target: config
                    .structure
                    .ratchet_file
                    .clone()
                    .unwrap_or_else(|| "[structure.ratchet]".into()),
                span: None,
                summary: format!(
                    "{s_total} structural ratchet entries (cognitive={}, nesting={}, sloc={}, adts={}, panics={})",
                    debt.structure_cognitive,
                    debt.structure_nesting,
                    debt.structure_file_sloc,
                    debt.structure_adts,
                    debt.structure_panics
                ),
                action: "burn down panics/complexity hotspots and tighten via `cargo tauten structure --write-ratchet`".into(),
                priority: 72,
            });
        }
    }

    // Group ambient I/O call sites by (component, suggested_cap) (`ADV-CAP`).
    let mut cap_groups: BTreeMap<(String, String), (usize, SourceSpan, String)> = BTreeMap::new();
    for site in &analysis.startup.ambient_sites {
        let comp = site.component.clone().unwrap_or_else(|| {
            site.item
                .split("::")
                .next()
                .unwrap_or("workspace")
                .to_owned()
        });
        let key = (comp, site.suggested_cap.clone());
        let entry = cap_groups
            .entry(key)
            .or_insert_with(|| (0, site.span.clone(), site.callee.clone()));
        entry.0 += 1;
    }
    for ((comp, cap), (count, span, sample_callee)) in cap_groups {
        items.push(AdviseItem {
            id: "ADV-CAP".into(),
            phase: AdvisePhase::Phase2RatchetBurndown,
            claim_basis: ClaimBasis::CompilerMir,
            target: comp.clone(),
            span: Some(span),
            summary: format!(
                "component `{comp}` has {count} ambient call site(s) (e.g. `{sample_callee}`)"
            ),
            action: format!("inject `{cap}` minted in `#[tauten::startup]`"),
            priority: 60 + (count.min(20) as u32),
        });
    }

    // =========================================================================
    // Phase 3 — Domain Primitives & Lean Proofs (high-precision MIR co-signals)
    // =========================================================================
    // Collect deserialized and persisted ADTs for `ADV-REFINED`.
    let names = Names::of_adts(crates);
    let mut deser_adts: BTreeSet<&str> = BTreeSet::new();
    for c in crates {
        for item in &c.items {
            if item.is_test || item.is_macro_generated {
                continue;
            }
            for b in &item.serde_boundaries {
                if b.direction == SerdeDirection::Deserialize {
                    deser_adts.extend(b.defs.iter().map(|d| names.of(d)));
                }
            }
        }
    }
    let mut persisted_covered: BTreeSet<&str> = BTreeSet::new();
    for shape in analysis.persisted.lock.shapes.values() {
        for k in shape.covered_adts.keys() {
            persisted_covered.insert(k.as_str());
        }
    }

    for (&adt_path, adt) in &adts_by_path {
        let methods = inherent_methods
            .get(adt_path)
            .map(Vec::as_slice)
            .unwrap_or(&[]);

        // 3A. ADV-MUST-FINISH: explicit `impl Drop` + consuming by-value `self` finisher.
        if adt.has_drop_impl && !has_attr(&adt.attrs, "must_finish") {
            let finishers: Vec<&str> = methods
                .iter()
                .filter(|m| is_consuming_self(m))
                .map(|m| short_method_name(&m.def_path))
                .filter(|n| is_finisher_method_name(n))
                .collect();
            if !finishers.is_empty() {
                items.push(AdviseItem {
                    id: "ADV-MUST-FINISH".into(),
                    phase: AdvisePhase::Phase3DomainPrimitives,
                    claim_basis: ClaimBasis::CompilerMir,
                    target: adt_path.to_owned(),
                    span: Some(adt.span.clone()),
                    summary: format!(
                        "`{adt_path}` has `impl Drop` and consuming finisher method(s) `{}`",
                        finishers.join("`, `")
                    ),
                    action: "annotate with `#[tauten::must_finish]` (calling `core::mem::forget(self)` on completion) so MIR catches silent drops on normal/`?` exits (`TAU-R006`)".into(),
                    priority: 55,
                });
            }
        }

        // 3B. ADV-REFINED: deserialized or persisted struct with bounded raw scalar/String fields.
        if adt.kind == AdtKind::Struct
            && !refined_adts.contains(adt_path)
            && (deser_adts.contains(adt_path) || persisted_covered.contains(adt_path))
        {
            let has_validator = methods.iter().any(|m| {
                let n = short_method_name(&m.def_path);
                n.contains("validate") || n.contains("check") || n.contains("verify")
            });
            let mut bounded_fields = Vec::new();
            for v in &adt.variants {
                for f in &v.fields {
                    if is_raw_scalar_or_string(&f.ty.display)
                        && (is_bounded_quantity_field_name(&f.name) || has_validator)
                    {
                        bounded_fields.push(format!("{}: {}", f.name, f.ty.display));
                    }
                }
            }
            if !bounded_fields.is_empty() {
                let shown: Vec<&str> = bounded_fields.iter().take(4).map(String::as_str).collect();
                items.push(AdviseItem {
                    id: "ADV-REFINED".into(),
                    phase: AdvisePhase::Phase3DomainPrimitives,
                    claim_basis: ClaimBasis::Heuristic,
                    target: adt_path.to_owned(),
                    span: Some(adt.span.clone()),
                    summary: format!(
                        "deserialized/persisted struct `{adt_path}` carries raw boundary field(s) ({})",
                        shown.join(", ")
                    ),
                    action: "wrap bounded domain quantities in `#[tauten::refined(expr, serde)]` so invalid values are rejected at deserialization and carry `PREDICATE_LEAN`".into(),
                    priority: if has_validator { 50 } else { 42 },
                });
            }
        }

        // 3C. ADV-STAMPED: non-wire mutable struct with `revision`/`rev`/`epoch`/`gen` int field + `&mut self` methods (`#254`).
        if adt.kind == AdtKind::Struct
            && !marked_adts.contains(adt_path)
            && !deser_adts.contains(adt_path)
        {
            let rev_field = adt.variants.iter().flat_map(|v| v.fields.iter()).find(|f| {
                is_revision_field_name(&f.name)
                    && is_int_scalar(&f.ty.display)
                    && !f.ty.display.contains("tauten::stamped::Rev")
            });
            let has_mut_methods = methods.iter().any(|m| is_mut_self(m));
            if let Some(rf) = rev_field
                && has_mut_methods
            {
                items.push(AdviseItem {
                    id: "ADV-STAMPED".into(),
                    phase: AdvisePhase::Phase3DomainPrimitives,
                    claim_basis: ClaimBasis::Heuristic,
                    target: adt_path.to_owned(),
                    span: Some(adt.span.clone()),
                    summary: format!(
                        "mutable struct `{adt_path}` tracks `{}: {}` manually",
                        rf.name, rf.ty.display
                    ),
                    action: "consider `#[derive(tauten::Marked)]` + `tauten::stamped::{StateCell, Stamped}` if stale snapshots can cross `.await` or async boundaries".into(),
                    priority: 35,
                });
            }
        }

        // 3D. ADV-POOL: struct owning `Vec<Option<T>>` with active slot insert/remove methods (`#254`).
        if adt.kind == AdtKind::Struct {
            let all_fields: Vec<_> = adt.variants.iter().flat_map(|v| v.fields.iter()).collect();
            let has_vec_option = all_fields.iter().any(|f| {
                f.ty.display.contains("Vec<Option<")
                    || (f.ty.defs.iter().any(|d| d.path.ends_with("::Vec"))
                        && f.ty.defs.iter().any(|d| d.path.ends_with("::Option")))
            });
            if has_vec_option {
                let has_slot_ops = methods.iter().any(|m| {
                    let n = short_method_name(&m.def_path);
                    matches!(n, "insert" | "alloc" | "spawn" | "allocate")
                }) && methods.iter().any(|m| {
                    let n = short_method_name(&m.def_path);
                    matches!(n, "remove" | "free" | "despawn" | "deallocate" | "release")
                });
                if has_slot_ops {
                    items.push(AdviseItem {
                        id: "ADV-POOL".into(),
                        phase: AdvisePhase::Phase3DomainPrimitives,
                        claim_basis: ClaimBasis::Heuristic,
                        target: adt_path.to_owned(),
                        span: Some(adt.span.clone()),
                        summary: format!(
                            "`{adt_path}` implements a manual slot/arena table (`Vec<Option<..>>` + slot insert/remove ops)"
                        ),
                        action: "replace hand-rolled slot indexing with Lean-proved generational `tauten::pool::Pool<T>` (non-wrapping u64 generations + disjoint `edit_pair`)".into(),
                        priority: 38,
                    });
                }
            }
        }
    }

    // 3E. ADV-PURE-LEAN (`#250`, `#256`): high-value pure function candidates for
    // contracts / Lean extraction, skipping zero-dep kernels (`allowed_deps = []`),
    // already-extracted proof crates (`proofs/Extracted/*.lean`), redundant
    // `#[tauten::pure]` ceremony inside already-`effects = []`-locked components,
    // and functions using interior mutability, locks, atomics, channels, or
    // `std::thread::*` directly or transitively.
    let adt_closure = transitive_adt_graph(crates);
    let mut direct_non_pure_lean: BTreeSet<DefKey> = BTreeSet::new();
    let mut reverse_calls: BTreeMap<DefKey, Vec<DefKey>> = BTreeMap::new();
    for c in crates {
        for item in &c.items {
            if item.is_test {
                continue;
            }
            if signature_has_interior_mutability(item, &adt_closure)
                || item
                    .calls
                    .iter()
                    .flat_map(CallEdge::catalog_paths)
                    .any(is_non_pure_lean_callee)
            {
                direct_non_pure_lean.insert(item.def_key);
            }
            for callee in item.calls.iter().filter_map(|call| call.callee_key) {
                reverse_calls.entry(callee).or_default().push(item.def_key);
            }
        }
    }
    let mut transitive_non_pure_lean: BTreeSet<DefKey> = direct_non_pure_lean.clone();
    let mut queue: VecDeque<DefKey> = direct_non_pure_lean.into_iter().collect();
    while let Some(callee) = queue.pop_front() {
        if let Some(callers) = reverse_calls.get(&callee) {
            for &caller in callers {
                if transitive_non_pure_lean.insert(caller) {
                    queue.push_back(caller);
                }
            }
        }
    }

    for c in reported(crates) {
        if crate_already_extracted_in_proofs(repo_root, &c.crate_name) {
            continue;
        }
        let crate_zero_dep = config
            .match_component(&c.crate_name)
            .and_then(|comp| config.components.get(comp))
            .is_some_and(|cfg| cfg.allowed_deps.as_ref().is_some_and(Vec::is_empty));
        if crate_zero_dep {
            continue;
        }

        for item in &c.items {
            if item.is_test
                || item.is_macro_generated
                || !matches!(item.kind, ItemKind::Fn | ItemKind::Method)
            {
                continue;
            }
            let comp_cfg = config
                .match_component(&item.module_path)
                .and_then(|comp| config.components.get(comp));
            if comp_cfg.is_some_and(|cfg| cfg.allowed_deps.as_ref().is_some_and(Vec::is_empty)) {
                continue;
            }

            let eff = analysis
                .effects
                .item_masks
                .get(&item.def_path)
                .copied()
                .unwrap_or(0);
            let has_mut = item
                .signature
                .param_types
                .iter()
                .any(|p| p.display.contains("&mut "));
            if eff != 0
                || has_mut
                || item.is_unsafe_fn
                || transitive_non_pure_lean.contains(&item.def_key)
            {
                continue;
            }

            let has_contract =
                has_attr(&item.attrs, "requires") || has_attr(&item.attrs, "ensures");
            let locked_pure_component =
                comp_cfg.is_some_and(|cfg| cfg.effects.is_empty() && !cfg.allow_unsafe);
            let cog = item
                .body_metrics
                .as_ref()
                .map(|m| m.cognitive_complexity)
                .unwrap_or(0);

            if has_contract {
                items.push(AdviseItem {
                    id: "ADV-PURE-LEAN".into(),
                    phase: AdvisePhase::Phase3DomainPrimitives,
                    claim_basis: ClaimBasis::Heuristic,
                    target: item.def_path.clone(),
                    span: Some(item.span.clone()),
                    summary: format!(
                        "pure contracted function `{}` has `#[tauten::requires]`/`#[tauten::ensures]` not yet extracted to `proofs/Extracted/`",
                        item.def_path
                    ),
                    action: "extract Lean 4 contract obligations via `cargo tauten emit-lean --predicates-only` and discharge in `proofs/`".into(),
                    priority: 40,
                });
            } else if !locked_pure_component && cog >= 4 {
                items.push(AdviseItem {
                    id: "ADV-PURE-LEAN".into(),
                    phase: AdvisePhase::Phase3DomainPrimitives,
                    claim_basis: ClaimBasis::Heuristic,
                    target: item.def_path.clone(),
                    span: Some(item.span.clone()),
                    summary: format!(
                        "pure value-oriented function `{}` (cognitive={cog}, zero `&mut`) lives outside an `effects = []` component",
                        item.def_path
                    ),
                    action: "add `#[tauten::requires]`/`#[tauten::ensures]` contracts and move into an `effects = []` component (or extract via `cargo tauten emit-lean`)".into(),
                    priority: 30,
                });
            }
        }
    }

    // Apply audited `[advise.accepted]` ledger and detect stale waivers (`#254`).
    let mut open_items = Vec::with_capacity(items.len());
    let mut accepted_items = Vec::new();
    let mut matched_accepted: BTreeSet<String> = BTreeSet::new();
    for item in items {
        if let Some(entry) = config.advise.accepted.get(&item.target)
            && entry.rule.eq_ignore_ascii_case(&item.id)
            && !entry.reason.trim().is_empty()
        {
            matched_accepted.insert(item.target.clone());
            accepted_items.push(AcceptedAdviseItem {
                id: item.id,
                target: item.target,
                reason: entry.reason.clone(),
            });
            continue;
        }
        open_items.push(item);
    }
    let mut stale_accepted = Vec::new();
    for (target, entry) in &config.advise.accepted {
        if entry.reason.trim().is_empty() {
            stale_accepted.push(format!(
                "`{target}` ({}): empty reason (waiver ignored; provide a reason or remove)",
                entry.rule
            ));
        } else if !matched_accepted.contains(target) {
            stale_accepted.push(format!(
                "`{target}` ({}): no longer fires — remove from `[advise.accepted]`",
                entry.rule
            ));
        }
    }
    accepted_items.sort_by(|a, b| a.target.cmp(&b.target).then_with(|| a.id.cmp(&b.id)));

    // Deterministic sort: phase asc, priority desc, id asc, target asc.
    open_items.sort_by(|a, b| {
        a.phase
            .cmp(&b.phase)
            .then_with(|| b.priority.cmp(&a.priority))
            .then_with(|| a.id.cmp(&b.id))
            .then_with(|| a.target.cmp(&b.target))
    });

    let phase1_count = open_items
        .iter()
        .filter(|i| i.phase == AdvisePhase::Phase1BoundaryLocks)
        .count();
    let phase2_count = open_items
        .iter()
        .filter(|i| i.phase == AdvisePhase::Phase2RatchetBurndown)
        .count();
    let phase3_count = open_items
        .iter()
        .filter(|i| i.phase == AdvisePhase::Phase3DomainPrimitives)
        .count();

    AdviseReport {
        crates: crates.len(),
        total_opportunities: open_items.len(),
        phase1_count,
        phase2_count,
        phase3_count,
        accepted_count: accepted_items.len(),
        accepted_items,
        stale_accepted,
        ratchet_debt: debt,
        items: open_items,
    }
}

impl AdviseReport {
    /// Render a GitHub-ready 3-phase "Road to Valhalla" Markdown checklist (`#246`, `#254`).
    pub fn render_markdown(&self, top_per_phase: usize) -> String {
        let mut out = String::new();
        let _ = writeln!(out, "# Tauten Road to Valhalla — Advisory Burn-Down\n");
        let _ = writeln!(
            out,
            "- **Crates analyzed:** {}  \n- **Open opportunities:** {} (Phase 1: {}, Phase 2: {}, Phase 3: {})  \n- **Audited accepted waivers:** {} (stale: {})  \n- **Active ratchet entries:** {} (modules={}, startup={}, persisted={}, structure={})\n",
            self.crates,
            self.total_opportunities,
            self.phase1_count,
            self.phase2_count,
            self.phase3_count,
            self.accepted_count,
            self.stale_accepted.len(),
            self.ratchet_debt.total_entries(),
            self.ratchet_debt.modules_entries,
            self.ratchet_debt.startup_entries,
            self.ratchet_debt.persisted_entries,
            self.ratchet_debt.structure_cognitive
                + self.ratchet_debt.structure_nesting
                + self.ratchet_debt.structure_file_sloc
                + self.ratchet_debt.structure_adts
                + self.ratchet_debt.structure_panics,
        );

        for phase in [
            AdvisePhase::Phase1BoundaryLocks,
            AdvisePhase::Phase2RatchetBurndown,
            AdvisePhase::Phase3DomainPrimitives,
        ] {
            let phase_items: Vec<&AdviseItem> =
                self.items.iter().filter(|i| i.phase == phase).collect();
            let _ = writeln!(out, "## {} ({})\n", phase.title(), phase_items.len());
            if phase_items.is_empty() {
                let _ = writeln!(
                    out,
                    "- [x] Clean — no remaining opportunities in this phase.\n"
                );
                continue;
            }
            for item in phase_items.iter().take(top_per_phase) {
                let loc = item
                    .span
                    .as_ref()
                    .filter(|s| !s.file.is_empty())
                    .map(|s| format!(" (`{}:{}`)", s.file, s.line))
                    .unwrap_or_default();
                let _ = writeln!(
                    out,
                    "- [ ] **`{}`** `{}`{loc} — {}  \n  *Action:* {}",
                    item.id, item.target, item.summary, item.action
                );
            }
            if phase_items.len() > top_per_phase {
                let _ = writeln!(
                    out,
                    "- *…and {} more in this phase (re-run with `--top {}`)*",
                    phase_items.len() - top_per_phase,
                    phase_items.len()
                );
            }
            out.push('\n');
        }
        if !self.accepted_items.is_empty() {
            let _ = writeln!(
                out,
                "## Audited Accepted Waivers ({})\n",
                self.accepted_items.len()
            );
            for acc in &self.accepted_items {
                let _ = writeln!(out, "- **`{}`** `{}` — {}", acc.id, acc.target, acc.reason);
            }
            out.push('\n');
        }
        if !self.stale_accepted.is_empty() {
            let _ = writeln!(
                out,
                "## Stale `[advise.accepted]` Entries ({})\n",
                self.stale_accepted.len()
            );
            for stale in &self.stale_accepted {
                let _ = writeln!(out, "- {stale}");
            }
            out.push('\n');
        }
        out
    }
}
