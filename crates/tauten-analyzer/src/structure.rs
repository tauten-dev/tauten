//! Compiler-native HIR/MIR structural health & complexity checks (`#240`):
//! - `TAU-C001`: Function/method Sonar cognitive complexity budget
//! - `TAU-C002`: Function/method control-flow nesting depth budget
//! - `TAU-C003`: File non-test production SLOC budget (with declarative-table exemptions)
//! - `TAU-C004`: Split-invariant ADT structural surface budgets (fields, variants, inherent methods)
//! - `TAU-U004`: Macro-aware production panic / `.unwrap()` / `.expect()` / indexing check
//!
//! All checks operate strictly on production compilation units (`lib`, `rlib`,
//! `bin`, `bin:*`, `cdylib`, `staticlib`, `proc-macro`) so `--all-targets` and
//! `--test` units never pollute structural metrics.

use std::collections::{BTreeMap, BTreeSet};
use std::io;
use std::path::Path;

use serde::{Deserialize, Serialize};
use tauten_analyzer_kernel::{RatchetVerdict, ratchet_check};
use tauten_facts::{AdtKind, CallEdge, CrateFacts, ItemFacts, ItemKind, SourceSpan};

use crate::config::{
    AdtRatchetEntry, StructureConfig, StructureRatchet, V2Config, match_specificity, normalize_path,
};
use crate::{ClaimBasis, Diagnostic, Severity};

/// Complete structural health and hotspot report across production units.
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct StructureReport {
    pub summary: StructureSummary,
    /// Ranked hotspot files (descending by `prod_sloc`, then `total_cognitive`).
    pub files: Vec<FileHotspot>,
    /// Ranked hotspot functions/methods (descending by `cognitive_complexity`, `max_nesting`, `sloc`).
    pub functions: Vec<FunctionHotspot>,
    /// Ranked high-surface ADTs (descending by `inherent_methods`, `fields`, `variants`).
    pub adts: Vec<AdtHotspot>,
    /// Active production panic / unwrap / expect / indexing call sites.
    pub panic_sites: Vec<PanicSite>,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct StructureSummary {
    pub total_files: usize,
    pub total_prod_sloc: u32,
    pub total_test_sloc: u32,
    pub max_file_prod_sloc: u32,
    pub max_cognitive_complexity: u32,
    pub max_nesting_depth: u16,
    pub max_struct_fields: u32,
    pub max_enum_variants: u32,
    pub max_inherent_methods: u32,
    pub total_panic_sites: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FileHotspot {
    pub file: String,
    pub total_lines: u32,
    pub prod_sloc: u32,
    pub test_sloc: u32,
    pub prod_items: u32,
    pub total_cognitive: u32,
    pub cognitive_per_100_sloc: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FunctionHotspot {
    pub def_path: String,
    pub crate_name: String,
    pub cognitive_complexity: u32,
    pub cyclomatic_complexity: u32,
    pub max_nesting: u16,
    pub sloc: u32,
    pub span: SourceSpan,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AdtHotspot {
    pub def_path: String,
    pub crate_name: String,
    pub kind: String,
    pub fields: u32,
    pub variants: u32,
    pub inherent_methods: u32,
    pub span: SourceSpan,
}

/// [`PanicSite::kind`] of an indexing expression.
const INDEX: &str = "index";

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PanicSite {
    pub item: String,
    /// The function called or, for an indexing expression, `index into <type>`.
    pub callee: String,
    pub kind: String,
    pub span: SourceSpan,
}

impl StructureReport {
    /// Build a minimal shrink-only `StructureRatchet` capturing every current
    /// exceedance of the configured thresholds in `cfg`.
    pub fn build_ratchet(&self, cfg: &StructureConfig) -> StructureRatchet {
        let mut ratchet = StructureRatchet::default();

        if let Some(limit) = cfg.max_cognitive_complexity {
            for f in &self.functions {
                if f.cognitive_complexity > limit {
                    ratchet
                        .cognitive_complexity
                        .insert(f.def_path.clone(), f.cognitive_complexity);
                }
            }
        }
        if let Some(limit) = cfg.max_nesting_depth {
            for f in &self.functions {
                if f.max_nesting > limit {
                    ratchet
                        .nesting_depth
                        .insert(f.def_path.clone(), f.max_nesting);
                }
            }
        }
        if let Some(limit) = cfg.max_file_prod_sloc {
            for f in &self.files {
                if is_declarative_file(f, cfg) {
                    continue;
                }
                if f.prod_sloc > limit {
                    ratchet.file_prod_sloc.insert(f.file.clone(), f.prod_sloc);
                }
            }
        }
        for adt in &self.adts {
            if is_exempt_adt(&adt.def_path, cfg) {
                continue;
            }
            let mut entry = AdtRatchetEntry::default();
            if let Some(limit) = cfg.max_struct_fields
                && adt.kind != "enum"
                && adt.fields > limit
            {
                entry.fields = Some(adt.fields);
            }
            if let Some(limit) = cfg.max_enum_variants
                && adt.kind == "enum"
                && adt.variants > limit
            {
                entry.variants = Some(adt.variants);
            }
            if let Some(limit) = cfg.max_inherent_methods
                && adt.inherent_methods > limit
            {
                entry.inherent_methods = Some(adt.inherent_methods);
            }
            if entry.fields.is_some()
                || entry.variants.is_some()
                || entry.inherent_methods.is_some()
            {
                ratchet.adts.insert(adt.def_path.clone(), entry);
            }
        }
        if cfg.deny_panics || cfg.deny_indexing {
            let mut counts: BTreeMap<String, usize> = BTreeMap::new();
            for site in self.panic_sites.iter().filter(|s| is_denied(s, cfg)) {
                *counts.entry(site.item.clone()).or_default() += 1;
            }
            ratchet.panics = counts;
        }

        ratchet
    }
}

/// Whether `deny_panics` or `deny_indexing` denies this site. With both off, a
/// ratchet left from before still counts every site.
fn is_denied(site: &PanicSite, cfg: &StructureConfig) -> bool {
    site.kind == INDEX || cfg.deny_panics || !cfg.deny_indexing
}

/// Returns `true` iff `unit_kind` represents a production compilation unit.
pub fn is_production_unit(unit_kind: &str) -> bool {
    matches!(
        unit_kind,
        "lib" | "rlib" | "dylib" | "cdylib" | "staticlib" | "proc-macro" | "bin"
    ) || unit_kind.starts_with("bin:")
}

fn normalize_file_path(raw: &str, repo_root: Option<&Path>) -> String {
    let cleaned = raw.replace('\\', "/");
    if let Some(root) = repo_root {
        let candidates = [root.canonicalize().ok(), Some(root.to_path_buf())];
        for cand in candidates.into_iter().flatten() {
            let root_str = cand.to_string_lossy().replace('\\', "/");
            let root_trimmed = root_str.trim_end_matches('/');
            if !root_trimmed.is_empty()
                && let Some(rel) = cleaned
                    .strip_prefix(root_trimmed)
                    .and_then(|s| s.strip_prefix('/'))
            {
                return rel.to_owned();
            }
        }
    }
    cleaned.trim_start_matches("./").to_owned()
}

fn is_non_prod_file_path(path: &str) -> bool {
    path.starts_with("tests/")
        || path.starts_with("benches/")
        || path.starts_with("examples/")
        || path.starts_with("target/")
        || path.contains("/tests/")
        || path.contains("/benches/")
        || path.contains("/examples/")
        || (path.contains("/build/") && path.contains("/out/"))
}

fn matches_file_pattern(path: &str, pattern: &str) -> bool {
    let pat = pattern.trim().replace('\\', "/");
    let pat = pat.trim_start_matches("./");
    if pat.is_empty() {
        return false;
    }
    if path == pat {
        return true;
    }
    if let Some(prefix) = pat.strip_suffix("/**") {
        return path == prefix || path.starts_with(&format!("{prefix}/"));
    }
    if let Some(prefix) = pat.strip_suffix("/*") {
        return path
            .strip_prefix(&format!("{prefix}/"))
            .is_some_and(|rest| !rest.contains('/'));
    }
    if let Some(suffix) = pat.strip_prefix('*') {
        return path.ends_with(suffix);
    }
    if let Some(prefix) = pat.strip_suffix('*') {
        return path.starts_with(prefix);
    }
    path.ends_with(&format!("/{pat}"))
}

fn is_excluded_file(path: &str, cfg: &StructureConfig) -> bool {
    is_non_prod_file_path(path)
        || cfg
            .exclude_files
            .iter()
            .any(|p| matches_file_pattern(path, p))
}

fn is_declarative_file(file: &FileHotspot, cfg: &StructureConfig) -> bool {
    file.total_cognitive <= cfg.declarative_file_max_cognitive
        || cfg
            .declarative_files
            .iter()
            .any(|p| matches_file_pattern(&file.file, p))
}

fn is_exempt_adt(def_path: &str, cfg: &StructureConfig) -> bool {
    let norm = normalize_path(def_path);
    cfg.exempt_adts
        .iter()
        .any(|pat| match_specificity(&norm, pat).is_some())
}

fn has_startup_attr(attrs: &[String]) -> bool {
    attrs
        .iter()
        .any(|a| a == "tauten::startup" || a == "startup" || a.ends_with("::startup"))
}

fn is_in_startup(item: &ItemFacts, startup_entries: &BTreeSet<String>) -> bool {
    startup_entries.contains(&item.def_path)
        || startup_entries
            .iter()
            .any(|e| item.def_path.starts_with(&format!("{e}::")))
}

/// Classify whether a non-macro MIR `CallEdge` is an explicit production panic
/// / `unwrap` / `expect` call (`TAU-U004`).
fn classify_panic_call(call: &CallEdge, cfg: &StructureConfig) -> Option<&'static str> {
    if call.from_macro_expansion {
        return None;
    }
    let callee = call.callee.as_str();
    let tail = callee.rsplit("::").next().unwrap_or(callee);

    if !matches!(call.callee_crate.as_str(), "core" | "std" | "alloc") {
        return None;
    }

    // `rustc`'s `def_path_str` prints `std::option::Option::<T>::unwrap` in `std` crates
    // and `core::option::Option::<T>::unwrap` in `no_std` crates.
    let is_option_or_result = callee.starts_with("core::option::Option::")
        || callee.starts_with("std::option::Option::")
        || callee.starts_with("core::result::Result::")
        || callee.starts_with("std::result::Result::");

    if is_option_or_result {
        if matches!(tail, "unwrap" | "unwrap_err") {
            return Some("unwrap");
        }
        if !cfg.allow_expect && matches!(tail, "expect" | "expect_err") {
            return Some("expect");
        }
    }

    if callee.starts_with("core::panicking::panic")
        || callee.starts_with("std::panicking::panic")
        || callee == "core::panicking::unreachable_display"
        || callee == "std::panicking::unreachable_display"
        || callee == "std::rt::begin_panic"
        || callee == "std::rt::panic_fmt"
        || callee == "std::panic::panic_any"
        || callee == "core::panic::panic_any"
    {
        return Some("panic");
    }

    None
}

fn adt_kind_str(kind: AdtKind) -> &'static str {
    match kind {
        AdtKind::Struct => "struct",
        AdtKind::Enum => "enum",
        AdtKind::Union => "union",
    }
}

/// Run compiler-native HIR/MIR structural health & complexity checks (`#240`).
pub fn analyze_structure(
    crates: &[CrateFacts],
    config: &V2Config,
    repo_root: Option<&Path>,
) -> (StructureReport, Vec<Diagnostic>) {
    let scfg = &config.structure;
    let severity = if scfg.warn_only {
        Severity::Warning
    } else {
        Severity::Error
    };
    let basis = if scfg.warn_only {
        ClaimBasis::Heuristic
    } else {
        ClaimBasis::CompilerMir
    };

    // Collect `#[tauten::startup]` / `[startup] entry` boundaries for TAU-U004 exemption.
    let mut startup_entries: BTreeSet<String> = config.startup.entry.iter().cloned().collect();
    for c in crates {
        if !is_production_unit(&c.unit_kind) {
            continue;
        }
        for item in &c.items {
            if has_startup_attr(&item.attrs) {
                startup_entries.insert(item.def_path.clone());
            }
        }
    }

    // 1. Collect deduplicated production files, functions, ADTs, inherent method counts, and panic sites.
    let mut files_by_path: BTreeMap<String, FileHotspot> = BTreeMap::new();
    let mut fns_by_path: BTreeMap<String, FunctionHotspot> = BTreeMap::new();
    let mut inherent_methods_by_adt: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut adts_by_path: BTreeMap<String, AdtHotspot> = BTreeMap::new();
    let mut panic_sites_set: BTreeSet<(String, String, SourceSpan)> = BTreeSet::new();
    let mut panic_sites: Vec<PanicSite> = Vec::new();

    for c in crates {
        if !is_production_unit(&c.unit_kind) {
            continue;
        }

        for f in &c.files {
            let norm = normalize_file_path(&f.file, repo_root);
            if is_excluded_file(&norm, scfg) {
                continue;
            }
            let cog_density = if f.prod_sloc > 0 {
                (f.total_cognitive as f64 * 100.0) / (f.prod_sloc as f64)
            } else {
                0.0
            };
            files_by_path
                .entry(norm.clone())
                .and_modify(|existing| {
                    if f.prod_sloc > existing.prod_sloc
                        || (f.prod_sloc == existing.prod_sloc
                            && f.total_cognitive > existing.total_cognitive)
                    {
                        existing.total_lines = f.total_lines;
                        existing.prod_sloc = f.prod_sloc;
                        existing.test_sloc = f.test_sloc;
                        existing.prod_items = f.prod_items;
                        existing.total_cognitive = f.total_cognitive;
                        existing.cognitive_per_100_sloc = cog_density;
                    }
                })
                .or_insert_with(|| FileHotspot {
                    file: norm,
                    total_lines: f.total_lines,
                    prod_sloc: f.prod_sloc,
                    test_sloc: f.test_sloc,
                    prod_items: f.prod_items,
                    total_cognitive: f.total_cognitive,
                    cognitive_per_100_sloc: cog_density,
                });
        }

        for item in &c.items {
            if item.is_test {
                continue;
            }
            let item_file = normalize_file_path(&item.span.file, repo_root);
            if !item_file.is_empty() && is_excluded_file(&item_file, scfg) {
                continue;
            }

            if !item.is_macro_generated {
                if item.kind == ItemKind::Method
                    && let Some(self_adt) = &item.inherent_self_adt
                {
                    inherent_methods_by_adt
                        .entry(self_adt.clone())
                        .or_default()
                        .insert(item.def_path.clone());
                }

                if let Some(m) = item.body_metrics {
                    let mut norm_span = item.span.clone();
                    norm_span.file = item_file.clone();
                    fns_by_path
                        .entry(item.def_path.clone())
                        .and_modify(|f| {
                            f.cognitive_complexity =
                                f.cognitive_complexity.max(m.cognitive_complexity);
                            f.cyclomatic_complexity =
                                f.cyclomatic_complexity.max(m.cyclomatic_complexity);
                            f.max_nesting = f.max_nesting.max(m.max_nesting);
                            f.sloc = f.sloc.max(m.sloc);
                        })
                        .or_insert_with(|| FunctionHotspot {
                            def_path: item.def_path.clone(),
                            crate_name: c.crate_name.clone(),
                            cognitive_complexity: m.cognitive_complexity,
                            cyclomatic_complexity: m.cyclomatic_complexity,
                            max_nesting: m.max_nesting,
                            sloc: m.sloc,
                            span: norm_span,
                        });
                }
            }

            // TAU-U004: production panics, unwraps and indexing. The initializer of a
            // const or static is evaluated by the compiler, where a panic is a compile
            // error. Runs even on macro-wrapped coroutines (e.g. `#[tokio::main]`,
            // `#[async_trait]`): sites inside a macro are marked.
            if matches!(item.kind, ItemKind::Const | ItemKind::Static)
                || is_in_startup(item, &startup_entries)
            {
                continue;
            }
            let calls = item.calls.iter().filter_map(|call| {
                let kind = classify_panic_call(call, scfg)?;
                Some((kind, call.callee.clone(), &call.span))
            });
            let indexing = item
                .index_sites
                .iter()
                .filter(|site| scfg.deny_indexing && !site.from_macro_expansion)
                .map(|site| (INDEX, format!("index into {}", site.indexed), &site.span));
            for (kind, callee, span) in calls.chain(indexing) {
                let mut span = span.clone();
                span.file = normalize_file_path(&span.file, repo_root);
                if !span.file.is_empty() && is_excluded_file(&span.file, scfg) {
                    continue;
                }
                let dedup_key = (item.def_path.clone(), callee.clone(), span.clone());
                if panic_sites_set.insert(dedup_key) {
                    panic_sites.push(PanicSite {
                        item: item.def_path.clone(),
                        callee,
                        kind: kind.to_owned(),
                        span,
                    });
                }
            }
        }

        for adt in &c.adts {
            if adt.is_test || adt.is_macro_generated {
                continue;
            }
            let adt_file = normalize_file_path(&adt.span.file, repo_root);
            if !adt_file.is_empty() && is_excluded_file(&adt_file, scfg) {
                continue;
            }
            let fields = match adt.kind {
                AdtKind::Struct | AdtKind::Union => {
                    adt.variants.first().map(|v| v.fields.len()).unwrap_or(0) as u32
                }
                AdtKind::Enum => adt.variants.iter().map(|v| v.fields.len()).sum::<usize>() as u32,
            };
            let variants = match adt.kind {
                AdtKind::Enum => adt.variants.len() as u32,
                AdtKind::Struct | AdtKind::Union => 0,
            };
            let mut norm_span = adt.span.clone();
            norm_span.file = adt_file;
            adts_by_path
                .entry(adt.def_path.clone())
                .and_modify(|a| {
                    a.fields = a.fields.max(fields);
                    a.variants = a.variants.max(variants);
                })
                .or_insert_with(|| AdtHotspot {
                    def_path: adt.def_path.clone(),
                    crate_name: c.crate_name.clone(),
                    kind: adt_kind_str(adt.kind).to_owned(),
                    fields,
                    variants,
                    inherent_methods: 0,
                    span: norm_span,
                });
        }
    }

    for (def_path, adt) in &mut adts_by_path {
        adt.inherent_methods = inherent_methods_by_adt
            .get(def_path)
            .map(BTreeSet::len)
            .unwrap_or(0) as u32;
    }

    let mut files: Vec<FileHotspot> = files_by_path.values().cloned().collect();
    files.sort_by(|a, b| {
        b.prod_sloc
            .cmp(&a.prod_sloc)
            .then_with(|| b.total_cognitive.cmp(&a.total_cognitive))
            .then_with(|| a.file.cmp(&b.file))
    });

    let mut functions: Vec<FunctionHotspot> = fns_by_path.values().cloned().collect();
    functions.sort_by(|a, b| {
        b.cognitive_complexity
            .cmp(&a.cognitive_complexity)
            .then_with(|| b.max_nesting.cmp(&a.max_nesting))
            .then_with(|| b.sloc.cmp(&a.sloc))
            .then_with(|| a.def_path.cmp(&b.def_path))
    });

    let mut adts: Vec<AdtHotspot> = adts_by_path.values().cloned().collect();
    adts.sort_by(|a, b| {
        b.inherent_methods
            .cmp(&a.inherent_methods)
            .then_with(|| b.fields.cmp(&a.fields))
            .then_with(|| b.variants.cmp(&a.variants))
            .then_with(|| a.def_path.cmp(&b.def_path))
    });

    panic_sites.sort_by(|a, b| {
        a.item
            .cmp(&b.item)
            .then_with(|| a.span.cmp(&b.span))
            .then_with(|| a.callee.cmp(&b.callee))
    });

    let summary = StructureSummary {
        total_files: files.len(),
        total_prod_sloc: files.iter().map(|f| f.prod_sloc).sum(),
        total_test_sloc: files.iter().map(|f| f.test_sloc).sum(),
        max_file_prod_sloc: files.iter().map(|f| f.prod_sloc).max().unwrap_or(0),
        max_cognitive_complexity: functions
            .iter()
            .map(|f| f.cognitive_complexity)
            .max()
            .unwrap_or(0),
        max_nesting_depth: functions.iter().map(|f| f.max_nesting).max().unwrap_or(0),
        max_struct_fields: adts
            .iter()
            .filter(|a| a.kind != "enum")
            .map(|a| a.fields)
            .max()
            .unwrap_or(0),
        max_enum_variants: adts
            .iter()
            .filter(|a| a.kind == "enum")
            .map(|a| a.variants)
            .max()
            .unwrap_or(0),
        max_inherent_methods: adts.iter().map(|a| a.inherent_methods).max().unwrap_or(0),
        total_panic_sites: panic_sites.len(),
    };

    // 2. Load optional shrink-only ratchet (ratchet_file merged with inline `[structure.ratchet]`).
    let mut diagnostics = Vec::new();
    let mut ratchet = StructureRatchet::default();
    if let Some(rel) = &scfg.ratchet_file
        && let Some(root) = repo_root
    {
        let full = if Path::new(rel).is_absolute() {
            Path::new(rel).to_path_buf()
        } else {
            root.join(rel)
        };
        match StructureRatchet::load_file(&full) {
            Ok(loaded) => ratchet.merge_from(&loaded),
            Err(e) if e.kind() == io::ErrorKind::NotFound => {}
            Err(e) => {
                diagnostics.push(Diagnostic {
                    rule: "TAU-C001".into(),
                    severity: Severity::Error,
                    claim_basis: ClaimBasis::CompilerMir,
                    item: full.display().to_string(),
                    span: SourceSpan::default(),
                    message: format!(
                        "failed to parse structure ratchet file `{}`: {e}",
                        full.display()
                    ),
                    detail: Some(
                        "fix or regenerate via `cargo tauten structure --write-ratchet`".into(),
                    ),
                    help: None,
                });
            }
        }
    }
    ratchet.merge_from(&scfg.ratchet);
    let ratchet_basis = if scfg.warn_only {
        ClaimBasis::Heuristic
    } else {
        ClaimBasis::ProvedUnderAssumptions
    };

    // 3. Enforce TAU-C001: function cognitive complexity (via Lean-proved `ratchet_check`, #242).
    if let Some(limit) = scfg.max_cognitive_complexity {
        for f in &functions {
            let recorded = ratchet.cognitive_complexity.get(&f.def_path).copied();
            match ratchet_check(f.cognitive_complexity, limit, recorded) {
                RatchetVerdict::Clean
                | RatchetVerdict::Ratcheted
                | RatchetVerdict::StaleBaseline => {}
                RatchetVerdict::ExceededLimit | RatchetVerdict::Regressed => {
                    let cap_desc = match recorded {
                        Some(rec) if rec > limit => format!("ratchet {rec} (global limit {limit})"),
                        _ => format!("limit {limit}"),
                    };
                    diagnostics.push(Diagnostic {
                        rule: "TAU-C001".into(),
                        severity,
                        claim_basis: if recorded.is_some() { ratchet_basis } else { basis },
                        item: f.def_path.clone(),
                        span: f.span.clone(),
                        message: format!(
                            "function `{}` has cognitive complexity {} exceeding {cap_desc} (cyclomatic={}, nesting={}, sloc={})",
                            f.def_path, f.cognitive_complexity, f.cyclomatic_complexity, f.max_nesting, f.sloc
                        ),
                        detail: Some(
                            "extract cohesive helpers or simplify nested branches (inline closures roll up into the enclosing fn)"
                                .into(),
                        ),
                        help: None,
                    });
                }
            }
        }
    }
    for (path, &recorded) in &ratchet.cognitive_complexity {
        let current = fns_by_path
            .get(path)
            .map(|f| f.cognitive_complexity)
            .unwrap_or(0);
        let limit = scfg.max_cognitive_complexity.unwrap_or(0);
        if ratchet_check(current, limit, Some(recorded)) == RatchetVerdict::StaleBaseline {
            diagnostics.push(Diagnostic {
                rule: "TAU-C001".into(),
                severity,
                claim_basis: ratchet_basis,
                item: path.clone(),
                span: fns_by_path
                    .get(path)
                    .map(|f| f.span.clone())
                    .unwrap_or_default(),
                message: format!(
                    "structure ratchet entry for `{path}` cognitive_complexity is stale (recorded {recorded}, now {current})"
                ),
                detail: Some(
                    "shrink or remove the entry via `cargo tauten structure --write-ratchet` to lock in progress"
                        .into(),
                ),
                help: Some("run `cargo tauten structure --write-ratchet` to tighten the baseline".into()),
            });
        }
    }

    // 4. Enforce TAU-C002: function control-flow nesting depth.
    if let Some(limit) = scfg.max_nesting_depth {
        for f in &functions {
            let recorded = ratchet.nesting_depth.get(&f.def_path).copied();
            match ratchet_check(
                u32::from(f.max_nesting),
                u32::from(limit),
                recorded.map(u32::from),
            ) {
                RatchetVerdict::Clean
                | RatchetVerdict::Ratcheted
                | RatchetVerdict::StaleBaseline => {}
                RatchetVerdict::ExceededLimit | RatchetVerdict::Regressed => {
                    let cap_desc = match recorded {
                        Some(rec) if rec > limit => format!("ratchet {rec} (global limit {limit})"),
                        _ => format!("limit {limit}"),
                    };
                    diagnostics.push(Diagnostic {
                        rule: "TAU-C002".into(),
                        severity,
                        claim_basis: if recorded.is_some() { ratchet_basis } else { basis },
                        item: f.def_path.clone(),
                        span: f.span.clone(),
                        message: format!(
                            "function `{}` has control-flow nesting depth {} exceeding {cap_desc}",
                            f.def_path, f.max_nesting
                        ),
                        detail: Some(
                            "flatten with early returns / `let ... else` guard clauses or extract a helper"
                                .into(),
                        ),
                        help: None,
                    });
                }
            }
        }
    }
    for (path, &recorded) in &ratchet.nesting_depth {
        let current = fns_by_path.get(path).map(|f| f.max_nesting).unwrap_or(0);
        let limit = scfg.max_nesting_depth.unwrap_or(0);
        if ratchet_check(
            u32::from(current),
            u32::from(limit),
            Some(u32::from(recorded)),
        ) == RatchetVerdict::StaleBaseline
        {
            diagnostics.push(Diagnostic {
                rule: "TAU-C002".into(),
                severity,
                claim_basis: ratchet_basis,
                item: path.clone(),
                span: fns_by_path
                    .get(path)
                    .map(|f| f.span.clone())
                    .unwrap_or_default(),
                message: format!(
                    "structure ratchet entry for `{path}` nesting_depth is stale (recorded {recorded}, now {current})"
                ),
                detail: Some(
                    "shrink or remove the entry via `cargo tauten structure --write-ratchet` to lock in progress"
                        .into(),
                ),
                help: Some("run `cargo tauten structure --write-ratchet` to tighten the baseline".into()),
            });
        }
    }

    // 5. Enforce TAU-C003: file non-test production SLOC.
    if let Some(limit) = scfg.max_file_prod_sloc {
        for f in &files {
            if is_declarative_file(f, scfg) {
                continue;
            }
            let recorded = ratchet.file_prod_sloc.get(&f.file).copied();
            match ratchet_check(f.prod_sloc, limit, recorded) {
                RatchetVerdict::Clean
                | RatchetVerdict::Ratcheted
                | RatchetVerdict::StaleBaseline => {}
                RatchetVerdict::ExceededLimit | RatchetVerdict::Regressed => {
                    let cap_desc = match recorded {
                        Some(rec) if rec > limit => format!("ratchet {rec} (global limit {limit})"),
                        _ => format!("limit {limit}"),
                    };
                    diagnostics.push(Diagnostic {
                        rule: "TAU-C003".into(),
                        severity,
                        claim_basis: if recorded.is_some() { ratchet_basis } else { basis },
                        item: f.file.clone(),
                        span: SourceSpan {
                            file: f.file.clone(),
                            line: 1,
                            col: 1,
                            end_line: f.total_lines,
                            end_col: 1,
                        },
                        message: format!(
                            "file `{}` has {} production SLOC exceeding {cap_desc} (test_sloc={}, total_cognitive={})",
                            f.file, f.prod_sloc, f.test_sloc, f.total_cognitive
                        ),
                        detail: Some(
                            "split cohesive submodules or exempt pure data tables in `[structure].declarative_files`"
                                .into(),
                        ),
                        help: None,
                    });
                }
            }
        }
    }
    for (file_path, &recorded) in &ratchet.file_prod_sloc {
        let current = files_by_path
            .get(file_path)
            .filter(|f| !is_declarative_file(f, scfg))
            .map(|f| f.prod_sloc)
            .unwrap_or(0);
        let limit = scfg.max_file_prod_sloc.unwrap_or(0);
        if ratchet_check(current, limit, Some(recorded)) == RatchetVerdict::StaleBaseline {
            diagnostics.push(Diagnostic {
                rule: "TAU-C003".into(),
                severity,
                claim_basis: ratchet_basis,
                item: file_path.clone(),
                span: SourceSpan {
                    file: file_path.clone(),
                    line: 1,
                    col: 1,
                    end_line: 1,
                    end_col: 1,
                },
                message: format!(
                    "structure ratchet entry for `{file_path}` file_prod_sloc is stale (recorded {recorded}, now {current})"
                ),
                detail: Some(
                    "shrink or remove the entry via `cargo tauten structure --write-ratchet` to lock in progress"
                        .into(),
                ),
                help: Some("run `cargo tauten structure --write-ratchet` to tighten the baseline".into()),
            });
        }
    }

    // 6. Enforce TAU-C004: split-invariant ADT surface budgets.
    for adt in &adts {
        if is_exempt_adt(&adt.def_path, scfg) {
            continue;
        }
        let r = ratchet.adts.get(&adt.def_path);

        if let Some(limit) = scfg.max_struct_fields
            && adt.kind != "enum"
        {
            let recorded = r.and_then(|e| e.fields);
            if matches!(
                ratchet_check(adt.fields, limit, recorded),
                RatchetVerdict::ExceededLimit | RatchetVerdict::Regressed
            ) {
                let cap_desc = match recorded {
                    Some(rec) if rec > limit => format!("ratchet {rec} (global limit {limit})"),
                    _ => format!("limit {limit}"),
                };
                diagnostics.push(Diagnostic {
                    rule: "TAU-C004".into(),
                    severity,
                    claim_basis: if recorded.is_some() { ratchet_basis } else { basis },
                    item: adt.def_path.clone(),
                    span: adt.span.clone(),
                    message: format!(
                        "{} `{}` has {} fields exceeding {cap_desc}",
                        adt.kind, adt.def_path, adt.fields
                    ),
                    detail: Some(
                        "group cohesive fields into sub-structs or add an explicit exemption/ratchet"
                            .into(),
                    ),
                    help: Some(
                        "extract cohesive sub-structs (and `#[tauten::refined]` value types) to keep ADT surfaces crisp"
                            .into(),
                    ),
                });
            }
        }

        if let Some(limit) = scfg.max_enum_variants
            && adt.kind == "enum"
        {
            let recorded = r.and_then(|e| e.variants);
            if matches!(
                ratchet_check(adt.variants, limit, recorded),
                RatchetVerdict::ExceededLimit | RatchetVerdict::Regressed
            ) {
                let cap_desc = match recorded {
                    Some(rec) if rec > limit => format!("ratchet {rec} (global limit {limit})"),
                    _ => format!("limit {limit}"),
                };
                diagnostics.push(Diagnostic {
                    rule: "TAU-C004".into(),
                    severity,
                    claim_basis: if recorded.is_some() { ratchet_basis } else { basis },
                    item: adt.def_path.clone(),
                    span: adt.span.clone(),
                    message: format!(
                        "enum `{}` has {} variants exceeding {cap_desc}",
                        adt.def_path, adt.variants
                    ),
                    detail: Some(
                        "decompose unrelated variants into nested enums or add an explicit exemption/ratchet"
                            .into(),
                    ),
                    help: Some(
                        "split unrelated command/event groups into nested enums (or model protocol transitions with `tauten::machine::Machine` + `#[derive(tauten::Conform)]`)"
                            .into(),
                    ),
                });
            }
        }

        if let Some(limit) = scfg.max_inherent_methods {
            let recorded = r.and_then(|e| e.inherent_methods);
            if matches!(
                ratchet_check(adt.inherent_methods, limit, recorded),
                RatchetVerdict::ExceededLimit | RatchetVerdict::Regressed
            ) {
                let cap_desc = match recorded {
                    Some(rec) if rec > limit => format!("ratchet {rec} (global limit {limit})"),
                    _ => format!("limit {limit}"),
                };
                diagnostics.push(Diagnostic {
                    rule: "TAU-C004".into(),
                    severity,
                    claim_basis: if recorded.is_some() { ratchet_basis } else { basis },
                    item: adt.def_path.clone(),
                    span: adt.span.clone(),
                    message: format!(
                        "{} `{}` has {} inherent methods (across all impl blocks/files) exceeding {cap_desc}",
                        adt.kind, adt.def_path, adt.inherent_methods
                    ),
                    detail: Some(
                        "split responsibilities into dedicated types/services (splitting `impl` blocks across files does not bypass this cap)"
                            .into(),
                    ),
                    help: Some(
                        "decompose into smaller pure domain types or a `tauten::machine::Machine` + `WorldDriver` (`#[derive(tauten::Conform)]`)"
                            .into(),
                    ),
                });
            }
        }
    }
    for (adt_path, entry) in &ratchet.adts {
        let cur = adts_by_path.get(adt_path);
        let span = cur.map(|a| a.span.clone()).unwrap_or_default();
        if let Some(recorded) = entry.fields {
            let now = cur.map(|a| a.fields).unwrap_or(0);
            let limit = scfg.max_struct_fields.unwrap_or(0);
            if ratchet_check(now, limit, Some(recorded)) == RatchetVerdict::StaleBaseline {
                diagnostics.push(Diagnostic {
                    rule: "TAU-C004".into(),
                    severity,
                    claim_basis: ratchet_basis,
                    item: adt_path.clone(),
                    span: span.clone(),
                    message: format!(
                        "structure ratchet entry for `{adt_path}` fields is stale (recorded {recorded}, now {now})"
                    ),
                    detail: Some("update via `cargo tauten structure --write-ratchet`".into()),
                    help: Some("run `cargo tauten structure --write-ratchet` to tighten the baseline".into()),
                });
            }
        }
        if let Some(recorded) = entry.variants {
            let now = cur.map(|a| a.variants).unwrap_or(0);
            let limit = scfg.max_enum_variants.unwrap_or(0);
            if ratchet_check(now, limit, Some(recorded)) == RatchetVerdict::StaleBaseline {
                diagnostics.push(Diagnostic {
                    rule: "TAU-C004".into(),
                    severity,
                    claim_basis: ratchet_basis,
                    item: adt_path.clone(),
                    span: span.clone(),
                    message: format!(
                        "structure ratchet entry for `{adt_path}` variants is stale (recorded {recorded}, now {now})"
                    ),
                    detail: Some("update via `cargo tauten structure --write-ratchet`".into()),
                    help: Some("run `cargo tauten structure --write-ratchet` to tighten the baseline".into()),
                });
            }
        }
        if let Some(recorded) = entry.inherent_methods {
            let now = cur.map(|a| a.inherent_methods).unwrap_or(0);
            let limit = scfg.max_inherent_methods.unwrap_or(0);
            if ratchet_check(now, limit, Some(recorded)) == RatchetVerdict::StaleBaseline {
                diagnostics.push(Diagnostic {
                    rule: "TAU-C004".into(),
                    severity,
                    claim_basis: ratchet_basis,
                    item: adt_path.clone(),
                    span,
                    message: format!(
                        "structure ratchet entry for `{adt_path}` inherent_methods is stale (recorded {recorded}, now {now})"
                    ),
                    detail: Some("update via `cargo tauten structure --write-ratchet`".into()),
                    help: Some("run `cargo tauten structure --write-ratchet` to tighten the baseline".into()),
                });
            }
        }
    }

    // 7. Enforce TAU-U004: macro-aware production panics / unwrap / expect / indexing.
    let mut panics_by_item: BTreeMap<String, Vec<&PanicSite>> = BTreeMap::new();
    for site in panic_sites.iter().filter(|s| is_denied(s, scfg)) {
        panics_by_item
            .entry(site.item.clone())
            .or_default()
            .push(site);
    }
    if scfg.deny_panics || scfg.deny_indexing {
        for (item_path, sites) in &panics_by_item {
            let actual = sites.len().min(u32::MAX as usize) as u32;
            let recorded = ratchet
                .panics
                .get(item_path)
                .map(|&n| n.min(u32::MAX as usize) as u32);
            if matches!(
                ratchet_check(actual, 0, recorded),
                RatchetVerdict::ExceededLimit | RatchetVerdict::Regressed
            ) {
                let first = sites[0];
                let sample: Vec<&str> = sites.iter().take(3).map(|s| s.callee.as_str()).collect();
                let limit_note = match recorded {
                    Some(allowed) if allowed > 0 => {
                        format!(" (grew from ratchet {allowed} to {})", sites.len())
                    }
                    _ => format!(" ({} site(s))", sites.len()),
                };
                diagnostics.push(Diagnostic {
                    rule: "TAU-U004".into(),
                    severity,
                    claim_basis: if recorded.is_some() { ratchet_basis } else { basis },
                    item: item_path.clone(),
                    span: first.span.clone(),
                    message: format!(
                        "production item `{item_path}` has a panicking path `{}`{limit_note}",
                        first.callee
                    ),
                    detail: Some(format!(
                        "handle errors explicitly with `?`/`ok_or`, use `.get(..)` instead of indexing, or move startup invariants into `#[tauten::startup]` (found: {})",
                        sample.join(", ")
                    )),
                    help: Some(
                        "enforce invariants at the boundary with `#[tauten::refined(..., serde)]` or use Lean-proved `tauten::pool::Pool<T>` / `?` propagation instead of panicking"
                            .into(),
                    ),
                });
            }
        }
    }
    for (item_path, &recorded) in &ratchet.panics {
        let now = panics_by_item
            .get(item_path)
            .map(|v| v.len().min(u32::MAX as usize) as u32)
            .unwrap_or(0);
        let rec_u32 = recorded.min(u32::MAX as usize) as u32;
        if ratchet_check(now, 0, Some(rec_u32)) == RatchetVerdict::StaleBaseline {
            diagnostics.push(Diagnostic {
                rule: "TAU-U004".into(),
                severity,
                claim_basis: ratchet_basis,
                item: item_path.clone(),
                span: panics_by_item
                    .get(item_path)
                    .and_then(|v| v.first())
                    .map(|s| s.span.clone())
                    .unwrap_or_default(),
                message: format!(
                    "structure ratchet entry for `{item_path}` panics is stale (recorded {recorded}, now {now})"
                ),
                detail: Some(
                    "shrink or remove the entry via `cargo tauten structure --write-ratchet` to lock in progress"
                        .into(),
                ),
                help: Some("run `cargo tauten structure --write-ratchet` to tighten the baseline".into()),
            });
        }
    }

    (
        StructureReport {
            summary,
            files,
            functions,
            adts,
            panic_sites,
        },
        diagnostics,
    )
}
