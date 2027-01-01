//! Sovel-grade MIR Fact Graph analyzer for tauten v2 (`2.0-M2`).
//!
//! Combines:
//! - Lean-proved fixed-point effect/capability propagation & component budgets
//!   (`effects`, `#212`, backed by `tauten-analyzer-kernel`)
//! - MIR protocol checks (`protocol`, `#213`: `TAU-R006` `#[must_finish]`,
//!   `TAU-A020` `JoinHandle` drops, `TAU-A008` `.await`-live guards, `TAU-U003`
//!   `extern "C"` unwinds & transitive `unsafe`/FFI audit)
//! - Narrow startup boundary & anti-forging (`startup`, `#214`: `TAU-S050`, `TAU-S051`)
//! - Transitive persisted shape locks (`persisted`, `#140`: `TAU-P001`)
//! - Intra-crate module cycles, declared components & shrink-only ratchets
//!   (`modules`, `#193`: `TAU-M001`, `TAU-M002`, `TAU-M003`)

pub mod advise;
pub mod config;
pub mod coverage;
pub mod deps;
pub mod effects;
pub mod identity;
pub mod modules;
pub mod persisted;
pub mod protocol;
pub mod startup;
pub mod structure;

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use serde::{Deserialize, Serialize};
use tauten_analyzer_kernel::{RatchetVerdict, ratchet_check};
use tauten_facts::{CrateFacts, SourceSpan};

use crate::config::V2Config;
use crate::deps::DepsReport;
use crate::effects::EffectsReport;
use crate::modules::ModulesReport;
use crate::persisted::PersistedReport;
use crate::protocol::AuditReport;
use crate::startup::StartupReport;
use crate::structure::StructureReport;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Severity {
    Error,
    Warning,
    Info,
}

/// Honest label describing what backs each verdict (per `AGENTS.md` / `TRUST.md`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum ClaimBasis {
    /// Decided by Lean-proved `tauten-analyzer-kernel`, conditional on faithful
    /// `tauten-driver` MIR extraction and effect catalog mapping.
    ProvedUnderAssumptions,
    /// Decided directly over rustc's typed MIR (`tauten-driver`).
    CompilerMir,
    /// Heuristic warning threshold (never blocks CI).
    Heuristic,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Diagnostic {
    pub rule: String,
    pub severity: Severity,
    pub claim_basis: ClaimBasis,
    pub item: String,
    pub span: SourceSpan,
    pub message: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub detail: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub help: Option<String>,
}

/// Complete workspace analysis report.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AnalysisReport {
    pub ok: bool,
    pub error_count: usize,
    pub warning_count: usize,
    pub diagnostics: Vec<Diagnostic>,
    pub effects: EffectsReport,
    pub audit: AuditReport,
    pub startup: StartupReport,
    pub modules: ModulesReport,
    pub deps: DepsReport,
    pub persisted: PersistedReport,
    pub structure: StructureReport,
}

/// Compare a proposed shrink-only ratchet map against an existing baseline using
/// the Lean-proved [`tauten_analyzer_kernel::ratchet_check`] verdict (`#252`).
///
/// Returns human-readable descriptions of every entry that was newly added
/// (`ExceededLimit`) or raised (`Regressed`). Shrinking or removing entries is
/// always permitted.
pub fn check_ratchet_map_shrink<V>(
    section: &str,
    previous: &BTreeMap<String, V>,
    proposed: &BTreeMap<String, V>,
) -> Vec<String>
where
    V: Copy + TryInto<u32>,
{
    let to_u32 = |v: V| -> u32 { v.try_into().unwrap_or(u32::MAX) };
    let mut increases = Vec::new();
    for (key, &new_raw) in proposed {
        let new_val = to_u32(new_raw);
        let prev_val = previous.get(key).copied().map(to_u32);
        match ratchet_check(new_val, 0, prev_val) {
            RatchetVerdict::ExceededLimit => {
                increases.push(format!("{section}.{key}: new entry ({new_val})"));
            }
            RatchetVerdict::Regressed => {
                let rec = prev_val.unwrap_or(0);
                increases.push(format!("{section}.{key}: grew from {rec} to {new_val}"));
            }
            RatchetVerdict::Clean | RatchetVerdict::Ratcheted | RatchetVerdict::StaleBaseline => {}
        }
    }
    increases
}

/// Run the full tauten v2 analysis suite over extracted workspace facts.
///
/// Every rule applies to every compilation of a target, for the host and for each
/// target platform: they can differ in features and in `cfg`. Where a rule counts
/// something, the highest count of any compilation is the one that is judged.
pub fn analyze_workspace(
    crates: &[CrateFacts],
    config: &V2Config,
    repo_root: Option<&Path>,
) -> AnalysisReport {
    let has_variants = crates.iter().any(|c| c.is_variant);
    let mut diagnostics = identity::unresolved_references(crates, repo_root);

    let (effects_report, eff_diags) = effects::analyze_effects(crates, config);
    diagnostics.extend(eff_diags);

    let (audit_report, proto_diags) = protocol::analyze_protocol(crates, config, &effects_report);
    diagnostics.extend(proto_diags);

    let (startup_report, startup_diags) = startup::analyze_startup(crates, config, repo_root);
    diagnostics.extend(startup_diags);

    let (persisted_report, pers_diags) = persisted::analyze_persisted(crates, config, repo_root);
    diagnostics.extend(pers_diags);

    let (modules_report, mod_diags) = modules::analyze_modules(crates, config, repo_root);
    diagnostics.extend(mod_diags);

    let (deps_report, deps_diags) = deps::analyze_deps(crates, config, repo_root);
    diagnostics.extend(deps_diags);

    let (structure_report, struct_diags) = structure::analyze_structure(crates, config, repo_root);
    diagnostics.extend(struct_diags);

    diagnostics.sort_by(|a, b| {
        a.rule
            .cmp(&b.rule)
            .then_with(|| a.span.cmp(&b.span))
            .then_with(|| a.item.cmp(&b.item))
    });
    // Code that is compiled several times is at fault once.
    let mut seen = BTreeSet::new();
    diagnostics.retain(|d| {
        !has_variants
            || seen.insert((
                d.rule.clone(),
                d.item.clone(),
                d.span.clone(),
                d.message.clone(),
            ))
    });

    let error_count = diagnostics
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .count();
    let warning_count = diagnostics
        .iter()
        .filter(|d| d.severity == Severity::Warning)
        .count();

    AnalysisReport {
        ok: error_count == 0,
        error_count,
        warning_count,
        diagnostics,
        effects: effects_report,
        audit: audit_report,
        startup: startup_report,
        modules: modules_report,
        deps: deps_report,
        persisted: persisted_report,
        structure: structure_report,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use tauten_facts::{
        AdtFacts, AdtKind, AwaitLiveFact, CallEdge, CallKind, CaptureFact, CaptureKind, CrateId,
        DefKey, DefRef, DropFact, DynCoercionFact, FORMAT_VERSION, FieldFacts, ItemFacts, ItemKind,
        SignatureFacts, TypeRef, VariantFacts,
    };

    fn empty_item(def_path: &str, module_path: &str) -> ItemFacts {
        ItemFacts {
            def_key: DefKey::synthetic(def_path),
            def_path: def_path.into(),
            module_path: module_path.into(),
            kind: ItemKind::Fn,
            span: SourceSpan {
                file: "src/lib.rs".into(),
                line: 1,
                col: 1,
                end_line: 10,
                end_col: 1,
            },
            is_test: false,
            is_macro_generated: false,
            is_unsafe_fn: false,
            abi: "Rust".into(),
            is_exported_extern: false,
            may_unwind: false,
            inherent_self_adt: None,
            body_metrics: None,
            attrs: vec![],
            signature: SignatureFacts::default(),
            calls: vec![],
            index_sites: Vec::new(),
            captures: vec![],
            dyn_coercions: vec![],
            unsafe_sites: vec![],
            drops: vec![],
            await_live_types: vec![],
            serde_boundaries: vec![],
        }
    }

    #[test]
    fn closure_capture_and_dyn_coercion_caught_by_proved_kernel() {
        // Sovel A55 / A68: pure component captures `WriteDir` in a closure and
        // hides it behind `dyn Fn()`.
        let mut pure_fn = empty_item("app::domain::compute", "app::domain");
        pure_fn.dyn_coercions.push(DynCoercionFact {
            source_ty: TypeRef {
                display: "{closure@src/lib.rs:5:9}".into(),
                defs: vec![DefRef::synthetic("app::domain::compute::{closure#0}")],
                ..TypeRef::default()
            },
            target_trait: DefRef::synthetic("core::ops::function::Fn"),
            span: SourceSpan::default(),
        });

        let mut closure = empty_item("app::domain::compute::{closure#0}", "app::domain");
        closure.kind = ItemKind::Closure;
        closure.captures.push(CaptureFact {
            parent_key: DefKey::synthetic("app::domain::compute"),
            parent_def_path: "app::domain::compute".into(),
            ty: TypeRef {
                display: "tauten::cap::WriteDir".into(),
                defs: vec![DefRef::synthetic("tauten::cap::WriteDir")],
                ..TypeRef::default()
            },
            capture_kind: CaptureKind::ByValue,
            span: SourceSpan::default(),
        });

        let crates = vec![CrateFacts {
            format_version: FORMAT_VERSION,
            crate_name: "app".into(),
            crate_id: CrateId::synthetic("app"),
            artifact: String::new(),
            root: String::new(),
            extern_roots: Default::default(),
            tauten_version: tauten_facts::TAUTEN_VERSION.into(),
            inputs: Vec::new(),
            is_variant: false,
            unit_kind: "lib".into(),
            rustc_version: "test".into(),
            modules: vec![],
            items: vec![pure_fn, closure],
            adts: vec![],
            files: vec![],
        }];

        let cfg: V2Config = toml::from_str(
            r#"
            [components.domain]
            match = ["app::domain::**"]
            effects = []
            "#,
        )
        .unwrap();

        let report = analyze_workspace(&crates, &cfg, None);
        assert!(!report.ok);
        assert!(!report.effects.budget_clean);
        assert!(
            report
                .diagnostics
                .iter()
                .any(|d| d.rule == "TAU-E001" && d.item == "app::domain::compute")
        );
    }

    #[test]
    fn protocol_checks_catch_must_finish_join_handle_await_guard_and_extern_c_unwind() {
        let mut fn_item = empty_item("app::worker", "app");
        fn_item.drops.push(DropFact {
            ty: TypeRef {
                display: "app::Tx".into(),
                defs: vec![DefRef::synthetic("app::Tx")],
                ..TypeRef::default()
            },
            local_name: Some("tx".into()),
            is_unwind: false,
            span: SourceSpan::default(),
        });
        fn_item.drops.push(DropFact {
            ty: TypeRef {
                display: "tokio::task::JoinHandle<()>".into(),
                defs: vec![DefRef::synthetic("tokio::task::JoinHandle")],
                ..TypeRef::default()
            },
            local_name: Some("jh".into()),
            is_unwind: false,
            span: SourceSpan::default(),
        });

        let mut async_item = empty_item("app::bad_async::{closure#0}", "app");
        async_item.kind = ItemKind::Coroutine;
        async_item.await_live_types.push(AwaitLiveFact {
            ty: TypeRef {
                display: "std::sync::MutexGuard<'_, u32>".into(),
                defs: vec![DefRef::synthetic("std::sync::poison::mutex::MutexGuard")],
                ..TypeRef::default()
            },
            span: SourceSpan::default(),
        });

        let mut ffi_item = empty_item("app::c_entry", "app");
        ffi_item.abi = "C".into();
        ffi_item.is_exported_extern = true;
        ffi_item.may_unwind = true;

        let crates = vec![CrateFacts {
            format_version: FORMAT_VERSION,
            crate_name: "app".into(),
            crate_id: CrateId::synthetic("app"),
            artifact: String::new(),
            root: String::new(),
            extern_roots: Default::default(),
            tauten_version: tauten_facts::TAUTEN_VERSION.into(),
            inputs: Vec::new(),
            is_variant: false,
            unit_kind: "lib".into(),
            rustc_version: "test".into(),
            modules: vec![],
            items: vec![fn_item, async_item, ffi_item],
            adts: vec![AdtFacts {
                def_key: DefKey::synthetic("app::Tx"),
                def_path: "app::Tx".into(),
                module_path: "app".into(),
                kind: AdtKind::Struct,
                span: SourceSpan::default(),
                is_test: false,
                is_macro_generated: false,
                has_drop_impl: false,
                attrs: vec!["must_finish".into()],
                variants: vec![VariantFacts {
                    name: "Tx".into(),
                    fields: vec![],
                }],
            }],
            files: vec![],
        }];

        let report = analyze_workspace(&crates, &V2Config::default(), None);
        let rules: Vec<&str> = report.diagnostics.iter().map(|d| d.rule.as_str()).collect();
        assert!(rules.contains(&"TAU-R006"), "missing TAU-R006: {rules:?}");
        assert!(rules.contains(&"TAU-A020"), "missing TAU-A020: {rules:?}");
        assert!(rules.contains(&"TAU-A008"), "missing TAU-A008: {rules:?}");
        assert!(rules.contains(&"TAU-U003"), "missing TAU-U003: {rules:?}");
    }

    #[test]
    fn transitive_persisted_lock_detects_nested_field_change() {
        let make_crates = |extra_field: bool| {
            let mut inner_fields = vec![FieldFacts {
                name: "k1".into(),
                ty: TypeRef {
                    display: "u64".into(),
                    ..TypeRef::default()
                },
            }];
            if extra_field {
                inner_fields.push(FieldFacts {
                    name: "k2".into(),
                    ty: TypeRef {
                        display: "String".into(),
                        defs: vec![DefRef::synthetic("alloc::string::String")],
                        ..TypeRef::default()
                    },
                });
            }
            vec![CrateFacts {
                format_version: FORMAT_VERSION,
                crate_name: "strop".into(),
                crate_id: CrateId::synthetic("strop"),
                artifact: String::new(),
                root: String::new(),
                extern_roots: Default::default(),
                tauten_version: tauten_facts::TAUTEN_VERSION.into(),
                inputs: Vec::new(),
                is_variant: false,
                unit_kind: "lib".into(),
                rustc_version: "test".into(),
                modules: vec![],
                items: vec![],
                adts: vec![
                    AdtFacts {
                        def_key: DefKey::synthetic("strop::TapeSeed"),
                        def_path: "strop::TapeSeed".into(),
                        module_path: "strop".into(),
                        kind: AdtKind::Struct,
                        span: SourceSpan::default(),
                        is_test: false,
                        is_macro_generated: false,
                        has_drop_impl: false,
                        attrs: vec!["tauten::persisted".into()],
                        variants: vec![VariantFacts {
                            name: "TapeSeed".into(),
                            fields: vec![FieldFacts {
                                name: "cfg".into(),
                                ty: TypeRef {
                                    display: "strop::NestedCfg".into(),
                                    defs: vec![DefRef::synthetic("strop::NestedCfg")],
                                    ..TypeRef::default()
                                },
                            }],
                        }],
                    },
                    AdtFacts {
                        def_key: DefKey::synthetic("strop::NestedCfg"),
                        def_path: "strop::NestedCfg".into(),
                        module_path: "strop".into(),
                        kind: AdtKind::Struct,
                        span: SourceSpan::default(),
                        is_test: false,
                        is_macro_generated: false,
                        has_drop_impl: false,
                        attrs: vec![],
                        variants: vec![VariantFacts {
                            name: "NestedCfg".into(),
                            fields: inner_fields,
                        }],
                    },
                ],
                files: vec![],
            }]
        };

        let tmp =
            std::env::temp_dir().join(format!("tauten-persisted-test-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&tmp);
        std::fs::create_dir_all(&tmp).unwrap();

        let cfg = V2Config::default();
        let v1 = persisted::compute_persisted_lock(&make_crates(true), &cfg);
        assert!(
            v1.lock.shapes["strop::TapeSeed"]
                .covered_adts
                .contains_key("strop::NestedCfg")
        );
        assert!(
            v1.lock.shapes["strop::TapeSeed"]
                .unfollowed_external
                .contains(&"alloc::string::String".to_owned())
        );
        persisted::write_persisted_lock(&tmp.join("tauten-persisted.lock"), &v1.lock).unwrap();

        // Now drop a field from NestedCfg without touching TapeSeed!
        let report = analyze_workspace(&make_crates(false), &cfg, Some(&tmp));
        assert!(
            report
                .diagnostics
                .iter()
                .any(|d| d.rule == "TAU-P001" && d.message.contains("strop::NestedCfg")),
            "expected TAU-P001 naming strop::NestedCfg, got {:?}",
            report.diagnostics
        );
        let _ = std::fs::remove_dir_all(&tmp);
    }

    #[test]
    fn module_cycles_and_ratchet_shrink_only() {
        let mut a_fn = empty_item("kb::a::f", "kb::a");
        a_fn.calls.push(CallEdge {
            callee: "kb::b::g".into(),
            callee_key: Some(DefKey::synthetic("kb::b::g")),
            defining_path: None,
            callee_has_body: false,
            trait_key: None,
            callee_crate: "kb".into(),
            kind: CallKind::Direct,
            is_dyn_dispatch: false,
            is_unsafe: false,
            from_macro_expansion: false,
            span: SourceSpan::default(),
        });
        let mut b_fn = empty_item("kb::b::g", "kb::b");
        b_fn.calls.push(CallEdge {
            callee: "kb::a::f".into(),
            callee_key: Some(DefKey::synthetic("kb::a::f")),
            defining_path: None,
            callee_has_body: false,
            trait_key: None,
            callee_crate: "kb".into(),
            kind: CallKind::Direct,
            is_dyn_dispatch: false,
            is_unsafe: false,
            from_macro_expansion: false,
            span: SourceSpan::default(),
        });

        let crates = vec![CrateFacts {
            format_version: FORMAT_VERSION,
            crate_name: "kb".into(),
            crate_id: CrateId::synthetic("kb"),
            artifact: String::new(),
            root: String::new(),
            extern_roots: Default::default(),
            tauten_version: tauten_facts::TAUTEN_VERSION.into(),
            inputs: Vec::new(),
            is_variant: false,
            unit_kind: "lib".into(),
            rustc_version: "test".into(),
            modules: vec![],
            items: vec![a_fn, b_fn],
            adts: vec![],
            files: vec![],
        }];

        let tmp = std::env::temp_dir().join(format!("tauten-mod-test-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&tmp);
        std::fs::create_dir_all(&tmp).unwrap();

        let cfg: V2Config = toml::from_str(
            r#"
            [components.a]
            match = ["kb::a"]
            allowed_deps = ["b"]

            [components.b]
            match = ["kb::b"]
            allowed_deps = []

            [modules]
            ratchet_file = "ratchet.toml"
            "#,
        )
        .unwrap();

        // Ratchet recording the existing 1 violation passes cleanly.
        let mut r = modules::ModuleRatchet::default();
        r.violations.insert("kb::b -> kb::a".into(), 1);
        r.write_file(&tmp.join("ratchet.toml")).unwrap();
        let rep = analyze_workspace(&crates, &cfg, Some(&tmp));
        assert_eq!(rep.modules.crates[0].cycles.len(), 1);
        assert!(
            rep.ok,
            "ratchet exact match should pass: {:?}",
            rep.diagnostics
        );

        // Stale ratchet (recorded 2, actual 1) fails so progress is locked in.
        r.violations.insert("kb::b -> kb::a".into(), 2);
        r.write_file(&tmp.join("ratchet.toml")).unwrap();
        let rep2 = analyze_workspace(&crates, &cfg, Some(&tmp));
        assert!(
            rep2.diagnostics
                .iter()
                .any(|d| d.rule == "TAU-M002" && d.message.contains("stale"))
        );

        let _ = std::fs::remove_dir_all(&tmp);
    }

    #[test]
    fn startup_and_forged_mock_checks() {
        let mut bad_prod = empty_item("app::service::run", "app::service");
        bad_prod.calls.push(CallEdge {
            callee: "tauten::cap::testing::ManualClock::at".into(),
            callee_key: Some(DefKey::synthetic("tauten::cap::testing::ManualClock::at")),
            defining_path: None,
            callee_has_body: false,
            trait_key: None,
            callee_crate: "tauten".into(),
            kind: CallKind::Direct,
            is_dyn_dispatch: false,
            is_unsafe: false,
            from_macro_expansion: false,
            span: SourceSpan::default(),
        });
        bad_prod.calls.push(CallEdge {
            callee: "tauten::cap::WriteDir::open".into(),
            callee_key: Some(DefKey::synthetic("tauten::cap::WriteDir::open")),
            defining_path: None,
            callee_has_body: false,
            trait_key: None,
            callee_crate: "tauten".into(),
            kind: CallKind::Direct,
            is_dyn_dispatch: false,
            is_unsafe: false,
            from_macro_expansion: false,
            span: SourceSpan::default(),
        });

        let mut startup_fn = empty_item("app::main", "app");
        startup_fn.attrs.push("tauten::startup".into());
        startup_fn.calls.push(CallEdge {
            callee: "tauten::cap::WriteDir::open".into(),
            callee_key: Some(DefKey::synthetic("tauten::cap::WriteDir::open")),
            defining_path: None,
            callee_has_body: false,
            trait_key: None,
            callee_crate: "tauten".into(),
            kind: CallKind::Direct,
            is_dyn_dispatch: false,
            is_unsafe: false,
            from_macro_expansion: false,
            span: SourceSpan::default(),
        });

        let crates = vec![CrateFacts {
            format_version: FORMAT_VERSION,
            crate_name: "app".into(),
            crate_id: CrateId::synthetic("app"),
            artifact: String::new(),
            root: String::new(),
            extern_roots: Default::default(),
            tauten_version: tauten_facts::TAUTEN_VERSION.into(),
            inputs: Vec::new(),
            is_variant: false,
            unit_kind: "bin".into(),
            rustc_version: "test".into(),
            modules: vec![],
            items: vec![bad_prod, startup_fn],
            adts: vec![],
            files: vec![],
        }];

        let report = analyze_workspace(&crates, &V2Config::default(), None);
        assert!(
            report
                .diagnostics
                .iter()
                .any(|d| d.rule == "TAU-S051" && d.item == "app::service::run")
        );
        assert!(
            report
                .diagnostics
                .iter()
                .any(|d| d.rule == "TAU-S050" && d.item == "app::service::run")
        );
        assert!(!report.diagnostics.iter().any(|d| d.item == "app::main"));
    }

    #[test]
    fn dyn_trait_scoping_and_debug_coercions_do_not_taint_pure_upstream_crates() {
        // #226 / #234: downstream `app_io` coerces an effectful closure to `dyn FnMut`
        // and formats a `File`-holding struct via `dyn Debug`. Upstream pure crate
        // `pure_lib` calls generic `F: FnMut` (static dispatch) and `format!("{x:?}")`
        // (`dyn Debug`) — it must remain 100% pure!
        let mut pure_generic = empty_item("pure_lib::rank::ordered", "pure_lib::rank");
        pure_generic.calls.push(CallEdge {
            callee: "core::ops::function::FnMut::call_mut".into(),
            callee_key: Some(DefKey::synthetic("core::ops::function::FnMut::call_mut")),
            defining_path: None,
            callee_has_body: false,
            trait_key: None,
            callee_crate: "core".into(),
            kind: CallKind::TraitMethod,
            is_dyn_dispatch: false,
            is_unsafe: false,
            from_macro_expansion: false,
            span: SourceSpan::default(),
        });
        let mut pure_fmt = empty_item("pure_lib::fmt_msg", "pure_lib");
        pure_fmt.calls.push(CallEdge {
            callee: "core::fmt::Debug::fmt".into(),
            callee_key: Some(DefKey::synthetic("core::fmt::Debug::fmt")),
            defining_path: None,
            callee_has_body: false,
            trait_key: None,
            callee_crate: "core".into(),
            kind: CallKind::TraitMethod,
            is_dyn_dispatch: true,
            is_unsafe: false,
            from_macro_expansion: false,
            span: SourceSpan::default(),
        });

        let mut io_edge = empty_item("app_io::run", "app_io");
        io_edge.dyn_coercions.push(DynCoercionFact {
            source_ty: TypeRef {
                display: "{closure}".into(),
                defs: vec![DefRef::synthetic("app_io::run::{closure#0}")],
                ..TypeRef::default()
            },
            target_trait: DefRef::synthetic("core::ops::function::FnMut"),
            span: SourceSpan::default(),
        });
        io_edge.dyn_coercions.push(DynCoercionFact {
            source_ty: TypeRef {
                display: "std::fs::File".into(),
                defs: vec![DefRef::synthetic("std::fs::File")],
                ..TypeRef::default()
            },
            target_trait: DefRef::synthetic("core::fmt::Debug"),
            span: SourceSpan::default(),
        });
        let mut io_closure = empty_item("app_io::run::{closure#0}", "app_io");
        io_closure.kind = ItemKind::Closure;
        io_closure.calls.push(CallEdge {
            callee: "std::fs::read".into(),
            callee_key: Some(DefKey::synthetic("std::fs::read")),
            defining_path: None,
            callee_has_body: false,
            trait_key: None,
            callee_crate: "std".into(),
            kind: CallKind::Direct,
            is_dyn_dispatch: false,
            is_unsafe: false,
            from_macro_expansion: false,
            span: SourceSpan::default(),
        });

        let crates = vec![
            CrateFacts {
                format_version: FORMAT_VERSION,
                crate_name: "pure_lib".into(),
                crate_id: CrateId::synthetic("pure_lib"),
                artifact: String::new(),
                root: String::new(),
                extern_roots: Default::default(),
                tauten_version: tauten_facts::TAUTEN_VERSION.into(),
                inputs: Vec::new(),
                is_variant: false,
                unit_kind: "lib".into(),
                rustc_version: "test".into(),
                modules: vec![],
                items: vec![pure_generic, pure_fmt],
                adts: vec![],
                files: vec![],
            },
            CrateFacts {
                format_version: FORMAT_VERSION,
                crate_name: "app_io".into(),
                crate_id: CrateId::synthetic("app_io"),
                artifact: String::new(),
                root: String::new(),
                extern_roots: Default::default(),
                tauten_version: tauten_facts::TAUTEN_VERSION.into(),
                inputs: Vec::new(),
                is_variant: false,
                unit_kind: "lib".into(),
                rustc_version: "test".into(),
                modules: vec![],
                items: vec![io_edge, io_closure],
                adts: vec![],
                files: vec![],
            },
        ];

        let cfg: V2Config = toml::from_str(
            r#"
            [components.pure_lib]
            match = ["pure_lib", "pure_lib::**"]
            effects = []
            "#,
        )
        .unwrap();

        let report = analyze_workspace(&crates, &cfg, None);
        assert!(
            report.ok,
            "pure upstream crate must not be tainted by downstream dyn coercions: {:?}",
            report.diagnostics
        );
        assert!(
            report
                .effects
                .by_crate
                .get("pure_lib")
                .is_some_and(Vec::is_empty),
            "expected pure_lib effects=[], got {:?}",
            report.effects.by_crate.get("pure_lib")
        );
        assert!(
            report
                .effects
                .by_crate
                .get("app_io")
                .is_some_and(|e| e.iter().any(|x| x == "fs.read")),
            "app_io must still carry fs.read"
        );
    }

    #[test]
    fn modules_keyed_by_crate_avoid_cross_crate_name_collisions() {
        // #231: two unrelated crates defining identically named impl/item must not
        // fabricate phantom cross-crate TAU-M002 boundary violations.
        let mut a_entry = empty_item("crate_a::main", "crate_a");
        a_entry.calls.push(CallEdge {
            callee: "<Cli as clap::Parser>::parse".into(),
            callee_key: Some(DefKey::synthetic("<Cli as clap::Parser>::parse")),
            defining_path: None,
            callee_has_body: false,
            trait_key: None,
            callee_crate: "crate_a".into(),
            kind: CallKind::Direct,
            is_dyn_dispatch: false,
            is_unsafe: false,
            from_macro_expansion: false,
            span: SourceSpan::default(),
        });
        let a_impl = empty_item("<Cli as clap::Parser>::parse", "crate_a");
        let mut b_impl = empty_item("<Cli as clap::Parser>::parse", "crate_b");
        b_impl.def_key = DefKey::synthetic("crate_b::<Cli as clap::Parser>::parse");

        let crates = vec![
            CrateFacts {
                format_version: FORMAT_VERSION,
                crate_name: "crate_a".into(),
                crate_id: CrateId::synthetic("crate_a"),
                artifact: String::new(),
                root: String::new(),
                extern_roots: Default::default(),
                tauten_version: tauten_facts::TAUTEN_VERSION.into(),
                inputs: Vec::new(),
                is_variant: false,
                unit_kind: "bin".into(),
                rustc_version: "test".into(),
                modules: vec![],
                items: vec![a_entry, a_impl],
                adts: vec![],
                files: vec![],
            },
            CrateFacts {
                format_version: FORMAT_VERSION,
                crate_name: "crate_b".into(),
                crate_id: CrateId::synthetic("crate_b"),
                artifact: String::new(),
                root: String::new(),
                extern_roots: Default::default(),
                tauten_version: tauten_facts::TAUTEN_VERSION.into(),
                inputs: Vec::new(),
                is_variant: false,
                unit_kind: "bin".into(),
                rustc_version: "test".into(),
                modules: vec![],
                items: vec![b_impl],
                adts: vec![],
                files: vec![],
            },
        ];

        let cfg: V2Config = toml::from_str(
            r#"
            [components.crate_a]
            match = ["crate_a"]
            allowed_deps = []
            [components.crate_b]
            match = ["crate_b"]
            allowed_deps = []
            "#,
        )
        .unwrap();

        let report = analyze_workspace(&crates, &cfg, None);
        assert!(
            report.modules.boundary_violations.is_empty(),
            "unexpected phantom cross-crate boundary violation: {:?}",
            report.modules.boundary_violations
        );
    }

    #[test]
    fn selective_allowed_deps_leaves_omitted_components_unconstrained_unless_coverage_required() {
        // #239: `world` sets `allowed_deps = []`, `reducers` sets `allowed_deps = ["world"]`,
        // and unrelated `app` omits `allowed_deps` while calling both.
        let mut world_fn = empty_item("strop_engine::world::tick", "strop_engine::world");
        world_fn.calls.push(CallEdge {
            callee: "strop_engine::reducers::apply".into(),
            callee_key: Some(DefKey::synthetic("strop_engine::reducers::apply")),
            defining_path: None,
            callee_has_body: false,
            trait_key: None,
            callee_crate: "strop_engine".into(),
            kind: CallKind::Direct,
            is_dyn_dispatch: false,
            is_unsafe: false,
            from_macro_expansion: false,
            span: SourceSpan::default(),
        });
        let mut red_fn = empty_item("strop_engine::reducers::apply", "strop_engine::reducers");
        red_fn.calls.push(CallEdge {
            callee: "strop_engine::world::tick".into(),
            callee_key: Some(DefKey::synthetic("strop_engine::world::tick")),
            defining_path: None,
            callee_has_body: false,
            trait_key: None,
            callee_crate: "strop_engine".into(),
            kind: CallKind::Direct,
            is_dyn_dispatch: false,
            is_unsafe: false,
            from_macro_expansion: false,
            span: SourceSpan::default(),
        });
        let mut app_fn = empty_item("strop_app::main", "strop_app");
        app_fn.calls.push(CallEdge {
            callee: "strop_engine::world::tick".into(),
            callee_key: Some(DefKey::synthetic("strop_engine::world::tick")),
            defining_path: None,
            callee_has_body: false,
            trait_key: None,
            callee_crate: "strop_engine".into(),
            kind: CallKind::Direct,
            is_dyn_dispatch: false,
            is_unsafe: false,
            from_macro_expansion: false,
            span: SourceSpan::default(),
        });
        app_fn.calls.push(CallEdge {
            callee: "strop_engine::reducers::apply".into(),
            callee_key: Some(DefKey::synthetic("strop_engine::reducers::apply")),
            defining_path: None,
            callee_has_body: false,
            trait_key: None,
            callee_crate: "strop_engine".into(),
            kind: CallKind::Direct,
            is_dyn_dispatch: false,
            is_unsafe: false,
            from_macro_expansion: false,
            span: SourceSpan::default(),
        });
        let unclaimed_fn = empty_item("strop_engine::ui::draw", "strop_engine::ui");
        // Also make `reducers` call unclaimed `ui::draw` to verify locked components
        // cannot leak into unclaimed modules.
        red_fn.calls.push(CallEdge {
            callee: "strop_engine::ui::draw".into(),
            callee_key: Some(DefKey::synthetic("strop_engine::ui::draw")),
            defining_path: None,
            callee_has_body: false,
            trait_key: None,
            callee_crate: "strop_engine".into(),
            kind: CallKind::Direct,
            is_dyn_dispatch: false,
            is_unsafe: false,
            from_macro_expansion: false,
            span: SourceSpan::default(),
        });

        let crates = vec![
            CrateFacts {
                format_version: FORMAT_VERSION,
                crate_name: "strop_engine".into(),
                crate_id: CrateId::synthetic("strop_engine"),
                artifact: String::new(),
                root: String::new(),
                extern_roots: Default::default(),
                tauten_version: tauten_facts::TAUTEN_VERSION.into(),
                inputs: Vec::new(),
                is_variant: false,
                unit_kind: "lib".into(),
                rustc_version: "test".into(),
                modules: vec![],
                items: vec![world_fn, red_fn, unclaimed_fn],
                adts: vec![],
                files: vec![],
            },
            CrateFacts {
                format_version: FORMAT_VERSION,
                crate_name: "strop_app".into(),
                crate_id: CrateId::synthetic("strop_app"),
                artifact: String::new(),
                root: String::new(),
                extern_roots: Default::default(),
                tauten_version: tauten_facts::TAUTEN_VERSION.into(),
                inputs: Vec::new(),
                is_variant: false,
                unit_kind: "bin".into(),
                rustc_version: "test".into(),
                modules: vec![],
                items: vec![app_fn],
                adts: vec![],
                files: vec![],
            },
        ];

        let cfg: V2Config = toml::from_str(
            r#"
            [components.world]
            match = ["strop_engine::world"]
            effects = []
            allowed_deps = []

            [components.reducers]
            match = ["strop_engine::reducers"]
            effects = []
            allowed_deps = ["world"]

            [components.app]
            match = ["strop_app"]
            effects = ["fs.read"]
            "#,
        )
        .unwrap();

        let rep = analyze_workspace(&crates, &cfg, None);
        // `world -> reducers` MUST fail TAU-M002.
        assert!(
            rep.diagnostics
                .iter()
                .any(|d| d.rule == "TAU-M002" && d.item == "strop_engine::world"),
            "expected world -> reducers TAU-M002: {:?}",
            rep.diagnostics
        );
        // `reducers -> ui` (unclaimed) MUST fail TAU-M002 even though `ui` is unclaimed.
        assert!(
            rep.diagnostics.iter().any(|d| {
                d.rule == "TAU-M002"
                    && d.item == "strop_engine::reducers"
                    && d.message.contains("<unclaimed>")
            }),
            "expected reducers -> <unclaimed> TAU-M002: {:?}",
            rep.diagnostics
        );
        // `app` omitted `allowed_deps` -> MUST NOT fail TAU-M002.
        assert!(
            !rep.diagnostics
                .iter()
                .any(|d| d.rule == "TAU-M002" && d.item == "strop_app"),
            "app omitted allowed_deps and must remain unconstrained: {:?}",
            rep.diagnostics
        );

        // When `require_component_coverage = true`, `app`'s omitted `allowed_deps`
        // is enforced AND unclaimed `strop_engine::ui` emits TAU-M003.
        let mut strict_cfg = cfg;
        strict_cfg.modules.require_component_coverage = true;
        let strict_rep = analyze_workspace(&crates, &strict_cfg, None);
        assert!(
            strict_rep
                .diagnostics
                .iter()
                .any(|d| d.rule == "TAU-M002" && d.item == "strop_app"),
            "expected app TAU-M002 under require_component_coverage=true: {:?}",
            strict_rep.diagnostics
        );
        assert!(
            strict_rep
                .diagnostics
                .iter()
                .any(|d| d.rule == "TAU-M003" && d.item == "strop_engine::ui"),
            "expected TAU-M003 on unclaimed ui: {:?}",
            strict_rep.diagnostics
        );
    }

    #[test]
    fn pure_net_value_types_do_not_trigger_net_effect_or_strict_ambient() {
        let mut parser_fn = empty_item("app::net_cfg::parse_addr", "app::net_cfg");
        parser_fn.calls.push(CallEdge {
            callee: "core::net::ip_addr::Ipv4Addr::new".into(),
            callee_key: Some(DefKey::synthetic("core::net::ip_addr::Ipv4Addr::new")),
            defining_path: None,
            callee_has_body: false,
            trait_key: None,
            callee_crate: "core".into(),
            kind: CallKind::Direct,
            is_dyn_dispatch: false,
            is_unsafe: false,
            from_macro_expansion: false,
            span: SourceSpan::default(),
        });
        parser_fn.calls.push(CallEdge {
            callee: "std::net::SocketAddr::new".into(),
            callee_key: Some(DefKey::synthetic("std::net::SocketAddr::new")),
            defining_path: None,
            callee_has_body: false,
            trait_key: None,
            callee_crate: "std".into(),
            kind: CallKind::Direct,
            is_dyn_dispatch: false,
            is_unsafe: false,
            from_macro_expansion: false,
            span: SourceSpan::default(),
        });
        let crates = vec![CrateFacts {
            format_version: FORMAT_VERSION,
            crate_name: "app".into(),
            crate_id: CrateId::synthetic("app"),
            artifact: String::new(),
            root: String::new(),
            extern_roots: Default::default(),
            tauten_version: tauten_facts::TAUTEN_VERSION.into(),
            inputs: Vec::new(),
            is_variant: false,
            unit_kind: "lib".into(),
            rustc_version: "test".into(),
            modules: vec![],
            items: vec![parser_fn],
            adts: vec![],
            files: vec![],
        }];
        let cfg: V2Config = toml::from_str(
            r#"
            [components.net_cfg]
            match = ["app::net_cfg"]
            effects = []
            strict_ambient = true

            [startup]
            enabled = true
            "#,
        )
        .unwrap();
        let report = analyze_workspace(&crates, &cfg, None);
        assert!(
            report.ok,
            "pure IpAddr/SocketAddr must stay pure and pass strict_ambient: {:?}",
            report.diagnostics
        );
        assert!(report.effects.by_crate["app"].is_empty());
        assert!(report.startup.ambient_sites.is_empty());
    }

    #[test]
    fn tau_p002_flags_uncovered_serde_boundaries_respects_exempt_and_ratchet() {
        let mut io_fn = empty_item("app::io::save", "app::io");
        io_fn
            .serde_boundaries
            .push(tauten_facts::SerdeBoundaryFact {
                callee: "serde_json::to_string".into(),
                direction: tauten_facts::SerdeDirection::Serialize,
                defs: vec![
                    DefRef::synthetic("app::SchemaRoot"),
                    DefRef::synthetic("app::ChildCovered"),
                    DefRef::synthetic("app::UnmarkedWire"),
                    DefRef::synthetic("app::lsp::EphemeralMsg"),
                ],
                span: SourceSpan::default(),
            });
        let make_adt = |def_path: &str, attrs: Vec<String>, fields: Vec<FieldFacts>| AdtFacts {
            def_key: DefKey::synthetic(def_path),
            def_path: def_path.into(),
            module_path: def_path
                .rsplit_once("::")
                .map(|(m, _)| m)
                .unwrap_or("app")
                .into(),
            kind: AdtKind::Struct,
            span: SourceSpan::default(),
            is_test: false,
            is_macro_generated: false,
            has_drop_impl: false,
            attrs,
            variants: vec![VariantFacts {
                name: "S".into(),
                fields,
            }],
        };
        let crates = vec![CrateFacts {
            format_version: FORMAT_VERSION,
            crate_name: "app".into(),
            crate_id: CrateId::synthetic("app"),
            artifact: String::new(),
            root: String::new(),
            extern_roots: Default::default(),
            tauten_version: tauten_facts::TAUTEN_VERSION.into(),
            inputs: Vec::new(),
            is_variant: false,
            unit_kind: "lib".into(),
            rustc_version: "test".into(),
            modules: vec![],
            items: vec![io_fn],
            adts: vec![
                make_adt(
                    "app::SchemaRoot",
                    vec!["tauten::persisted".into()],
                    vec![FieldFacts {
                        name: "child".into(),
                        ty: TypeRef {
                            display: "ChildCovered".into(),
                            defs: vec![DefRef::synthetic("app::ChildCovered")],
                            ..TypeRef::default()
                        },
                    }],
                ),
                make_adt("app::ChildCovered", vec![], vec![]),
                make_adt("app::UnmarkedWire", vec![], vec![]),
                make_adt("app::lsp::EphemeralMsg", vec![], vec![]),
            ],
            files: vec![],
        }];

        let cfg: V2Config = toml::from_str(
            r#"
            [persisted]
            require_boundary_annotations = true
            exempt_types = ["app::lsp::**"]
            "#,
        )
        .unwrap();
        let report = analyze_workspace(&crates, &cfg, None);
        let p002: Vec<&Diagnostic> = report
            .diagnostics
            .iter()
            .filter(|d| d.rule == "TAU-P002")
            .collect();
        assert_eq!(p002.len(), 1, "expected exactly UnmarkedWire: {p002:?}");
        assert_eq!(p002[0].item, "app::UnmarkedWire");
        assert!(p002[0].help.is_some(), "TAU-P002 must include help hint");
    }

    #[test]
    fn advise_co_signals_reject_raii_drop_and_grid_vec_option_false_positives() {
        let mut finish_m = empty_item("app::Tx::finish", "app");
        finish_m.kind = ItemKind::Method;
        finish_m.inherent_self_adt = Some("app::Tx".into());
        finish_m.signature.param_types.push(TypeRef {
            display: "app::Tx".into(),
            ..TypeRef::default()
        });

        let mut raii_m = empty_item("app::Guard::is_active", "app");
        raii_m.kind = ItemKind::Method;
        raii_m.inherent_self_adt = Some("app::Guard".into());
        raii_m.signature.param_types.push(TypeRef {
            display: "&app::Guard".into(),
            ..TypeRef::default()
        });

        let mut arena_insert = empty_item("app::Arena::insert", "app");
        arena_insert.kind = ItemKind::Method;
        arena_insert.inherent_self_adt = Some("app::Arena".into());
        arena_insert.signature.param_types.push(TypeRef {
            display: "&mut app::Arena".into(),
            ..TypeRef::default()
        });
        let mut arena_remove = empty_item("app::Arena::remove", "app");
        arena_remove.kind = ItemKind::Method;
        arena_remove.inherent_self_adt = Some("app::Arena".into());
        arena_remove.signature.param_types.push(TypeRef {
            display: "&mut app::Arena".into(),
            ..TypeRef::default()
        });

        let adts = vec![
            AdtFacts {
                def_key: DefKey::synthetic("app::Tx"),
                def_path: "app::Tx".into(),
                module_path: "app".into(),
                kind: AdtKind::Struct,
                span: SourceSpan::default(),
                is_test: false,
                is_macro_generated: false,
                has_drop_impl: true,
                attrs: vec![],
                variants: vec![VariantFacts {
                    name: "Tx".into(),
                    fields: vec![],
                }],
            },
            AdtFacts {
                def_key: DefKey::synthetic("app::Guard"),
                def_path: "app::Guard".into(),
                module_path: "app".into(),
                kind: AdtKind::Struct,
                span: SourceSpan::default(),
                is_test: false,
                is_macro_generated: false,
                has_drop_impl: true,
                attrs: vec![],
                variants: vec![VariantFacts {
                    name: "Guard".into(),
                    fields: vec![],
                }],
            },
            AdtFacts {
                def_key: DefKey::synthetic("app::Arena"),
                def_path: "app::Arena".into(),
                module_path: "app".into(),
                kind: AdtKind::Struct,
                span: SourceSpan::default(),
                is_test: false,
                is_macro_generated: false,
                has_drop_impl: false,
                attrs: vec![],
                variants: vec![VariantFacts {
                    name: "Arena".into(),
                    fields: vec![
                        FieldFacts {
                            name: "slots".into(),
                            ty: TypeRef {
                                display: "Vec<Option<u64>>".into(),
                                ..TypeRef::default()
                            },
                        },
                        FieldFacts {
                            name: "free_list".into(),
                            ty: TypeRef {
                                display: "Vec<usize>".into(),
                                ..TypeRef::default()
                            },
                        },
                    ],
                }],
            },
            AdtFacts {
                def_key: DefKey::synthetic("app::ArenaSeed"),
                def_path: "app::ArenaSeed".into(),
                module_path: "app".into(),
                kind: AdtKind::Struct,
                span: SourceSpan::default(),
                is_test: false,
                is_macro_generated: false,
                has_drop_impl: false,
                attrs: vec![],
                variants: vec![VariantFacts {
                    name: "ArenaSeed".into(),
                    fields: vec![
                        FieldFacts {
                            name: "slots".into(),
                            ty: TypeRef {
                                display: "Vec<Option<u64>>".into(),
                                ..TypeRef::default()
                            },
                        },
                        FieldFacts {
                            name: "free_list".into(),
                            ty: TypeRef {
                                display: "Vec<usize>".into(),
                                ..TypeRef::default()
                            },
                        },
                    ],
                }],
            },
            AdtFacts {
                def_key: DefKey::synthetic("app::Grid"),
                def_path: "app::Grid".into(),
                module_path: "app".into(),
                kind: AdtKind::Struct,
                span: SourceSpan::default(),
                is_test: false,
                is_macro_generated: false,
                has_drop_impl: false,
                attrs: vec![],
                variants: vec![VariantFacts {
                    name: "Grid".into(),
                    fields: vec![FieldFacts {
                        name: "cells".into(),
                        ty: TypeRef {
                            display: "Vec<Option<u8>>".into(),
                            ..TypeRef::default()
                        },
                    }],
                }],
            },
        ];

        let crates = vec![CrateFacts {
            format_version: FORMAT_VERSION,
            crate_name: "app".into(),
            crate_id: CrateId::synthetic("app"),
            artifact: String::new(),
            root: String::new(),
            extern_roots: Default::default(),
            tauten_version: tauten_facts::TAUTEN_VERSION.into(),
            inputs: Vec::new(),
            is_variant: false,
            unit_kind: "lib".into(),
            rustc_version: "test".into(),
            modules: vec![],
            items: vec![finish_m, raii_m, arena_insert, arena_remove],
            adts,
            files: vec![],
        }];

        let cfg = V2Config::default();
        let analysis = analyze_workspace(&crates, &cfg, None);
        let adv = advise::analyze_advise(&crates, &cfg, &analysis, None);
        assert!(
            adv.items
                .iter()
                .any(|i| i.id == "ADV-MUST-FINISH" && i.target == "app::Tx")
        );
        assert!(
            !adv.items
                .iter()
                .any(|i| i.id == "ADV-MUST-FINISH" && i.target == "app::Guard"),
            "RAII guard must not trigger ADV-MUST-FINISH"
        );
        assert!(
            adv.items
                .iter()
                .any(|i| i.id == "ADV-POOL" && i.target == "app::Arena")
        );
        assert!(
            !adv.items
                .iter()
                .any(|i| i.id == "ADV-POOL" && i.target == "app::ArenaSeed"),
            "serialized ArenaSeed snapshot without slot ops must not trigger ADV-POOL (#254)"
        );
        assert!(
            !adv.items
                .iter()
                .any(|i| i.id == "ADV-POOL" && i.target == "app::Grid"),
            "2D grid Vec<Option<T>> must not trigger ADV-POOL"
        );
        let md = adv.render_markdown(10);
        assert!(md.contains("Phase 1 — Boundary & Policy Locks"));
        assert!(md.contains("ADV-MUST-FINISH"));
    }

    #[test]
    fn path_io_methods_and_open_handle_fs_ops_are_coherent() {
        let path_io_calls = [
            "std::path::Path::exists",
            "std::path::Path::try_exists",
            "std::path::Path::is_file",
            "std::path::Path::is_dir",
            "std::path::Path::is_symlink",
            "std::path::Path::metadata",
            "std::path::Path::symlink_metadata",
            "std::path::Path::read_dir",
            "std::path::Path::read_link",
            "std::path::Path::canonicalize",
        ];
        for callee in path_io_calls {
            assert_eq!(
                effects::classify_callee(callee, CallKind::Direct, false),
                effects::EFF_FS_READ,
                "{callee} must be fs.read (#249)"
            );
            assert!(
                startup::is_ambient_authority(callee),
                "{callee} must be ambient under strict_ambient (#249)"
            );
            assert!(startup::suggest_capability_for(callee).contains("ReadDir"));
        }

        // Pure lexical Path methods stay pure and non-ambient.
        for callee in [
            "std::path::Path::join",
            "std::path::Path::parent",
            "std::path::Path::file_name",
        ] {
            assert_eq!(effects::classify_callee(callee, CallKind::Direct, false), 0);
            assert!(!startup::is_ambient_authority(callee));
        }

        // Pure Metadata/FileType/Permissions/OpenOptions/DirBuilder/DirEntry accessors (#251).
        for callee in [
            "std::fs::Metadata::len",
            "std::fs::Metadata::is_file",
            "std::fs::Metadata::modified",
            "std::fs::FileType::is_dir",
            "std::fs::Permissions::readonly",
            "std::fs::FileTimes::new",
            "std::fs::DirEntry::path",
            "std::fs::DirEntry::file_name",
            "std::fs::OpenOptions::new",
            "std::fs::OpenOptions::read",
            "std::fs::OpenOptions::write",
            "std::fs::DirBuilder::new",
            "std::fs::DirBuilder::recursive",
            "std::fs::File::options",
            "tokio::fs::open_options::OpenOptions::read",
        ] {
            assert_eq!(
                effects::classify_callee(callee, CallKind::Direct, false),
                0,
                "{callee} must be pure (#251)"
            );
            assert!(
                !startup::is_ambient_authority(callee),
                "{callee} must not be ambient (#251)"
            );
        }

        // Open handle ops are NOT ambient (#251) but DO keep their I/O effects.
        for (callee, expected_eff) in [
            ("std::fs::File::metadata", effects::EFF_FS_READ),
            ("std::fs::File::try_clone", effects::EFF_FS_READ),
            ("std::fs::File::sync_all", effects::EFF_FS_WRITE),
            ("std::fs::File::sync_data", effects::EFF_FS_WRITE),
            ("std::fs::File::set_permissions", effects::EFF_FS_WRITE),
            ("std::fs::File::set_len", effects::EFF_FS_WRITE),
            ("tokio::fs::file::File::sync_all", effects::EFF_FS_WRITE),
            ("std::fs::DirEntry::metadata", effects::EFF_FS_READ),
        ] {
            assert_eq!(
                effects::classify_callee(callee, CallKind::Direct, false),
                expected_eff,
                "{callee} must retain effect"
            );
            assert!(
                !startup::is_ambient_authority(callee),
                "{callee} on open handle must not trigger strict_ambient (#251)"
            );
        }

        // Opening new files/dirs stays ambient!
        for callee in [
            "std::fs::File::open",
            "std::fs::File::create",
            "std::fs::File::create_new",
            "std::fs::OpenOptions::open",
            "std::fs::DirBuilder::create",
            "tokio::fs::file::File::open",
        ] {
            assert!(
                startup::is_ambient_authority(callee),
                "{callee} must stay ambient"
            );
        }

        // New capability minters (`WriteDir::open_existing`, `Subprocess::any`) are caught by TAU-S050.
        let mut bad_fn = empty_item("app::work::mint", "app::work");
        for callee in [
            "tauten::cap::WriteDir::open_existing",
            "tauten::cap::Subprocess::any",
        ] {
            bad_fn.calls.push(CallEdge {
                callee: callee.into(),
                callee_key: Some(DefKey::synthetic(callee)),
                defining_path: None,
                callee_has_body: false,
                trait_key: None,
                callee_crate: "tauten".into(),
                kind: CallKind::Direct,
                is_dyn_dispatch: false,
                is_unsafe: false,
                from_macro_expansion: false,
                span: SourceSpan::default(),
            });
        }
        let crates = vec![CrateFacts {
            format_version: FORMAT_VERSION,
            crate_name: "app".into(),
            crate_id: CrateId::synthetic("app"),
            artifact: String::new(),
            root: String::new(),
            extern_roots: Default::default(),
            tauten_version: tauten_facts::TAUTEN_VERSION.into(),
            inputs: Vec::new(),
            is_variant: false,
            unit_kind: "lib".into(),
            rustc_version: "test".into(),
            modules: vec![],
            items: vec![bad_fn],
            adts: vec![],
            files: vec![],
        }];
        let cfg: V2Config = toml::from_str("[startup]\nenabled = true\n").unwrap();
        let rep = analyze_workspace(&crates, &cfg, None);
        let s050: Vec<_> = rep
            .diagnostics
            .iter()
            .filter(|d| d.rule == "TAU-S050")
            .collect();
        assert_eq!(s050.len(), 2, "expected both new minters caught: {s050:?}");
    }

    #[test]
    fn advise_tightened_signals_and_audited_accepted_ledger() {
        let mut wire_fn = empty_item("app::io::load", "app::io");
        wire_fn
            .serde_boundaries
            .push(tauten_facts::SerdeBoundaryFact {
                callee: "serde_json::from_str".into(),
                direction: tauten_facts::SerdeDirection::Deserialize,
                defs: vec![
                    DefRef::synthetic("app::TraceRecord"),
                    DefRef::synthetic("app::WireFrame"),
                    DefRef::synthetic("app::NetConfig"),
                ],
                span: SourceSpan::default(),
            });

        let mut frame_mut = empty_item("app::WireFrame::bump", "app");
        frame_mut.kind = ItemKind::Method;
        frame_mut.inherent_self_adt = Some("app::WireFrame".into());
        frame_mut.signature.param_types.push(TypeRef {
            display: "&mut app::WireFrame".into(),
            ..TypeRef::default()
        });

        let mut state_mut = empty_item("app::DocState::edit", "app");
        state_mut.kind = ItemKind::Method;
        state_mut.inherent_self_adt = Some("app::DocState".into());
        state_mut.signature.param_types.push(TypeRef {
            display: "&mut app::DocState".into(),
            ..TypeRef::default()
        });

        // Pure contracted fn inside an `effects = []` component -> SHOULD fire ADV-PURE-LEAN.
        let mut contracted = empty_item("app::domain::clamp", "app::domain");
        contracted.attrs.push("tauten::ensures".into());

        // Plain pure fn inside an `effects = []` component -> must NOT fire ADV-PURE-LEAN (#250).
        let mut plain_pure = empty_item("app::domain::helper", "app::domain");
        plain_pure.body_metrics = Some(tauten_facts::BodyMetrics {
            sloc: 15,
            cognitive_complexity: 6,
            cyclomatic_complexity: 5,
            max_nesting: 2,
        });

        // Pure non-trivial fn in a zero-dep kernel (`allowed_deps = []`) -> must NOT fire (#250).
        let mut kernel_fn = empty_item("my_kernel::decide", "my_kernel");
        kernel_fn.attrs.push("tauten::ensures".into());

        // Non-trivial pure fn outside an `effects = []` component -> SHOULD fire ADV-PURE-LEAN.
        let mut mixed_pure = empty_item("app::io::parse_header", "app::io");
        mixed_pure.body_metrics = Some(tauten_facts::BodyMetrics {
            sloc: 20,
            cognitive_complexity: 5,
            cyclomatic_complexity: 4,
            max_nesting: 2,
        });

        let make_struct = |def_path: &str, fields: Vec<(&str, &str)>| AdtFacts {
            def_key: DefKey::synthetic(def_path),
            def_path: def_path.into(),
            module_path: "app".into(),
            kind: AdtKind::Struct,
            span: SourceSpan::default(),
            is_test: false,
            is_macro_generated: false,
            has_drop_impl: false,
            attrs: vec![],
            variants: vec![VariantFacts {
                name: "S".into(),
                fields: fields
                    .into_iter()
                    .map(|(n, t)| FieldFacts {
                        name: n.into(),
                        ty: TypeRef {
                            display: t.into(),
                            ..TypeRef::default()
                        },
                    })
                    .collect(),
            }],
        };

        let crates = vec![
            CrateFacts {
                format_version: FORMAT_VERSION,
                crate_name: "app".into(),
                crate_id: CrateId::synthetic("app"),
                artifact: String::new(),
                root: String::new(),
                extern_roots: Default::default(),
                tauten_version: tauten_facts::TAUTEN_VERSION.into(),
                inputs: Vec::new(),
                is_variant: false,
                unit_kind: "lib".into(),
                rustc_version: "test".into(),
                modules: vec![],
                items: vec![
                    wire_fn, frame_mut, state_mut, contracted, plain_pure, mixed_pure,
                ],
                adts: vec![
                    make_struct(
                        "app::TraceRecord",
                        vec![
                            ("captured_ms", "u64"),
                            ("scanned_bytes", "u64"),
                            ("schema_version", "u32"),
                        ],
                    ),
                    make_struct("app::WireFrame", vec![("seq", "u64"), ("version", "u32")]),
                    make_struct("app::NetConfig", vec![("port", "u16")]),
                    make_struct("app::DocState", vec![("revision", "u64")]),
                ],
                files: vec![],
            },
            CrateFacts {
                format_version: FORMAT_VERSION,
                crate_name: "my_kernel".into(),
                crate_id: CrateId::synthetic("my_kernel"),
                artifact: String::new(),
                root: String::new(),
                extern_roots: Default::default(),
                tauten_version: tauten_facts::TAUTEN_VERSION.into(),
                inputs: Vec::new(),
                is_variant: false,
                unit_kind: "lib".into(),
                rustc_version: "test".into(),
                modules: vec![],
                items: vec![kernel_fn],
                adts: vec![],
                files: vec![],
            },
        ];

        let cfg: V2Config = toml::from_str(
            r#"
            [components.domain]
            match = ["app::domain"]
            effects = []

            [components.io]
            match = ["app::io"]
            effects = ["fs.read"]

            [components.kernel]
            match = ["my_kernel"]
            effects = []
            allowed_deps = []

            [advise.accepted."app::DocState"]
            rule = "ADV-STAMPED"
            reason = "single-threaded sync state machine, never crosses .await"

            [advise.accepted."app::Ghost"]
            rule = "ADV-POOL"
            reason = "old waiver that no longer fires"
            "#,
        )
        .unwrap();

        let analysis = analyze_workspace(&crates, &cfg, None);
        let adv = advise::analyze_advise(&crates, &cfg, &analysis, None);

        // ADV-REFINED: skips TraceRecord (captured_ms/scanned_bytes/schema_version), flags NetConfig (port).
        assert!(
            !adv.items
                .iter()
                .any(|i| i.id == "ADV-REFINED" && i.target == "app::TraceRecord")
        );
        assert!(
            adv.items
                .iter()
                .any(|i| i.id == "ADV-REFINED" && i.target == "app::NetConfig")
        );
        // ADV-STAMPED: skips WireFrame (deser + seq/version); DocState was accepted via `[advise.accepted]`.
        assert!(
            !adv.items
                .iter()
                .any(|i| i.id == "ADV-STAMPED" && i.target == "app::WireFrame")
        );
        assert!(
            !adv.items
                .iter()
                .any(|i| i.id == "ADV-STAMPED" && i.target == "app::DocState")
        );
        assert_eq!(adv.accepted_count, 1);
        assert_eq!(adv.accepted_items[0].target, "app::DocState");
        assert_eq!(adv.stale_accepted.len(), 1);
        assert!(adv.stale_accepted[0].contains("app::Ghost"));

        // ADV-PURE-LEAN: flags contracted + mixed_pure, skips plain_pure (already effects=[]) & my_kernel (allowed_deps=[]).
        assert!(
            adv.items
                .iter()
                .any(|i| i.id == "ADV-PURE-LEAN" && i.target == "app::domain::clamp")
        );
        assert!(
            adv.items
                .iter()
                .any(|i| i.id == "ADV-PURE-LEAN" && i.target == "app::io::parse_header")
        );
        assert!(!adv.items.iter().any(|i| i.target == "app::domain::helper"));
        assert!(!adv.items.iter().any(|i| i.target == "my_kernel::decide"));
    }

    #[test]
    fn ratchet_check_shrink_rejects_growth_and_new_entries() {
        let mut prev = startup::StartupRatchet::default();
        prev.ambient.insert("app::a".into(), 3);
        prev.ambient.insert("app::b".into(), 2);

        // Pure shrink + removal -> clean.
        let mut shrunk = startup::StartupRatchet::default();
        shrunk.ambient.insert("app::a".into(), 1);
        assert!(shrunk.check_shrink_from(&prev).is_empty());

        // Growth + new entry -> both rejected!
        let mut regressed = startup::StartupRatchet::default();
        regressed.ambient.insert("app::a".into(), 4);
        regressed.ambient.insert("app::c".into(), 1);
        let errs = regressed.check_shrink_from(&prev);
        assert_eq!(errs.len(), 2, "expected 2 regressions: {errs:?}");
        assert!(
            errs.iter()
                .any(|e| e.contains("app::a") && e.contains("3 to 4"))
        );
        assert!(
            errs.iter()
                .any(|e| e.contains("app::c") && e.contains("new entry"))
        );
    }

    #[test]
    fn rustix_nix_std_os_trait_impl_extern_effects_and_advise_locks() {
        // 1. Trait-impl normalization + `std::os::*` + `rustix::*` + `nix::*` (`#256`).
        assert_eq!(
            effects::classify_callee(
                "<std::fs::File as std::os::unix::fs::FileExt>::read_at",
                CallKind::Direct,
                false
            ),
            effects::EFF_FS_READ
        );
        assert_eq!(
            effects::classify_callee(
                "<std::fs::File as std::os::unix::fs::FileExt>::write_at",
                CallKind::Direct,
                false
            ),
            effects::EFF_FS_WRITE
        );
        assert_eq!(
            effects::classify_callee(
                "<&std::fs::File as std::io::Write>::write_all",
                CallKind::Direct,
                false
            ),
            effects::EFF_FS_WRITE
        );
        assert_eq!(
            effects::classify_callee(
                "<std::fs::Metadata as std::os::unix::fs::MetadataExt>::ino",
                CallKind::Direct,
                false
            ),
            0,
            "MetadataExt::ino must remain pure (#251)"
        );
        assert_eq!(
            effects::classify_callee("rustix::fs::at::unlinkat", CallKind::Direct, false),
            effects::EFF_FS_WRITE
        );
        assert_eq!(
            effects::classify_callee("rustix::fs::fd::fsync", CallKind::Direct, false),
            effects::EFF_FS_WRITE
        );
        assert_eq!(
            effects::classify_callee("rustix::process::id::geteuid", CallKind::Direct, false),
            effects::EFF_ENV,
            "geteuid is read-only process identity -> env (#258.3)"
        );
        assert_eq!(
            effects::classify_callee("std::process::id", CallKind::Direct, false),
            effects::EFF_ENV
        );
        assert_eq!(
            effects::classify_callee("std::os::unix::process::parent_id", CallKind::Direct, false),
            effects::EFF_ENV
        );
        assert_eq!(
            effects::classify_callee("rustix::fs::OFlags::empty", CallKind::Direct, false),
            0,
            "rustix bitflags must remain pure"
        );
        assert_eq!(
            effects::classify_callee(
                "rustix::fs::constants::<impl rustix::fs::FileType>::is_file",
                CallKind::Direct,
                false
            ),
            0,
            "<impl rustix::fs::FileType>::is_file must remain pure (#258.2)"
        );
        assert_eq!(
            effects::classify_callee(
                "rustix::fs::xattr::_::<impl rustix::fs::XattrFlags>::empty",
                CallKind::Direct,
                false
            ),
            0,
            "<impl rustix::fs::XattrFlags>::empty must remain pure (#258)"
        );
        assert_eq!(
            effects::classify_callee("nix::unistd::geteuid", CallKind::Direct, false),
            effects::EFF_ENV
        );
        assert_eq!(
            effects::classify_callee("tauten::cap::ReadStream::open", CallKind::Direct, false),
            effects::EFF_FS_READ
        );
        assert_eq!(
            effects::classify_capability_adt("tauten::cap::ReadStream"),
            effects::EFF_FS_READ
        );

        // Ambient distinction (`#251`, `#253`, `#256`, `#258`):
        // Held-fd `*at` calls (`unlinkat`, `openat`, `renameat_with`) are NOT ambient by themselves;
        // `CWD`, `at_absolute_path`, non-`*at` `open`, and `geteuid` ARE ambient!
        assert!(!startup::is_ambient_authority("rustix::fs::at::unlinkat"));
        assert!(!startup::is_ambient_authority("rustix::fs::at::openat"));
        assert!(!startup::is_ambient_authority(
            "rustix::fs::at::renameat_with"
        ));
        assert!(!startup::is_ambient_authority(
            "rustix::fs::constants::<impl rustix::fs::FileType>::is_file"
        ));
        assert!(!startup::is_ambient_authority(
            "rustix::fs::xattr::_::<impl rustix::fs::XattrFlags>::empty"
        ));
        assert!(startup::is_ambient_authority("rustix::fs::CWD"));
        assert!(startup::is_ambient_authority(
            "rustix::fs::at_absolute_path"
        ));
        assert!(startup::is_ambient_authority("rustix::fs::open"));
        assert!(startup::is_ambient_authority(
            "rustix::process::id::geteuid"
        ));
        assert!(startup::is_ambient_authority("std::os::unix::fs::symlink"));
        assert!(!startup::is_ambient_authority("rustix::fs::fd::fsync"));
        assert!(!startup::is_ambient_authority(
            "<std::fs::File as std::os::unix::fs::FileExt>::read_at"
        ));
        assert!(!startup::is_ambient_authority(
            "<std::process::Command as std::os::unix::process::CommandExt>::exec"
        ));

        // 2. `[effects.extern]` with specific `= []` carve-out + ambient flag + `unmodeled_external_in_pure` + `TAU-E003`.
        let mut db_open = empty_item("app::pure_mod::open_db", "app::pure_mod");
        db_open.calls.push(CallEdge {
            callee: "rusqlite::Connection::open_in_memory".into(),
            callee_key: Some(DefKey::synthetic("rusqlite::Connection::open_in_memory")),
            defining_path: None,
            callee_has_body: false,
            trait_key: None,
            callee_crate: "rusqlite".into(),
            kind: CallKind::Direct,
            is_dyn_dispatch: false,
            is_unsafe: false,
            from_macro_expansion: false,
            span: SourceSpan::default(),
        });
        let mut db_pure_val = empty_item("app::pure_mod::parse_val", "app::pure_mod");
        db_pure_val.calls.push(CallEdge {
            callee: "rusqlite::types::ValueRef::as_str".into(),
            callee_key: Some(DefKey::synthetic("rusqlite::types::ValueRef::as_str")),
            defining_path: None,
            callee_has_body: false,
            trait_key: None,
            callee_crate: "rusqlite".into(),
            kind: CallKind::Direct,
            is_dyn_dispatch: false,
            is_unsafe: false,
            from_macro_expansion: false,
            span: SourceSpan::default(),
        });
        db_pure_val.calls.push(CallEdge {
            callee: "mystery_crate::compute".into(),
            callee_key: Some(DefKey::synthetic("mystery_crate::compute")),
            defining_path: None,
            callee_has_body: false,
            trait_key: None,
            callee_crate: "mystery_crate".into(),
            kind: CallKind::Direct,
            is_dyn_dispatch: false,
            is_unsafe: false,
            from_macro_expansion: false,
            span: SourceSpan::default(),
        });

        // 3. `ADV-PURE-LEAN` disqualifies interior mutability (`parking_lot::Mutex` / `lock_api::mutex::Mutex`)
        //    while keeping plain `&Arc<PureCfg>` eligible!
        let mut remember = empty_item("app::io_mod::Cooldowns::remember", "app::io_mod");
        remember.kind = ItemKind::Method;
        remember.body_metrics = Some(tauten_facts::BodyMetrics {
            sloc: 12,
            cognitive_complexity: 5,
            cyclomatic_complexity: 4,
            max_nesting: 2,
        });
        remember.signature.param_types.push(TypeRef {
            display: "&app::io_mod::Cooldowns".into(),
            defs: vec![DefRef::synthetic("app::io_mod::Cooldowns")],
            ..TypeRef::default()
        });
        remember.calls.push(CallEdge {
            callee: "lock_api::mutex::Mutex::try_lock_until".into(),
            callee_key: Some(DefKey::synthetic("lock_api::mutex::Mutex::try_lock_until")),
            defining_path: None,
            callee_has_body: false,
            trait_key: None,
            callee_crate: "lock_api".into(),
            kind: CallKind::Direct,
            is_dyn_dispatch: false,
            is_unsafe: false,
            from_macro_expansion: false,
            span: SourceSpan::default(),
        });

        let mut arc_pure = empty_item("app::io_mod::score_cfg", "app::io_mod");
        arc_pure.body_metrics = Some(tauten_facts::BodyMetrics {
            sloc: 12,
            cognitive_complexity: 5,
            cyclomatic_complexity: 4,
            max_nesting: 2,
        });
        arc_pure.signature.param_types.push(TypeRef {
            display: "&std::sync::Arc<app::io_mod::PureCfg>".into(),
            defs: vec![
                DefRef::synthetic("std::sync::Arc"),
                DefRef::synthetic("app::io_mod::PureCfg"),
            ],
            ..TypeRef::default()
        });

        let cooldowns_adt = AdtFacts {
            def_key: DefKey::synthetic("app::io_mod::Cooldowns"),
            def_path: "app::io_mod::Cooldowns".into(),
            module_path: "app::io_mod".into(),
            kind: AdtKind::Struct,
            span: SourceSpan::default(),
            is_test: false,
            is_macro_generated: false,
            has_drop_impl: false,
            attrs: vec![],
            variants: vec![VariantFacts {
                name: "Cooldowns".into(),
                fields: vec![FieldFacts {
                    name: "inner".into(),
                    ty: TypeRef {
                        display: "parking_lot::Mutex<u64>".into(),
                        defs: vec![
                            DefRef::synthetic("lock_api::mutex::Mutex"),
                            DefRef::synthetic("parking_lot::raw_mutex::RawMutex"),
                        ],
                        ..TypeRef::default()
                    },
                }],
            }],
        };

        let crates = vec![CrateFacts {
            format_version: FORMAT_VERSION,
            crate_name: "app".into(),
            crate_id: CrateId::synthetic("app"),
            artifact: String::new(),
            root: String::new(),
            extern_roots: Default::default(),
            tauten_version: tauten_facts::TAUTEN_VERSION.into(),
            inputs: Vec::new(),
            is_variant: false,
            unit_kind: "lib".into(),
            rustc_version: "test".into(),
            modules: vec![],
            items: vec![db_open, db_pure_val, remember, arc_pure],
            adts: vec![cooldowns_adt],
            files: vec![],
        }];

        let cfg: V2Config = toml::from_str(
            r#"
            [components.pure_mod]
            match = ["app::pure_mod"]
            effects = []
            strict_ambient = true

            [components.io_mod]
            match = ["app::io_mod"]
            effects = ["fs.read"]

            [startup]
            enabled = true

            [effects.extern]
            "rusqlite::**" = ["fs.read", "fs.write"]
            "rusqlite::types::**" = []
            "rusqlite::Connection::open*" = { effects = ["fs.read", "fs.write"], ambient = true, suggest = "open DB in #[tauten::startup]" }
            "#,
        )
        .unwrap();

        let rep = analyze_workspace(&crates, &cfg, None);
        // `open_db` caught by BOTH TAU-E001 and TAU-S050 with custom suggest hint.
        assert!(
            rep.diagnostics
                .iter()
                .any(|d| d.rule == "TAU-E001" && d.item == "app::pure_mod::open_db")
        );
        assert!(rep.diagnostics.iter().any(|d| {
            d.rule == "TAU-S050"
                && d.item == "app::pure_mod::open_db"
                && d.help
                    .as_deref()
                    .is_some_and(|h| h.contains("open DB in #[tauten::startup]"))
        }));
        // `parse_val` matched the more-specific `= []` carve-out -> NO TAU-E001!
        assert!(
            !rep.diagnostics
                .iter()
                .any(|d| d.rule == "TAU-E001" && d.item == "app::pure_mod::parse_val")
        );
        // `mystery_crate` appears in `unmodeled_external_in_pure["pure_mod"]`, NOT `rusqlite`.
        assert_eq!(
            rep.effects
                .unmodeled_external_in_pure
                .get("pure_mod")
                .map(Vec::as_slice),
            Some(&["mystery_crate".to_owned()][..])
        );

        // `ADV-PURE-LEAN`: skips `Cooldowns::remember`, keeps `score_cfg` (`&Arc<PureCfg>`).
        let adv = advise::analyze_advise(&crates, &cfg, &rep, None);
        assert!(
            !adv.items
                .iter()
                .any(|i| i.id == "ADV-PURE-LEAN" && i.target == "app::io_mod::Cooldowns::remember")
        );
        assert!(
            adv.items
                .iter()
                .any(|i| i.id == "ADV-PURE-LEAN" && i.target == "app::io_mod::score_cfg")
        );

        // Typo in `[effects.extern]` emits `TAU-E003` (never silently maps to pure).
        let bad_cfg: V2Config = toml::from_str(
            r#"
            [effects.extern]
            "foo::**" = ["fs.raed"]
            "#,
        )
        .unwrap();
        let bad_rep = analyze_workspace(&crates, &bad_cfg, None);
        assert!(
            bad_rep
                .diagnostics
                .iter()
                .any(|d| d.rule == "TAU-E003" && d.message.contains("fs.raed"))
        );
    }

    #[test]
    fn pure_cap_constructors_entropy_environment_and_identity_rules() {
        // 1. `#264`: pure constructors & accessors carry 0 effects; usage methods keep effects.
        for pure_cap in [
            "tauten::cap::Subprocess::any",
            "tauten::cap::Subprocess::allow",
            "tauten::cap::Subprocess::is_allowed",
            "tauten::cap::WallClock::system",
            "tauten::cap::MonotonicClock::system",
            "tauten::cap::HttpEndpoint::new",
            "tauten::cap::HttpEndpoint::origin",
            "tauten::cap::ReadDir::root",
            "tauten::cap::WriteDir::root",
            "tauten::cap::WriteDir::as_read_dir",
            "tauten::cap::StagedWrite::target",
            "tauten::cap::ReadStream::label",
            "tauten::cap::Entropy::system",
            "tauten::cap::Identity::system",
            "tauten::cap::Environment::var",
            "tauten::cap::Environment::var_str",
            "tauten::cap::Environment::iter",
        ] {
            assert_eq!(
                effects::classify_callee(pure_cap, CallKind::Direct, false),
                0,
                "{pure_cap} must be effect-free (#264/#260)"
            );
        }
        assert_eq!(
            effects::classify_callee("tauten::cap::Subprocess::command", CallKind::Direct, false),
            effects::EFF_PROCESS
        );
        assert_eq!(
            effects::classify_callee("tauten::cap::WallClock::now", CallKind::Direct, false),
            effects::EFF_CLOCK
        );
        assert_eq!(
            effects::classify_callee("tauten::cap::Entropy::fill", CallKind::Direct, false),
            effects::EFF_ENV
        );
        assert_eq!(
            effects::classify_callee(
                "tauten::cap::Environment::snapshot",
                CallKind::Direct,
                false
            ),
            effects::EFF_ENV
        );
        assert_eq!(
            effects::classify_callee(
                "tauten::cap::Identity::effective_uid",
                CallKind::Direct,
                false
            ),
            effects::EFF_ENV
        );
        assert_eq!(
            effects::classify_capability_adt("tauten::cap::Environment"),
            0,
            "immutable Environment snapshot must be capturable in pure closures (#260)"
        );
        assert_eq!(
            effects::classify_capability_adt("tauten::cap::Entropy"),
            effects::EFF_ENV
        );
        assert_eq!(
            effects::classify_capability_adt("tauten::cap::Identity"),
            effects::EFF_ENV
        );

        // 2. `#259`: ambient OS RNGs vs deterministic PRNGs & Error inspection.
        for ambient_rng in [
            "getrandom::fill",
            "rand::rng",
            "rand::thread_rng",
            "rand::random",
            "<rand::rngs::OsRng as rand_core::RngCore>::fill_bytes",
            "<rand::rngs::StdRng as rand_core::SeedableRng>::from_os_rng",
        ] {
            assert_eq!(
                effects::classify_callee(ambient_rng, CallKind::Direct, false),
                effects::EFF_ENV,
                "{ambient_rng} must carry EFF_ENV (#259)"
            );
            assert!(
                startup::is_ambient_authority(ambient_rng),
                "{ambient_rng} must be ambient (#259)"
            );
            assert!(startup::suggest_capability_for(ambient_rng).contains("Entropy"));
        }
        for pure_rng in [
            "getrandom::error::Error::raw_os_error",
            "rand::rngs::StdRng::seed_from_u64",
            "rand_chacha::ChaCha8Rng::from_seed",
        ] {
            assert_eq!(
                effects::classify_callee(pure_rng, CallKind::Direct, false),
                0,
                "{pure_rng} must stay pure (#259)"
            );
            assert!(!startup::is_ambient_authority(pure_rng));
        }

        // 3. End-to-end workspace check: `#[tauten::startup]` minting `Subprocess::any()` in an
        //    `effects = []` component passes TAU-E001, while minting outside startup fails TAU-S050,
        //    and prod test-fake constructors fail TAU-S051.
        let mut startup_fn = empty_item("app::main", "app");
        startup_fn.attrs.push("tauten::startup".into());
        startup_fn.calls.push(CallEdge {
            callee: "tauten::cap::Subprocess::any".into(),
            callee_key: Some(DefKey::synthetic("tauten::cap::Subprocess::any")),
            defining_path: None,
            callee_has_body: false,
            trait_key: None,
            callee_crate: "tauten".into(),
            kind: CallKind::Direct,
            is_dyn_dispatch: false,
            is_unsafe: false,
            from_macro_expansion: false,
            span: SourceSpan::default(),
        });
        startup_fn.calls.push(CallEdge {
            callee: "tauten::cap::Entropy::system".into(),
            callee_key: Some(DefKey::synthetic("tauten::cap::Entropy::system")),
            defining_path: None,
            callee_has_body: false,
            trait_key: None,
            callee_crate: "tauten".into(),
            kind: CallKind::Direct,
            is_dyn_dispatch: false,
            is_unsafe: false,
            from_macro_expansion: false,
            span: SourceSpan::default(),
        });

        let mut sneaky_mint = empty_item("app::worker::mint_bad", "app::worker");
        for callee in [
            "tauten::cap::Entropy::system",
            "tauten::cap::Environment::snapshot",
            "tauten::cap::Identity::system",
            "tauten::cap::Entropy::seeded",
            "tauten::cap::Environment::from_pairs",
            "tauten::cap::Identity::fake_unix",
        ] {
            sneaky_mint.calls.push(CallEdge {
                callee: callee.into(),
                callee_key: Some(DefKey::synthetic(callee)),
                defining_path: None,
                callee_has_body: false,
                trait_key: None,
                callee_crate: "tauten".into(),
                kind: CallKind::Direct,
                is_dyn_dispatch: false,
                is_unsafe: false,
                from_macro_expansion: false,
                span: SourceSpan::default(),
            });
        }

        let crates = vec![CrateFacts {
            format_version: FORMAT_VERSION,
            crate_name: "app".into(),
            crate_id: CrateId::synthetic("app"),
            artifact: String::new(),
            root: String::new(),
            extern_roots: Default::default(),
            tauten_version: tauten_facts::TAUTEN_VERSION.into(),
            inputs: Vec::new(),
            is_variant: false,
            unit_kind: "lib".into(),
            rustc_version: "test".into(),
            modules: vec![],
            items: vec![startup_fn, sneaky_mint],
            adts: vec![],
            files: vec![],
        }];
        let cfg: V2Config = toml::from_str(
            r#"
            [components.entry]
            match = ["app"]
            effects = []

            [components.worker]
            match = ["app::worker"]
            effects = ["env"]
            "#,
        )
        .unwrap();
        let rep = analyze_workspace(&crates, &cfg, None);
        assert!(
            !rep.diagnostics
                .iter()
                .any(|d| d.rule == "TAU-E001" && d.item == "app::main"),
            "minting Subprocess::any + Entropy::system in startup must not charge process/env: {:?}",
            rep.diagnostics
        );
        let s050_cnt = rep
            .diagnostics
            .iter()
            .filter(|d| d.rule == "TAU-S050" && d.item == "app::worker::mint_bad")
            .count();
        let s051_cnt = rep
            .diagnostics
            .iter()
            .filter(|d| d.rule == "TAU-S051" && d.item == "app::worker::mint_bad")
            .count();
        assert_eq!(
            s050_cnt, 3,
            "expected 3 TAU-S050 minters: {:?}",
            rep.diagnostics
        );
        assert_eq!(
            s051_cnt, 3,
            "expected 3 TAU-S051 test fakes: {:?}",
            rep.diagnostics
        );
    }

    #[test]
    fn external_deps_closed_list_and_global_deny_use_proved_kernel() {
        use crate::deps::{
            CargoMetadata, MetaDepKind, MetaDependency, MetaNodeDep, MetaPackage, MetaResolve,
            MetaResolveNode, MetaTarget, analyze_deps_with_metadata,
        };

        // Workspace has three members:
        // - `kernel` (external_deps = []): clean except it declares a build-dep `cc`
        //   and a dev-dep `proptest` (dev-deps are out of scope and allowed).
        // - `adapter` (external_deps = ["serde"]): depends on `serde`, renamed
        //   `alias -> regex`, and transitive `openssl-sys` via `reqwest`.
        // - `multi` (partitioned into `multi_pure` with external_deps = [] and
        //   `multi_io` with external_deps = ["toml"]): `multi_pure` calls `toml::from_str`.
        let metadata = CargoMetadata {
            workspace_root: Default::default(),
            workspace_members: vec![
                "kernel#0.1.0".into(),
                "adapter#0.1.0".into(),
                "multi#0.1.0".into(),
            ],
            packages: vec![
                MetaPackage {
                    id: "kernel#0.1.0".into(),
                    name: "kernel".into(),
                    manifest_path: "crates/kernel/Cargo.toml".into(),
                    dependencies: vec![
                        MetaDependency {
                            name: "cc".into(),
                            kind: Some("build".into()),
                            rename: None,
                            target: None,
                        },
                        MetaDependency {
                            name: "proptest".into(),
                            kind: Some("dev".into()),
                            rename: None,
                            target: None,
                        },
                    ],
                    targets: vec![MetaTarget {
                        name: "kernel".into(),
                        src_path: Default::default(),
                        required_features: vec![],
                        kind: vec!["lib".into()],
                    }],
                },
                MetaPackage {
                    id: "adapter#0.1.0".into(),
                    name: "adapter".into(),
                    manifest_path: "crates/adapter/Cargo.toml".into(),
                    dependencies: vec![
                        MetaDependency {
                            name: "kernel".into(),
                            kind: None,
                            rename: None,
                            target: None,
                        },
                        MetaDependency {
                            name: "serde".into(),
                            kind: None,
                            rename: None,
                            target: None,
                        },
                        MetaDependency {
                            name: "regex".into(),
                            kind: None,
                            rename: Some("re_alias".into()),
                            target: Some("cfg(unix)".into()),
                        },
                        MetaDependency {
                            name: "reqwest".into(),
                            kind: None,
                            rename: None,
                            target: None,
                        },
                    ],
                    targets: vec![MetaTarget {
                        name: "adapter".into(),
                        src_path: Default::default(),
                        required_features: vec![],
                        kind: vec!["lib".into()],
                    }],
                },
                MetaPackage {
                    id: "multi#0.1.0".into(),
                    name: "multi".into(),
                    manifest_path: "crates/multi/Cargo.toml".into(),
                    dependencies: vec![MetaDependency {
                        name: "toml".into(),
                        kind: None,
                        rename: None,
                        target: None,
                    }],
                    targets: vec![MetaTarget {
                        name: "multi".into(),
                        src_path: Default::default(),
                        required_features: vec![],
                        kind: vec!["lib".into()],
                    }],
                },
                MetaPackage {
                    id: "reqwest#0.12.0".into(),
                    name: "reqwest".into(),
                    manifest_path: "reqwest/Cargo.toml".into(),
                    dependencies: vec![],
                    targets: vec![MetaTarget {
                        name: "reqwest".into(),
                        src_path: Default::default(),
                        required_features: vec![],
                        kind: vec!["lib".into()],
                    }],
                },
                MetaPackage {
                    id: "openssl-sys#0.9.0".into(),
                    name: "openssl-sys".into(),
                    manifest_path: "openssl-sys/Cargo.toml".into(),
                    dependencies: vec![],
                    targets: vec![MetaTarget {
                        name: "openssl_sys".into(),
                        src_path: Default::default(),
                        required_features: vec![],
                        kind: vec!["lib".into()],
                    }],
                },
                MetaPackage {
                    id: "toml#0.8.0".into(),
                    name: "toml".into(),
                    manifest_path: "toml/Cargo.toml".into(),
                    dependencies: vec![],
                    targets: vec![MetaTarget {
                        name: "toml".into(),
                        src_path: Default::default(),
                        required_features: vec![],
                        kind: vec!["lib".into()],
                    }],
                },
            ],
            resolve: Some(MetaResolve {
                nodes: vec![
                    MetaResolveNode {
                        id: "kernel#0.1.0".into(),
                        deps: vec![],
                    },
                    MetaResolveNode {
                        id: "adapter#0.1.0".into(),
                        deps: vec![MetaNodeDep {
                            pkg: "reqwest#0.12.0".into(),
                            dep_kinds: vec![MetaDepKind { kind: None }],
                        }],
                    },
                    MetaResolveNode {
                        id: "reqwest#0.12.0".into(),
                        deps: vec![MetaNodeDep {
                            pkg: "openssl-sys#0.9.0".into(),
                            dep_kinds: vec![MetaDepKind { kind: None }],
                        }],
                    },
                    MetaResolveNode {
                        id: "multi#0.1.0".into(),
                        deps: vec![MetaNodeDep {
                            pkg: "toml#0.8.0".into(),
                            dep_kinds: vec![MetaDepKind { kind: None }],
                        }],
                    },
                ],
            }),
        };

        let mut pure_item = empty_item("multi::pure::parse", "multi::pure");
        pure_item.calls.push(CallEdge {
            callee: "toml::from_str".into(),
            callee_key: Some(DefKey::synthetic("toml::from_str")),
            defining_path: None,
            callee_has_body: false,
            trait_key: None,
            callee_crate: "toml".into(),
            kind: CallKind::Direct,
            is_dyn_dispatch: false,
            is_unsafe: false,
            from_macro_expansion: false,
            span: SourceSpan::default(),
        });
        let io_item = empty_item("multi::io::load", "multi::io");

        let crates = vec![
            CrateFacts {
                format_version: FORMAT_VERSION,
                crate_name: "kernel".into(),
                crate_id: CrateId::synthetic("kernel"),
                artifact: String::new(),
                root: String::new(),
                extern_roots: Default::default(),
                tauten_version: tauten_facts::TAUTEN_VERSION.into(),
                inputs: Vec::new(),
                is_variant: false,
                unit_kind: "lib".into(),
                rustc_version: "test".into(),
                modules: vec![],
                items: vec![empty_item("kernel::step", "kernel")],
                adts: vec![],
                files: vec![],
            },
            CrateFacts {
                format_version: FORMAT_VERSION,
                crate_name: "adapter".into(),
                crate_id: CrateId::synthetic("adapter"),
                artifact: String::new(),
                root: String::new(),
                extern_roots: Default::default(),
                tauten_version: tauten_facts::TAUTEN_VERSION.into(),
                inputs: Vec::new(),
                is_variant: false,
                unit_kind: "lib".into(),
                rustc_version: "test".into(),
                modules: vec![],
                items: vec![empty_item("adapter::run", "adapter")],
                adts: vec![],
                files: vec![],
            },
            CrateFacts {
                format_version: FORMAT_VERSION,
                crate_name: "multi".into(),
                crate_id: CrateId::synthetic("multi"),
                artifact: String::new(),
                root: String::new(),
                extern_roots: Default::default(),
                tauten_version: tauten_facts::TAUTEN_VERSION.into(),
                inputs: Vec::new(),
                is_variant: false,
                unit_kind: "lib".into(),
                rustc_version: "test".into(),
                modules: vec![],
                items: vec![pure_item, io_item],
                adts: vec![],
                files: vec![],
            },
        ];

        let cfg: V2Config = toml::from_str(
            r#"
            [dependencies_policy]
            deny = ["openssl-sys"]

            [components.kernel]
            match = ["kernel"]
            effects = []
            external_deps = []

            [components.adapter]
            match = ["adapter"]
            effects = ["net"]
            external_deps = ["serde", "reqwest"]

            [components.multi_pure]
            match = ["multi::pure"]
            effects = []
            external_deps = []

            [components.multi_io]
            match = ["multi::io"]
            effects = ["fs.read"]
            external_deps = ["toml"]
            "#,
        )
        .unwrap();

        let (report, diags) = analyze_deps_with_metadata(&crates, &cfg, Some(&metadata));
        assert!(report.active);
        assert_eq!(report.checked_packages, 3);

        // 1. kernel build-dep `cc` flagged as TAU-M004 (proptest dev-dep ignored!).
        assert!(
            diags.iter().any(|d| d.rule == "TAU-M004"
                && d.item == "kernel"
                && d.message.contains("`cc`")
                && d.message.contains("build-dependencies")
                && d.claim_basis == ClaimBasis::ProvedUnderAssumptions),
            "expected TAU-M004 for kernel build-dep cc: {diags:?}"
        );
        assert!(
            !diags.iter().any(|d| d.message.contains("proptest")),
            "dev-dependencies must not trigger TAU-M004: {diags:?}"
        );

        // 2. adapter renamed target dep `re_alias -> regex` caught by real package name `regex`!
        assert!(
            diags.iter().any(|d| d.rule == "TAU-M004"
                && d.item == "adapter"
                && d.message.contains("`regex`")
                && d.message.contains("re_alias")),
            "expected TAU-M004 for renamed package regex: {diags:?}"
        );
        // Workspace dep `kernel` and allowed `serde` must NOT trigger TAU-M004.
        assert!(
            !diags.iter().any(|d| d.rule == "TAU-M004"
                && d.item == "adapter"
                && d.message.contains("`serde`")),
            "allowed serde should pass: {diags:?}"
        );

        // 3. Transitive denied `openssl-sys` via `reqwest` caught as TAU-M005!
        assert!(
            diags.iter().any(|d| d.rule == "TAU-M005"
                && d.item == "adapter"
                && d.message.contains("transitively")
                && d.message.contains("openssl-sys")
                && d.detail
                    .as_deref()
                    .is_some_and(|s| s.contains("adapter -> reqwest -> openssl-sys"))
                && d.claim_basis == ClaimBasis::ProvedUnderAssumptions),
            "expected transitive TAU-M005 for openssl-sys: {diags:?}"
        );

        // 4. Intra-crate partitioned component `multi_pure` calling `toml` caught as TAU-M004!
        assert!(
            diags.iter().any(|d| d.rule == "TAU-M004"
                && d.item == "multi::pure::parse"
                && d.message.contains("`toml`")),
            "expected intra-crate MIR TAU-M004 for multi_pure -> toml: {diags:?}"
        );
    }

    #[test]
    fn descriptor_held_dir_fd_startup_minters_narrowing_and_capture_effects() {
        // #261: Root minters (`ReadDirFd::open`, `WriteDirFd::open_search`) are
        // startup-only (`TAU-S050`), while child narrowing (`open_dir`) and `*at`
        // ops on held capabilities are non-ambient (`fs.read` / `fs.write` only),
        // and capturing `WriteDirFd` in a pure component triggers `TAU-E001`.
        let mut startup_fn = empty_item("app::main", "app");
        startup_fn.attrs.push("tauten::startup".into());
        startup_fn.calls.push(CallEdge {
            callee: "tauten::dir_fd::ReadDirFd::open_search".into(),
            callee_key: Some(DefKey::synthetic("tauten::dir_fd::ReadDirFd::open_search")),
            defining_path: None,
            callee_has_body: false,
            trait_key: None,
            callee_crate: "tauten".into(),
            kind: CallKind::Direct,
            is_dyn_dispatch: false,
            is_unsafe: false,
            from_macro_expansion: false,
            span: SourceSpan::default(),
        });
        startup_fn.calls.push(CallEdge {
            callee: "tauten::dir_fd::WriteDirFd::open".into(),
            callee_key: Some(DefKey::synthetic("tauten::dir_fd::WriteDirFd::open")),
            defining_path: None,
            callee_has_body: false,
            trait_key: None,
            callee_crate: "tauten".into(),
            kind: CallKind::Direct,
            is_dyn_dispatch: false,
            is_unsafe: false,
            from_macro_expansion: false,
            span: SourceSpan::default(),
        });

        let mut worker_ok = empty_item("app::fs_worker::narrow_and_write", "app::fs_worker");
        for callee in [
            "tauten::dir_fd::EntryName::new",
            "tauten::dir_fd::WriteDirFd::as_read_dir",
            "tauten::dir_fd::ReadDirFd::open_dir",
            "tauten::dir_fd::WriteDirFd::create_file_new",
            "tauten::dir_fd::WriteDirFd::rename_to",
        ] {
            worker_ok.calls.push(CallEdge {
                callee: callee.into(),
                callee_key: Some(DefKey::synthetic(callee)),
                defining_path: None,
                callee_has_body: false,
                trait_key: None,
                callee_crate: "tauten".into(),
                kind: CallKind::Direct,
                is_dyn_dispatch: false,
                is_unsafe: false,
                from_macro_expansion: false,
                span: SourceSpan::default(),
            });
        }

        let mut worker_bad_mint = empty_item("app::fs_worker::mint_root_bad", "app::fs_worker");
        worker_bad_mint.calls.push(CallEdge {
            callee: "tauten::dir_fd::ReadDirFd::open".into(),
            callee_key: Some(DefKey::synthetic("tauten::dir_fd::ReadDirFd::open")),
            defining_path: None,
            callee_has_body: false,
            trait_key: None,
            callee_crate: "tauten".into(),
            kind: CallKind::Direct,
            is_dyn_dispatch: false,
            is_unsafe: false,
            from_macro_expansion: false,
            span: SourceSpan::default(),
        });

        let mut pure_capture = empty_item("app::pure::sneaky", "app::pure");
        pure_capture.captures.push(CaptureFact {
            parent_key: DefKey::synthetic("app::pure::sneaky"),
            parent_def_path: "app::pure::sneaky".into(),
            ty: TypeRef {
                display: "tauten::dir_fd::WriteDirFd".into(),
                defs: vec![DefRef::synthetic("tauten::dir_fd::WriteDirFd")],
                ..TypeRef::default()
            },
            capture_kind: CaptureKind::ByValue,
            span: SourceSpan::default(),
        });

        let crates = vec![CrateFacts {
            format_version: FORMAT_VERSION,
            crate_name: "app".into(),
            crate_id: CrateId::synthetic("app"),
            artifact: String::new(),
            root: String::new(),
            extern_roots: Default::default(),
            tauten_version: tauten_facts::TAUTEN_VERSION.into(),
            inputs: Vec::new(),
            is_variant: false,
            unit_kind: "lib".into(),
            rustc_version: "test".into(),
            modules: vec![],
            items: vec![startup_fn, worker_ok, worker_bad_mint, pure_capture],
            adts: vec![],
            files: vec![],
        }];

        let cfg: V2Config = toml::from_str(
            r#"
            [startup]
            enabled = true
            strict_ambient = true

            [components.entry]
            match = ["app"]
            effects = ["fs.read"]

            [components.fs_worker]
            match = ["app::fs_worker"]
            effects = ["fs.read", "fs.write"]

            [components.pure]
            match = ["app::pure"]
            effects = []
            "#,
        )
        .unwrap();

        let rep = analyze_workspace(&crates, &cfg, None);
        assert!(
            !rep.diagnostics.iter().any(|d| d.item == "app::main"),
            "startup minting WriteDirFd::open must pass under effects = [\"fs.read\"] (#271): {:?}",
            rep.diagnostics
        );
        assert!(
            !rep.diagnostics
                .iter()
                .any(|d| d.item == "app::fs_worker::narrow_and_write"),
            "child narrowing and *at ops on held DirFd must not trigger diagnostics: {:?}",
            rep.diagnostics
        );
        assert!(
            rep.diagnostics
                .iter()
                .any(|d| d.rule == "TAU-S050" && d.item == "app::fs_worker::mint_root_bad"),
            "ReadDirFd::open outside startup must trigger TAU-S050: {:?}",
            rep.diagnostics
        );
        assert!(
            rep.diagnostics
                .iter()
                .any(|d| d.rule == "TAU-E001" && d.item == "app::pure::sneaky"),
            "capturing WriteDirFd in pure component must trigger TAU-E001: {:?}",
            rep.diagnostics
        );
        assert_eq!(
            effects::classify_callee("tauten::dir_fd::WriteDirFd::open", CallKind::Direct, false),
            effects::EFF_FS_READ
        );
        assert_eq!(
            effects::classify_callee(
                "tauten::dir_fd::WriteDirFd::open_search",
                CallKind::Direct,
                false
            ),
            effects::EFF_FS_READ
        );
        assert_eq!(
            effects::classify_callee(
                "tauten::dir_fd::WriteDirFd::open_file_following",
                CallKind::Direct,
                false
            ),
            effects::EFF_FS_READ
        );
        assert_eq!(
            effects::classify_callee(
                "tauten::dir_fd::WriteDirFd::resolve",
                CallKind::Direct,
                false
            ),
            effects::EFF_FS_READ
        );
        assert_eq!(
            effects::classify_callee(
                "tauten::dir_fd::WriteDirFd::create_dir_all",
                CallKind::Direct,
                false
            ),
            effects::EFF_FS_WRITE
        );
        assert_eq!(
            effects::classify_callee("tauten::dir_fd::EntryName::new", CallKind::Direct, false),
            0
        );
        assert_eq!(
            effects::classify_callee(
                "tauten::dir_fd::WriteDirFd::as_read_dir",
                CallKind::Direct,
                false
            ),
            0
        );
        assert_eq!(
            effects::classify_callee("tauten::dir_fd::ReadDirFd::lstat", CallKind::Direct, false),
            effects::EFF_FS_READ
        );
        assert_eq!(
            effects::classify_callee(
                "tauten::dir_fd::WriteDirFd::rename_exchange_to",
                CallKind::Direct,
                false
            ),
            effects::EFF_FS_WRITE
        );
    }
}
