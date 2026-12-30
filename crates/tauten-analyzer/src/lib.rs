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
pub mod effects;
pub mod modules;
pub mod persisted;
pub mod protocol;
pub mod startup;
pub mod structure;

use std::path::Path;

use serde::{Deserialize, Serialize};
use tauten_facts::{CrateFacts, SourceSpan};

use crate::config::V2Config;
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
    pub persisted: PersistedReport,
    pub structure: StructureReport,
}

/// Run the full tauten v2 analysis suite over extracted workspace facts.
pub fn analyze_workspace(
    crates: &[CrateFacts],
    config: &V2Config,
    repo_root: Option<&Path>,
) -> AnalysisReport {
    let mut diagnostics = Vec::new();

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

    let (structure_report, struct_diags) = structure::analyze_structure(crates, config, repo_root);
    diagnostics.extend(struct_diags);

    diagnostics.sort_by(|a, b| {
        a.rule
            .cmp(&b.rule)
            .then_with(|| a.span.cmp(&b.span))
            .then_with(|| a.item.cmp(&b.item))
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
        persisted: persisted_report,
        structure: structure_report,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use tauten_facts::{
        AdtFacts, AdtKind, AwaitLiveFact, CallEdge, CallKind, CaptureFact, CaptureKind, DropFact,
        DynCoercionFact, FORMAT_VERSION, FieldFacts, ItemFacts, ItemKind, SignatureFacts, TypeRef,
        VariantFacts,
    };

    fn empty_item(def_path: &str, module_path: &str) -> ItemFacts {
        ItemFacts {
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
                adt_paths: vec!["app::domain::compute::{closure#0}".into()],
                ..TypeRef::default()
            },
            target_trait: "core::ops::function::Fn".into(),
            span: SourceSpan::default(),
        });

        let mut closure = empty_item("app::domain::compute::{closure#0}", "app::domain");
        closure.kind = ItemKind::Closure;
        closure.captures.push(CaptureFact {
            parent_def_path: "app::domain::compute".into(),
            ty: TypeRef {
                display: "tauten::cap::WriteDir".into(),
                adt_paths: vec!["tauten::cap::WriteDir".into()],
                ..TypeRef::default()
            },
            capture_kind: CaptureKind::ByValue,
            span: SourceSpan::default(),
        });

        let crates = vec![CrateFacts {
            format_version: FORMAT_VERSION,
            crate_name: "app".into(),
            unit_kind: "lib".into(),
            rustc_version: "test".into(),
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
                adt_paths: vec!["app::Tx".into()],
                ..TypeRef::default()
            },
            local_name: Some("tx".into()),
            is_unwind: false,
            span: SourceSpan::default(),
        });
        fn_item.drops.push(DropFact {
            ty: TypeRef {
                display: "tokio::task::JoinHandle<()>".into(),
                adt_paths: vec!["tokio::task::JoinHandle".into()],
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
                adt_paths: vec!["std::sync::poison::mutex::MutexGuard".into()],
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
            unit_kind: "lib".into(),
            rustc_version: "test".into(),
            items: vec![fn_item, async_item, ffi_item],
            adts: vec![AdtFacts {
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
                        adt_paths: vec!["alloc::string::String".into()],
                        ..TypeRef::default()
                    },
                });
            }
            vec![CrateFacts {
                format_version: FORMAT_VERSION,
                crate_name: "strop".into(),
                unit_kind: "lib".into(),
                rustc_version: "test".into(),
                items: vec![],
                adts: vec![
                    AdtFacts {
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
                                    adt_paths: vec!["strop::NestedCfg".into()],
                                    ..TypeRef::default()
                                },
                            }],
                        }],
                    },
                    AdtFacts {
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
            unit_kind: "lib".into(),
            rustc_version: "test".into(),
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
            callee_crate: "tauten".into(),
            kind: CallKind::Direct,
            is_dyn_dispatch: false,
            is_unsafe: false,
            from_macro_expansion: false,
            span: SourceSpan::default(),
        });
        bad_prod.calls.push(CallEdge {
            callee: "tauten::cap::WriteDir::open".into(),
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
            unit_kind: "bin".into(),
            rustc_version: "test".into(),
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
                adt_paths: vec!["app_io::run::{closure#0}".into()],
                ..TypeRef::default()
            },
            target_trait: "core::ops::function::FnMut".into(),
            span: SourceSpan::default(),
        });
        io_edge.dyn_coercions.push(DynCoercionFact {
            source_ty: TypeRef {
                display: "std::fs::File".into(),
                adt_paths: vec!["std::fs::File".into()],
                ..TypeRef::default()
            },
            target_trait: "core::fmt::Debug".into(),
            span: SourceSpan::default(),
        });
        let mut io_closure = empty_item("app_io::run::{closure#0}", "app_io");
        io_closure.kind = ItemKind::Closure;
        io_closure.calls.push(CallEdge {
            callee: "std::fs::read".into(),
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
                unit_kind: "lib".into(),
                rustc_version: "test".into(),
                items: vec![pure_generic, pure_fmt],
                adts: vec![],
                files: vec![],
            },
            CrateFacts {
                format_version: FORMAT_VERSION,
                crate_name: "app_io".into(),
                unit_kind: "lib".into(),
                rustc_version: "test".into(),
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
            callee_crate: "crate_a".into(),
            kind: CallKind::Direct,
            is_dyn_dispatch: false,
            is_unsafe: false,
            from_macro_expansion: false,
            span: SourceSpan::default(),
        });
        let a_impl = empty_item("<Cli as clap::Parser>::parse", "crate_a");
        let b_impl = empty_item("<Cli as clap::Parser>::parse", "crate_b");

        let crates = vec![
            CrateFacts {
                format_version: FORMAT_VERSION,
                crate_name: "crate_a".into(),
                unit_kind: "bin".into(),
                rustc_version: "test".into(),
                items: vec![a_entry, a_impl],
                adts: vec![],
                files: vec![],
            },
            CrateFacts {
                format_version: FORMAT_VERSION,
                crate_name: "crate_b".into(),
                unit_kind: "bin".into(),
                rustc_version: "test".into(),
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
            callee_crate: "strop_engine".into(),
            kind: CallKind::Direct,
            is_dyn_dispatch: false,
            is_unsafe: false,
            from_macro_expansion: false,
            span: SourceSpan::default(),
        });
        app_fn.calls.push(CallEdge {
            callee: "strop_engine::reducers::apply".into(),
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
                unit_kind: "lib".into(),
                rustc_version: "test".into(),
                items: vec![world_fn, red_fn, unclaimed_fn],
                adts: vec![],
                files: vec![],
            },
            CrateFacts {
                format_version: FORMAT_VERSION,
                crate_name: "strop_app".into(),
                unit_kind: "bin".into(),
                rustc_version: "test".into(),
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
            callee_crate: "core".into(),
            kind: CallKind::Direct,
            is_dyn_dispatch: false,
            is_unsafe: false,
            from_macro_expansion: false,
            span: SourceSpan::default(),
        });
        parser_fn.calls.push(CallEdge {
            callee: "std::net::SocketAddr::new".into(),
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
            unit_kind: "lib".into(),
            rustc_version: "test".into(),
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
        io_fn.serde_boundaries.push(tauten_facts::SerdeBoundaryFact {
            callee: "serde_json::to_string".into(),
            direction: tauten_facts::SerdeDirection::Serialize,
            adt_paths: vec![
                "app::SchemaRoot".into(),
                "app::ChildCovered".into(),
                "app::UnmarkedWire".into(),
                "app::lsp::EphemeralMsg".into(),
            ],
            span: SourceSpan::default(),
        });
        let make_adt = |def_path: &str, attrs: Vec<String>, fields: Vec<FieldFacts>| AdtFacts {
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
            unit_kind: "lib".into(),
            rustc_version: "test".into(),
            items: vec![io_fn],
            adts: vec![
                make_adt(
                    "app::SchemaRoot",
                    vec!["tauten::persisted".into()],
                    vec![FieldFacts {
                        name: "child".into(),
                        ty: TypeRef {
                            display: "ChildCovered".into(),
                            adt_paths: vec!["app::ChildCovered".into()],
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

        let adts = vec![
            AdtFacts {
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
            unit_kind: "lib".into(),
            rustc_version: "test".into(),
            items: vec![finish_m, raii_m],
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
                .any(|i| i.id == "ADV-POOL" && i.target == "app::Grid"),
            "2D grid Vec<Option<T>> must not trigger ADV-POOL"
        );
        let md = adv.render_markdown(10);
        assert!(md.contains("Phase 1 — Boundary & Policy Locks"));
        assert!(md.contains("ADV-MUST-FINISH"));
    }
}
