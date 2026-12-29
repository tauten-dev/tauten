//! Planted-miswire audit tests (`#133`): verifies that shell-to-kernel wiring
//! bugs are caught immediately even while `tauten-analyzer-kernel` itself
//! remains 100% unchanged and proved.
//!
//! Covers four miswire classes + one clean control:
//! 1. Dropped input (omitting a closure-capture edge from propagation).
//! 2. Swapped `(from, to)` edge arguments (inverting effect propagation).
//! 3. Ignored kernel verdict (`budget_clean` / `dep_allowed` violation dropped).
//! 4. Clean control (valid architecture passes with zero diagnostics).

use tauten_analyzer::analyze_workspace;
use tauten_analyzer::config::V2Config;
use tauten_analyzer_kernel::{DepRule, Edge, budget_clean, dep_allowed, propagate, violations};
use tauten_facts::{
    CallEdge, CallKind, CaptureFact, CaptureKind, CrateFacts, FORMAT_VERSION, ItemFacts, ItemKind,
    SignatureFacts, SourceSpan, TypeRef,
};

fn item(def_path: &str, module_path: &str) -> ItemFacts {
    ItemFacts {
        def_path: def_path.into(),
        module_path: module_path.into(),
        kind: ItemKind::Fn,
        span: SourceSpan::default(),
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
    }
}

fn fixture_with_transitive_leak() -> (Vec<CrateFacts>, V2Config) {
    let mut caller = item("app::domain::entry", "app::domain");
    caller.calls.push(CallEdge {
        callee: "app::domain::helper".into(),
        callee_crate: "app".into(),
        kind: CallKind::Direct,
        is_dyn_dispatch: false,
        is_unsafe: false,
        from_macro_expansion: false,
        span: SourceSpan::default(),
    });

    let mut helper = item("app::domain::helper", "app::domain");
    helper.kind = ItemKind::Closure;
    helper.captures.push(CaptureFact {
        parent_def_path: "app::domain::entry".into(),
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
        items: vec![caller, helper],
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
    (crates, cfg)
}

#[test]
fn real_shell_catches_leak_while_planted_miswires_demonstrate_detection_boundary() {
    let (crates, cfg) = fixture_with_transitive_leak();

    // Real shell: catches the leak via Lean-proved `propagate` + `violations`.
    let real_report = analyze_workspace(&crates, &cfg, None);
    assert!(!real_report.ok);
    assert!(!real_report.effects.budget_clean);
    assert!(
        real_report
            .diagnostics
            .iter()
            .any(|d| d.rule == "TAU-E001" && d.item == "app::domain::entry")
    );

    // Planted miswire 1 (dropped capture/call edge): would miss `entry` if edges=[]!
    // Demonstrates why `real_report` asserting `entry` is flagged catches dropped edges.
    let direct = [0u32, 0b10u32]; // 0 = entry (pure), 1 = helper (fs.write)
    let miswired_dropped = propagate(&direct, &[]);
    assert_eq!(miswired_dropped[0], 0, "dropped edge misses caller");
    let real_prop = propagate(&direct, &[Edge { from: 0, to: 1 }]);
    assert_eq!(real_prop[0], 0b10, "wired edge propagates to caller");

    // Planted miswire 2 (swapped Edge { from, to }): propagates backwards into callee instead of caller!
    let miswired_swapped = propagate(&direct, &[Edge { from: 1, to: 0 }]);
    assert_eq!(miswired_swapped[0], 0, "swapped edge misses caller");
    assert_ne!(miswired_swapped, real_prop);

    // Planted miswire 3 (ignored verdict / inverted dep_allowed): real kernel flags violations.
    let viol = violations(&real_prop, &[0u32, 0u32]);
    assert!(!budget_clean(&viol));
    assert!(!dep_allowed(
        1,
        0,
        &[DepRule {
            from_comp: 0,
            to_comp: 1
        }]
    ));
}

#[test]
fn clean_control_passes_with_zero_diagnostics() {
    let pure_fn = item("app::domain::pure_calc", "app::domain");
    let crates = vec![CrateFacts {
        format_version: FORMAT_VERSION,
        crate_name: "app".into(),
        unit_kind: "lib".into(),
        rustc_version: "test".into(),
        items: vec![pure_fn],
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
    assert!(report.ok);
    assert!(report.effects.budget_clean);
    assert!(report.diagnostics.is_empty());
}
