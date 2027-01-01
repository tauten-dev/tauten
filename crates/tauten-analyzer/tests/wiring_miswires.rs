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
use tauten_analyzer_kernel::{
    DepRule, Edge, RatchetVerdict, budget_clean, dep_allowed, propagate, ratchet_check, ratchet_ok,
    violations,
};
use tauten_facts::{
    CallEdge, CallKind, CaptureFact, CaptureKind, CrateFacts, CrateId, DefKey, DefRef,
    FORMAT_VERSION, ItemFacts, ItemKind, SignatureFacts, SourceSpan, TypeRef,
};

fn item(def_path: &str, module_path: &str) -> ItemFacts {
    ItemFacts {
        def_key: DefKey::synthetic(def_path),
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
        index_sites: Vec::new(),
        captures: vec![],
        dyn_coercions: vec![],
        unsafe_sites: vec![],
        drops: vec![],
        await_live_types: vec![],
        serde_boundaries: vec![],
    }
}

fn fixture_with_transitive_leak() -> (Vec<CrateFacts>, V2Config) {
    let mut caller = item("app::domain::entry", "app::domain");
    caller.calls.push(CallEdge {
        callee: "app::domain::helper".into(),
        callee_key: Some(DefKey::synthetic("app::domain::helper")),
        defining_path: None,
        callee_has_body: false,
        trait_key: None,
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
        parent_key: DefKey::synthetic("app::domain::entry"),
        parent_def_path: "app::domain::entry".into(),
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

#[test]
fn ratchet_check_wiring_catches_dead_zero_entries_and_growth() {
    // Kernel decision: dead `= 0` baseline is always StaleBaseline, growth is Regressed.
    assert_eq!(ratchet_check(0, 0, Some(0)), RatchetVerdict::StaleBaseline);
    assert!(!ratchet_ok(ratchet_check(0, 0, Some(0))));
    assert_eq!(ratchet_check(2, 0, Some(1)), RatchetVerdict::Regressed);
    assert!(!ratchet_ok(ratchet_check(2, 0, Some(1))));
    assert!(ratchet_ok(ratchet_check(1, 0, Some(1))));

    // Real shell (`startup`): ambient call inside strict_ambient component with dead `= 0` ratchet
    // or growth must be caught through the proved kernel.
    let mut svc = item("app::svc::read_it", "app::svc");
    svc.calls.push(CallEdge {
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
        items: vec![svc],
        adts: vec![],
        files: vec![],
    }];

    let tmp = std::env::temp_dir().join(format!("tauten-ratchet-miswire-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).unwrap();
    std::fs::write(
        tmp.join("startup-ratchet.toml"),
        "[ambient]\n\"app::svc::read_it\" = 1\n\"app::svc::dead\" = 0\n",
    )
    .unwrap();

    let cfg: V2Config = toml::from_str(
        r#"
        [components.svc]
        match = ["app::svc"]
        effects = ["fs.read"]
        strict_ambient = true

        [startup]
        enabled = true
        ratchet_file = "startup-ratchet.toml"
        "#,
    )
    .unwrap();

    let report = analyze_workspace(&crates, &cfg, Some(&tmp));
    assert!(!report.ok);
    assert!(
        report.diagnostics.iter().any(|d| d.rule == "TAU-S050"
            && d.item == "app::svc::dead"
            && d.message.contains("stale")),
        "expected dead `= 0` startup ratchet entry to be flagged stale, got: {:?}",
        report.diagnostics
    );
    assert!(
        !report
            .diagnostics
            .iter()
            .any(|d| d.rule == "TAU-S050" && d.item == "app::svc::read_it"),
        "exact matched ratchet entry must pass"
    );
    let _ = std::fs::remove_dir_all(&tmp);
}
