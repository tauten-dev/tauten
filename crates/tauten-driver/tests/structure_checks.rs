//! End-to-end tests for compiler-native HIR/MIR structural health & complexity
//! checks (`#240`: `TAU-C001..C004`, `TAU-U004`, `cargo tauten structure`).

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use tauten_analyzer::analyze_workspace;
use tauten_analyzer::config::V2Config;
use tauten_facts::load_dir;

fn scratch_dir(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("tauten-structure-{name}-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(dir.join("src")).expect("mkdir");
    dir
}

fn run_tauten(args: &[&str], dir: &Path) -> std::process::Output {
    let cargo_tauten = env!("CARGO_BIN_EXE_cargo-tauten");
    let tauten_driver = env!("CARGO_BIN_EXE_tauten-driver");
    Command::new(cargo_tauten)
        .arg("tauten")
        .args(args)
        .arg("--manifest-path")
        .arg(dir.join("Cargo.toml"))
        .arg("--target-dir")
        .arg(dir.join("target-v2"))
        .env("TAUTEN_DRIVER_BIN", tauten_driver)
        .output()
        .expect("spawn cargo-tauten")
}

#[test]
fn end_to_end_hir_complexity_split_adts_macro_panics_and_ratchet() {
    let dir = scratch_dir("e2e");
    let workspace_tauten = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .join("tauten");

    fs::write(
        dir.join("Cargo.toml"),
        format!(
            r#"[package]
name = "struct_fixture"
version = "0.1.0"
edition = "2024"

[dependencies]
tauten = {{ path = "{}" }}
"#,
            workspace_tauten.display()
        ),
    )
    .unwrap();

    fs::write(
        dir.join("src/extra_impl.rs"),
        r#"
use crate::SplitGod;

impl SplitGod {
    pub fn m3(&self) -> u32 { self.a + 3 }
    pub fn m4(&self) -> u32 { self.a + 4 }
}
"#,
    )
    .unwrap();

    fs::write(
        dir.join("src/data_table.rs"),
        r#"
pub const TABLE: &[(&str, u32)] = &[
    ("a", 1), ("b", 2), ("c", 3), ("d", 4), ("e", 5),
    ("f", 6), ("g", 7), ("h", 8), ("i", 9), ("j", 10),
    ("k", 11), ("l", 12), ("m", 13), ("n", 14), ("o", 15),
    ("p", 16), ("q", 17), ("r", 18), ("s", 19), ("t", 20),
];
"#,
    )
    .unwrap();

    fs::write(
        dir.join("src/lib.rs"),
        r#"
pub mod extra_impl;
pub mod data_table;

macro_rules! internal_macro_unwrap {
    ($v:expr) => {{
        let opt = Some($v);
        if opt.is_some() {
            opt.unwrap()
        } else {
            panic!("internal macro panic")
        }
    }};
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Dispatch {
    A, B, C, D, E, F, G, H, I, J, K, L,
}

/// Flat 12-arm match: Sonar cognitive complexity = 1, max_nesting = 1.
pub fn flat_match(d: Dispatch) -> u32 {
    match d {
        Dispatch::A => 1,
        Dispatch::B => 2,
        Dispatch::C => 3,
        Dispatch::D => 4,
        Dispatch::E => 5,
        Dispatch::F => 6,
        Dispatch::G => 7,
        Dispatch::H => 8,
        Dispatch::I => 9,
        Dispatch::J => 10,
        Dispatch::K => 11,
        Dispatch::L => 12,
    }
}

/// Match with one guard: cognitive = 1 (match) + 1 (guard) = 2, max_nesting = 1.
pub fn match_with_guard(x: u32) -> u32 {
    match x {
        v if v > 10 => v,
        _ => 0,
    }
}

/// `?` and `.await` contribute +0 complexity and +0 nesting; async fn wrapper adds +0 nesting.
pub async fn question_and_await(x: Result<u32, &'static str>) -> Result<u32, &'static str> {
    let a = x?;
    let b = helper_async(a).await?;
    Ok(b)
}

async fn helper_async(v: u32) -> Result<u32, &'static str> {
    Ok(v + 1)
}

/// Sonar if / else if / else: +1 (if) + 1 (else if) + 1 (else) = 3, max_nesting = 1.
pub fn if_else_if_else(x: i32) -> i32 {
    if x < 0 {
        -1
    } else if x == 0 {
        0
    } else {
        1
    }
}

/// Boolean operator transitions:
/// `a && b && c` => +1; `a && b || c` => +2.
pub fn bool_same_op(a: bool, b: bool, c: bool) -> bool {
    a && b && c
}

pub fn bool_mixed_op(a: bool, b: bool, c: bool) -> bool {
    a && b || c
}

/// Loops: `for` (+1, nest 1) -> `while` (+1+1=2, nest 2) -> `if` (+1+2=3, nest 3) => cog 6, nest 3.
pub fn nested_loops(xs: &[u32]) -> u32 {
    let mut total = 0;
    for &x in xs {
        let mut n = x;
        while n > 0 {
            if n % 2 == 0 {
                total += n;
            }
            n -= 1;
        }
    }
    total
}

/// Anti-gaming inline closure rollup:
/// outer `if` (+1, nest 0->1) -> closure (+0, nest 1->2) -> inner `if` (+1+2=3, nest 3) => cog 4, nest 3.
pub fn closure_rollup(xs: &[u32], flag: bool) -> Vec<u32> {
    if flag {
        xs.iter()
            .map(|&x| {
                if x > 10 {
                    x * 2
                } else {
                    x
                }
            })
            .collect()
    } else {
        Vec::new()
    }
}

/// Trivial closure with no branches adds +0 complexity and +0 nesting.
pub fn trivial_closure(xs: &[u32]) -> Vec<u32> {
    xs.iter().map(|&x| x + 1).collect()
}

/// Split-invariant ADT: 2 inherent methods here + 2 in `src/extra_impl.rs` = 4 inherent methods
/// (trait impl methods do NOT count).
#[derive(Clone, Debug)]
pub struct SplitGod {
    pub a: u32,
    pub b: u32,
    pub c: u32,
    pub d: u32,
}

impl SplitGod {
    pub fn m1(&self) -> u32 { self.a + 1 }
    pub fn m2(&self) -> u32 { self.a + 2 }
}

impl Default for SplitGod {
    fn default() -> Self {
        Self { a: 0, b: 0, c: 0, d: 0 }
    }
}

/// Macro-internal `.unwrap()` and `panic!` must NOT trigger TAU-U004.
pub fn macro_internal_safe(x: u32) -> u32 {
    internal_macro_unwrap!(x)
}

/// User-written `.unwrap()` and `panic!()` MUST trigger TAU-U004.
pub fn user_unwrap_and_panic(opt: Option<u32>, boom: bool) -> u32 {
    if boom {
        panic!("explicit user panic");
    }
    opt.unwrap()
}

/// User-written `.expect()` is flagged unless `allow_expect = true`.
pub fn user_expect_only(opt: Option<u32>) -> u32 {
    opt.expect("must exist")
}

/// `#[tauten::startup]` is exempted from TAU-U004.
#[tauten::startup]
pub fn boot_entry(opt: Option<u32>) -> u32 {
    opt.unwrap()
}

/// `const` items cannot panic at runtime and are exempted from TAU-U004.
pub const COMPILE_TIME_VAL: u32 = Some(42).unwrap();

/// `let ... else`: +1 flat cognitive, post-guard code stays at nesting 0!
pub fn flat_let_else(opt: Option<u32>, flag: bool) -> u32 {
    let Some(x) = opt else {
        return 0;
    };
    if flag {
        x + 1
    } else {
        x
    }
}

/// Labeled `break 'outer`: outer for(+1, n=0->1) + inner for(+1+1=2, n=1->2) + if(+1+2=3, n=2->3) + break 'outer(+1) = 7, nest 3.
pub fn labeled_break(xs: &[u32]) -> u32 {
    let mut found = 0;
    'outer: for &x in xs {
        for &y in xs {
            if x + y == 10 {
                found = x;
                break 'outer;
            }
        }
    }
    found
}

/// `async fn` with `.unwrap()` and `unreachable!()` MUST trigger TAU-U004.
pub async fn async_user_panic(opt: Option<u32>) -> u32 {
    if opt.is_none() {
        unreachable!("unexpected none");
    }
    opt.unwrap()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn big_inline_test_module_excluded_from_prod_sloc() {
        assert_eq!(flat_match(Dispatch::A), 1);
        assert_eq!(if_else_if_else(0), 0);
        assert_eq!(bool_same_op(true, true, true), true);
        assert_eq!(bool_mixed_op(true, false, true), true);
        assert_eq!(nested_loops(&[2, 3]), 6);
        assert_eq!(macro_internal_safe(5), 5);
        assert_eq!(SplitGod::default().m1(), 1);
    }
}
"#,
    )
    .unwrap();

    // 1. Extract facts using `cargo tauten extract`.
    let out = run_tauten(&["extract"], &dir);
    assert!(
        out.status.success(),
        "extract failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let facts_dir = dir.join("target-v2/facts");
    let crates = load_dir(&facts_dir).expect("load v2 facts");
    let cf = crates
        .iter()
        .find(|c| c.crate_name == "struct_fixture")
        .expect("struct_fixture facts");
    assert_eq!(cf.format_version, tauten_facts::FORMAT_VERSION);

    let metrics_of = |name: &str| {
        cf.items
            .iter()
            .find(|i| i.def_path == name)
            .unwrap_or_else(|| panic!("missing item {name}"))
            .body_metrics
            .unwrap_or_else(|| panic!("missing body_metrics on {name}"))
    };

    // Flat 12-arm match => cognitive 1, max_nesting 1.
    let fm = metrics_of("struct_fixture::flat_match");
    assert_eq!(fm.cognitive_complexity, 1, "flat_match: {fm:?}");
    assert_eq!(fm.max_nesting, 1, "flat_match: {fm:?}");

    // Match with guard => cognitive 2, max_nesting 1.
    let mg = metrics_of("struct_fixture::match_with_guard");
    assert_eq!(mg.cognitive_complexity, 2, "match_with_guard: {mg:?}");
    assert_eq!(mg.max_nesting, 1, "match_with_guard: {mg:?}");

    // `?` + `.await` + `async fn` => cognitive 0, max_nesting 0.
    let qa = metrics_of("struct_fixture::question_and_await");
    assert_eq!(qa.cognitive_complexity, 0, "question_and_await: {qa:?}");
    assert_eq!(qa.max_nesting, 0, "question_and_await: {qa:?}");

    // `if / else if / else` => cognitive 3, max_nesting 1.
    let ie = metrics_of("struct_fixture::if_else_if_else");
    assert_eq!(ie.cognitive_complexity, 3, "if_else_if_else: {ie:?}");
    assert_eq!(ie.max_nesting, 1, "if_else_if_else: {ie:?}");

    // Boolean operator transitions.
    let bs = metrics_of("struct_fixture::bool_same_op");
    assert_eq!(bs.cognitive_complexity, 1, "bool_same_op: {bs:?}");
    let bm = metrics_of("struct_fixture::bool_mixed_op");
    assert_eq!(bm.cognitive_complexity, 2, "bool_mixed_op: {bm:?}");

    // Nested loops: for(+1) -> while(+2) -> if(+3) = 6, max_nesting = 3.
    let nl = metrics_of("struct_fixture::nested_loops");
    assert_eq!(nl.cognitive_complexity, 6, "nested_loops: {nl:?}");
    assert_eq!(nl.max_nesting, 3, "nested_loops: {nl:?}");

    // Inline closure rollup:
    // outer if(+1, n=0->1) + closure(n=1->2) + inner if(+1+2=3, n=3) + inner else(+1) + outer else(+1) = 6, max_nesting = 3.
    let cr = metrics_of("struct_fixture::closure_rollup");
    assert_eq!(cr.cognitive_complexity, 6, "closure_rollup: {cr:?}");
    assert_eq!(cr.max_nesting, 3, "closure_rollup: {cr:?}");

    // Trivial closure: 0 complexity, 0 nesting.
    let tc = metrics_of("struct_fixture::trivial_closure");
    assert_eq!(tc.cognitive_complexity, 0, "trivial_closure: {tc:?}");
    assert_eq!(tc.max_nesting, 0, "trivial_closure: {tc:?}");

    // Macro-internal `if` adds +0 complexity and +0 nesting.
    let mi = metrics_of("struct_fixture::macro_internal_safe");
    assert_eq!(mi.cognitive_complexity, 0, "macro_internal_safe: {mi:?}");
    assert_eq!(mi.max_nesting, 0, "macro_internal_safe: {mi:?}");

    // `let ... else` (+1) followed by top-level `if` (+1) + `else` (+1) = 3, max_nesting = 1!
    let fle = metrics_of("struct_fixture::flat_let_else");
    assert_eq!(fle.cognitive_complexity, 3, "flat_let_else: {fle:?}");
    assert_eq!(fle.max_nesting, 1, "flat_let_else: {fle:?}");

    // Labeled `break 'outer`: for(+1) + for(+2) + if(+3) + break 'outer(+1) = 7, max_nesting = 3.
    let lb = metrics_of("struct_fixture::labeled_break");
    assert_eq!(lb.cognitive_complexity, 7, "labeled_break: {lb:?}");
    assert_eq!(lb.max_nesting, 3, "labeled_break: {lb:?}");

    // FileFacts separates prod_sloc and test_sloc cleanly even without `--test`.
    let lib_file = cf
        .files
        .iter()
        .find(|f| f.file.ends_with("src/lib.rs"))
        .expect("lib.rs FileFacts");
    assert!(
        lib_file.prod_sloc > 0 && lib_file.test_sloc >= 10,
        "{lib_file:?}"
    );

    // 2. Run analyzer with tight `[structure]` budgets to verify TAU-C001..C004 & TAU-U004.
    let cfg_text = r#"
[structure]
max_cognitive_complexity = 4
max_nesting_depth = 2
max_file_prod_sloc = 5
max_struct_fields = 3
max_enum_variants = 10
max_inherent_methods = 3
deny_panics = true
ratchet_file = "tauten-structure-ratchet.toml"
"#;
    fs::write(dir.join("tauten.v2.toml"), cfg_text).unwrap();
    let cfg: V2Config = toml::from_str(cfg_text).unwrap();
    let rep = analyze_workspace(&crates, &cfg, Some(&dir));

    // Split-invariant inherent methods: SplitGod has 4 across lib.rs + extra_impl.rs (Default::default excluded!).
    let split_adt = rep
        .structure
        .adts
        .iter()
        .find(|a| a.def_path == "struct_fixture::SplitGod")
        .expect("SplitGod hotspot");
    assert_eq!(split_adt.inherent_methods, 4, "{split_adt:?}");
    assert_eq!(split_adt.fields, 4, "{split_adt:?}");

    // TAU-C001 fires on nested_loops & closure_rollup (cog=6 > 4), NOT flat_match (cog=1).
    assert!(
        rep.diagnostics
            .iter()
            .any(|d| d.rule == "TAU-C001" && d.item == "struct_fixture::closure_rollup")
    );
    assert!(
        !rep.diagnostics
            .iter()
            .any(|d| d.rule == "TAU-C001" && d.item == "struct_fixture::flat_match")
    );

    // TAU-C002 fires on closure_rollup & nested_loops (nesting=3 > 2), NOT if_else_if_else (nesting=1).
    assert!(
        rep.diagnostics
            .iter()
            .any(|d| d.rule == "TAU-C002" && d.item == "struct_fixture::closure_rollup")
    );
    assert!(
        !rep.diagnostics
            .iter()
            .any(|d| d.rule == "TAU-C002" && d.item == "struct_fixture::if_else_if_else")
    );

    // TAU-C003 fires on src/lib.rs, NOT on declarative src/data_table.rs (total_cognitive = 0 <= 10).
    assert!(
        rep.diagnostics
            .iter()
            .any(|d| d.rule == "TAU-C003" && d.item.ends_with("src/lib.rs"))
    );
    assert!(
        !rep.diagnostics
            .iter()
            .any(|d| d.rule == "TAU-C003" && d.item.ends_with("src/data_table.rs"))
    );

    // TAU-C004 fires on SplitGod (fields & inherent_methods) and Dispatch (variants=12 > 10).
    assert!(rep.diagnostics.iter().any(|d| {
        d.rule == "TAU-C004"
            && d.item == "struct_fixture::SplitGod"
            && d.message.contains("4 inherent methods")
    }));
    assert!(rep.diagnostics.iter().any(|d| {
        d.rule == "TAU-C004"
            && d.item == "struct_fixture::Dispatch"
            && d.message.contains("12 variants")
    }));

    // TAU-U004 fires on user_unwrap_and_panic (2 sites: panic! + unwrap) and user_expect_only,
    // NOT on macro_internal_safe, boot_entry (#[tauten::startup]), or COMPILE_TIME_VAL (const).
    let expect_item = cf
        .items
        .iter()
        .find(|i| i.def_path == "struct_fixture::user_expect_only")
        .expect("user_expect_only");
    let unwrap_item = cf
        .items
        .iter()
        .find(|i| i.def_path == "struct_fixture::user_unwrap_and_panic")
        .expect("user_unwrap_and_panic");
    assert!(
        rep.diagnostics
            .iter()
            .any(|d| d.rule == "TAU-U004" && d.item == "struct_fixture::user_unwrap_and_panic"),
        "missing TAU-U004 on user_unwrap_and_panic; calls={:?}",
        unwrap_item.calls
    );
    let unwrap_panic_count = rep
        .structure
        .panic_sites
        .iter()
        .filter(|s| s.item == "struct_fixture::user_unwrap_and_panic")
        .count();
    assert_eq!(
        unwrap_panic_count, 2,
        "expected both panic! and .unwrap() to be caught; calls={:?}",
        unwrap_item.calls
    );
    assert!(
        rep.diagnostics
            .iter()
            .any(|d| d.rule == "TAU-U004" && d.item == "struct_fixture::user_expect_only"),
        "missing TAU-U004 on user_expect_only; calls={:?}",
        expect_item.calls
    );
    assert!(
        rep.diagnostics
            .iter()
            .any(|d| d.rule == "TAU-U004" && d.item.contains("async_user_panic")),
        "missing TAU-U004 on async_user_panic: {:?}",
        rep.diagnostics
    );
    assert!(
        !rep.diagnostics
            .iter()
            .any(|d| d.rule == "TAU-U004" && d.item == "struct_fixture::macro_internal_safe")
    );
    assert!(
        !rep.diagnostics
            .iter()
            .any(|d| d.rule == "TAU-U004" && d.item == "struct_fixture::boot_entry")
    );
    assert!(
        !rep.diagnostics
            .iter()
            .any(|d| d.rule == "TAU-U004" && d.item == "struct_fixture::COMPILE_TIME_VAL")
    );

    // With `allow_expect = true`, `user_expect_only` passes while `user_unwrap_and_panic` still fails.
    let mut expect_ok_cfg = cfg.clone();
    expect_ok_cfg.structure.allow_expect = true;
    let rep_exp = analyze_workspace(&crates, &expect_ok_cfg, Some(&dir));
    assert!(
        !rep_exp
            .diagnostics
            .iter()
            .any(|d| d.rule == "TAU-U004" && d.item == "struct_fixture::user_expect_only")
    );
    assert!(
        rep_exp
            .diagnostics
            .iter()
            .any(|d| d.rule == "TAU-U004" && d.item == "struct_fixture::user_unwrap_and_panic")
    );

    // 3. `cargo tauten structure --no-extract --write-ratchet` writes a valid shrink-only ratchet,
    //    and subsequent `cargo tauten check --no-extract` and `cargo tauten structure --no-extract --top 5` pass!
    let wr = run_tauten(&["structure", "--no-extract", "--write-ratchet"], &dir);
    assert!(
        wr.status.success(),
        "structure --write-ratchet failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&wr.stdout),
        String::from_utf8_lossy(&wr.stderr)
    );
    assert!(dir.join("tauten-structure-ratchet.toml").is_file());

    let check_ok = run_tauten(&["check", "--no-extract"], &dir);
    assert!(
        check_ok.status.success(),
        "check after --write-ratchet must pass:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&check_ok.stdout),
        String::from_utf8_lossy(&check_ok.stderr)
    );

    let report_out = run_tauten(&["structure", "--no-extract", "--top", "5"], &dir);
    assert!(report_out.status.success());
    let stdout = String::from_utf8_lossy(&report_out.stdout);
    assert!(stdout.contains("Hotspot files"), "{stdout}");
    assert!(stdout.contains("Hotspot functions"), "{stdout}");
    assert!(stdout.contains("High-surface ADTs"), "{stdout}");

    // 4. Stale ratchet entry (inflating a recorded number) MUST fail check so progress locks in.
    let mut stale = tauten_analyzer::config::StructureRatchet::load_file(
        &dir.join("tauten-structure-ratchet.toml"),
    )
    .unwrap();
    stale
        .cognitive_complexity
        .insert("struct_fixture::closure_rollup".into(), 99);
    stale
        .write_file(&dir.join("tauten-structure-ratchet.toml"))
        .unwrap();
    let check_stale = run_tauten(&["check", "--no-extract"], &dir);
    assert!(
        !check_stale.status.success(),
        "stale structure ratchet must fail check"
    );
    let stale_out = String::from_utf8_lossy(&check_stale.stdout);
    assert!(
        stale_out.contains("stale"),
        "expected stale msg:\n{stale_out}"
    );

    // 5. `--all-targets` isolation: an integration test in `tests/integration.rs` with
    //    deep nesting, `.unwrap()`, and a test struct must NEVER pollute structural checks
    //    or trigger `TAU-M003` / `TAU-C001..C004` / `TAU-U004`.
    fs::create_dir_all(dir.join("tests")).unwrap();
    fs::write(
        dir.join("tests/integration.rs"),
        r#"
pub struct TestOnlyHelper { pub a: u32, pub b: u32, pub c: u32, pub d: u32, pub e: u32 }
#[test]
fn deeply_nested_integration_test() {
    let x = Some(1u32).unwrap();
    if x > 0 { if x > 0 { if x > 0 { if x > 0 { assert_eq!(x, 1); } } } }
    let _ = TestOnlyHelper { a: 1, b: 2, c: 3, d: 4, e: 5 };
}
"#,
    )
    .unwrap();
    let all_ext = run_tauten(&["extract", "--all-targets"], &dir);
    assert!(
        all_ext.status.success(),
        "extract --all-targets failed:\n{}",
        String::from_utf8_lossy(&all_ext.stderr)
    );
    let all_crates = load_dir(&facts_dir).expect("load --all-targets facts");
    let mut strict_cfg = cfg.clone();
    strict_cfg.structure.ratchet_file = None;
    let all_rep = analyze_workspace(&all_crates, &strict_cfg, Some(&dir));
    assert!(
        !all_rep
            .diagnostics
            .iter()
            .any(|d| d.item.contains("integration") || d.item.contains("TestOnlyHelper")),
        "integration test items/ADTs must never pollute structural diagnostics: {:?}",
        all_rep.diagnostics
    );

    let _ = fs::remove_dir_all(&dir);
}
