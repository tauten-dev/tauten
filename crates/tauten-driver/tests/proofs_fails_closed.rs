//! `cargo tauten proofs` passes only if a calibration with claims ran (`#334`), end to end.
//! The judgement itself has its tests in `src/calibration.rs`, and what Lean refuses in
//! `proofs/AuditTest.lean`.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

use serde_json::Value;
use syn::visit::{self, Visit};

const GOOD: &str = "CALIBRATE_SUMMARY claims=2 perturbations=2 failures=0";

struct Scratch(PathBuf);

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn scratch(name: &str) -> Scratch {
    let dir = std::env::temp_dir().join(format!("tauten-proofs-{name}-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("mkdir");
    Scratch(dir)
}

fn text(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).into_owned()
}

/// Run `cargo tauten proofs` on a project whose gate is `script`.
fn proofs(name: &str, script: &str, args: &[&str]) -> Output {
    let dir = scratch(name);
    for (file, content) in [
        (
            "Cargo.toml",
            "[package]\nname = \"demo\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
        ),
        ("src/lib.rs", ""),
        ("proofs/gate.sh", script),
    ] {
        let path = dir.0.join(file);
        fs::create_dir_all(path.parent().expect("parent")).expect("mkdir");
        fs::write(path, content).expect("write");
    }
    Command::new(env!("CARGO_BIN_EXE_cargo-tauten"))
        .args(["tauten", "proofs", "--manifest-path"])
        .arg(dir.0.join("Cargo.toml"))
        .args(args)
        .output()
        .expect("spawn cargo-tauten")
}

#[test]
fn a_gate_that_does_not_show_a_calibration_is_refused() {
    let good = format!("echo '{GOOD}'");
    for (name, script, reason) in [
        ("empty", "", "no calibration"),
        (
            "says-passed",
            "echo 'proofs/gate.sh: PASSED'",
            "no calibration",
        ),
        // The build failed, and the script went on.
        (
            "no-build",
            "lake-is-not-installed || true",
            "no calibration",
        ),
        (
            "zero",
            "echo 'info: Audit.lean:9:0: CALIBRATE_SUMMARY claims=0 perturbations=0 failures=0'",
            "zero claims",
        ),
        (
            "garbled",
            "echo 'CALIBRATE_SUMMARY claims=? failures=0'",
            "does not understand",
        ),
        (
            "failures",
            "echo 'CALIBRATE_SUMMARY claims=2 perturbations=2 failures=1'",
            "1 calibration failure(s)",
        ),
        (
            "failure-then-good",
            &format!("echo 'CALIBRATE_SUMMARY claims=2 perturbations=2 failures=1'; {good}"),
            "1 calibration failure(s)",
        ),
        (
            "failure-on-stderr",
            &format!("echo 'CALIBRATE_SUMMARY claims=2 perturbations=2 failures=1' >&2; {good}"),
            "1 calibration failure(s)",
        ),
        (
            "failure-after-bad-utf8",
            &format!(
                "{good}; printf '\\377\\n'; echo 'CALIBRATE_SUMMARY claims=2 perturbations=2 failures=1'"
            ),
            "1 calibration failure(s)",
        ),
        (
            "one-shard",
            &format!("echo 'CALIBRATE_SHARD 0/4 total=8 selected=2'; {good}"),
            "1 of 4 shards ran",
        ),
        (
            "dead-shard-and-another-audit",
            &format!(
                "echo 'CALIBRATE_SHARD 0/2 total=4 selected=2 list=7'; \
                 echo '{GOOD} shard=0/2 list=7'; \
                 echo 'CALIBRATE_SHARD 1/2 total=4 selected=2 list=7'; {good}"
            ),
            "shard 1/2 started, and no summary",
        ),
        (
            "half-of-two-audits",
            "for k in 0 1; do echo \"CALIBRATE_SHARD $k/2 total=4 selected=2 list=$k\"; \
             echo \"CALIBRATE_SUMMARY claims=2 perturbations=2 failures=0 shard=$k/2 list=$k\"; done",
            "1 of 2 shards ran",
        ),
        (
            "traced",
            "set -x; grep CALIBRATE_SUMMARY proofs.log || true",
            "no calibration",
        ),
        ("script-fails", &format!("{good}; exit 3"), "exit status: 3"),
    ] {
        let out = proofs(name, script, &[]);
        let (stdout, stderr) = (text(&out.stdout), text(&out.stderr));
        let context = format!("{name}\nstdout:\n{stdout}\nstderr:\n{stderr}");
        assert_eq!(out.status.code(), Some(1), "{context}");
        assert!(
            stderr.contains("error: the proof gate does not show"),
            "{context}"
        );
        assert!(stderr.contains(reason), "no `{reason}` in {context}");
        assert!(stdout.contains("tauten proofs: FAILED"), "{context}");
        assert!(!stdout.contains("tauten proofs: PASSED"), "{context}");
    }
}

#[test]
fn a_calibration_with_claims_passes() {
    let shards = "for k in 0 1; do echo \"CALIBRATE_SHARD $k/2 total=4 selected=2\"; \
                  echo 'CALIBRATE_SUMMARY claims=2 perturbations=3 failures=0'; done";
    for (name, script) in [
        ("good", format!("echo '{GOOD}'")),
        ("good-on-stderr", format!("echo '{GOOD}' >&2")),
        (
            "good-with-position",
            format!("echo 'info: Audit.lean:9:0: {GOOD}'"),
        ),
        ("good-twice", format!("echo '{GOOD}'; echo '{GOOD}'")),
        ("good-shards", shards.to_owned()),
        (
            "good-shards-with-names",
            shards
                .replace("selected=2", "selected=2 list=7")
                .replace("failures=0'; done", "failures=0 shard='$k'/2 list=7'; done"),
        ),
        (
            "good-traced",
            format!("set -x; echo '{GOOD}' | grep CALIBRATE_SUMMARY"),
        ),
        (
            "good-after-bad-utf8",
            format!("printf '\\377\\n'; echo '{GOOD}'"),
        ),
    ] {
        let out = proofs(name, &script, &[]);
        let (stdout, stderr) = (text(&out.stdout), text(&out.stderr));
        assert_eq!(out.status.code(), Some(0), "{name}\n{stdout}\n{stderr}");
        assert!(stdout.contains("tauten proofs: PASSED"), "{name}\n{stdout}");
    }
}

#[test]
fn the_report_gives_the_reasons() {
    let report = |name: &str, script: &str| -> (Option<i32>, Value) {
        let out = proofs(name, script, &["--json"]);
        let json = serde_json::from_slice(&out.stdout).expect("JSON on stdout");
        (out.status.code(), json)
    };
    let (code, json) = report("json-none", "echo done");
    assert_eq!((code, &json["ok"]), (Some(1), &Value::Bool(false)));
    assert_eq!(json["calibrate_summary"], Value::Null);
    let problem = json["problems"][0].as_str().expect("a problem");
    assert!(problem.contains("no calibration"), "{problem}");

    let (code, json) = report("json-good", &format!("echo '{GOOD}'"));
    assert_eq!((code, &json["ok"]), (Some(0), &Value::Bool(true)));
    assert_eq!(json["calibrate_summary"], GOOD);
    assert_eq!(json["problems"], serde_json::json!([]));
}

/// tauten's own `proofs/gate.sh`, which CI runs without `cargo tauten proofs`, with stand-ins
/// for the proof tools. `lake` is this shell script.
fn own_gate(name: &str, lake: &str) -> Output {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let bin = scratch(name);
    let extracted = repo.join("proofs/Extracted");
    for (tool, script) in [
        ("charon", "exit 0".to_owned()),
        // aeneas … -dest DIR FILE.llbc: what is committed, so there is no drift.
        (
            "aeneas",
            format!("while [ \"$1\" != -dest ]; do shift; done; cp {extracted:?}/*.lean \"$2\""),
        ),
        ("lake", lake.to_owned()),
    ] {
        let path = bin.0.join(tool);
        fs::write(&path, format!("#!/bin/sh\n{script}\n")).expect("write");
        let chmod = Command::new("chmod").arg("+x").arg(&path).status();
        assert!(chmod.expect("chmod").success());
    }
    let path = format!(
        "{}:{}",
        bin.0.display(),
        std::env::var("PATH").unwrap_or_default()
    );
    Command::new("bash")
        .arg(repo.join("proofs/gate.sh"))
        .env("PATH", path)
        .env_remove("TAUTEN_LAKE_CACHE")
        .env("TAUTEN_CALIBRATE_SHARD", "0/4")
        .output()
        .expect("spawn proofs/gate.sh")
}

const INVENTORY: &str = "INVENTORY_OK theorems=2 claims=2 functions=3 unclaimed=1";

#[test]
fn the_gate_of_tauten_itself_needs_every_result() {
    let calibration = "did not calibrate every claim";
    let lists = "did not compare the lists";
    let with = |line: &str| format!("{line}\n{INVENTORY}\nAUDIT_TEST_OK");
    let bad = |claims, perturbations, failures: &str| {
        with(&format!(
            "CALIBRATE_SUMMARY claims={claims} perturbations={perturbations} failures={failures}"
        ))
    };
    for (name, lake_says, reason) in [
        ("own-silent", "Build completed.".to_owned(), calibration),
        ("own-zero", bad(0, 0, "0"), calibration),
        ("own-zero-claims", bad(0, 1, "0"), calibration),
        ("own-zero-perturbations", bad(1, 0, "0"), calibration),
        ("own-failed", bad(2, 2, "1"), calibration),
        (
            "own-failed-and-good",
            bad(2, 2, "1") + "\n" + GOOD,
            calibration,
        ),
        ("own-garbled", bad(2, 2, "0x"), calibration),
        // A good summary next to one whose line goes on.
        (
            "own-garbled-and-good",
            bad(2, 2, "0x") + "\n" + GOOD,
            calibration,
        ),
        (
            "own-shard",
            with(&format!("CALIBRATE_SHARD 0/4 total=8 selected=2\n{GOOD}")),
            calibration,
        ),
        ("own-quoted", with(&format!("+ echo {GOOD}")), calibration),
        ("own-no-lists", format!("{GOOD}\nAUDIT_TEST_OK"), lists),
        (
            "own-no-theorems",
            with(GOOD).replace("theorems=2", "theorems=0"),
            lists,
        ),
        (
            "own-no-functions",
            with(GOOD).replace("functions=3", "functions=0"),
            lists,
        ),
        (
            "own-no-audit-test",
            format!("{GOOD}\n{INVENTORY}"),
            "did not run proofs/AuditTest.lean",
        ),
    ] {
        let out = own_gate(name, &format!("cat <<'EOF'\n{lake_says}\nEOF"));
        let (stdout, stderr) = (text(&out.stdout), text(&out.stderr));
        assert_eq!(out.status.code(), Some(1), "{name}\n{stdout}\n{stderr}");
        assert!(stderr.contains(reason), "{name}\n{stderr}");
        assert!(!stdout.contains("PASSED"), "{name}\n{stdout}");
    }

    let good = format!(
        "cat <<'EOF'\ninfo: Audit.lean:9:0: {INVENTORY}\n{GOOD}\n\
         info: AuditTest.lean:9:0: AUDIT_TEST_OK\nEOF\n"
    );
    let out = own_gate("own-good", &good);
    let (stdout, stderr) = (text(&out.stdout), text(&out.stderr));
    assert_eq!(out.status.code(), Some(0), "{stdout}\n{stderr}");
    assert!(stdout.contains("proofs/gate.sh: PASSED"), "{stdout}");

    // A build that fails at the end.
    let out = own_gate("own-build-fails", &format!("{good}exit 3"));
    assert_eq!(out.status.code(), Some(3), "{}", text(&out.stdout));
    // `own_gate` sets a shard, and the build must not see it.
    let out = own_gate(
        "own-shard-in-environment",
        &format!("{good}[ -z \"$TAUTEN_CALIBRATE_SHARD\" ] || exit 4"),
    );
    assert_eq!(out.status.code(), Some(0), "{}", text(&out.stdout));
}

/// Every function of a Rust crate that is not for its tests, by the path that Aeneas gives it
/// (see [`short`]).
struct Functions {
    scope: Vec<String>,
    found: Vec<String>,
}

fn is_test(attrs: &[syn::Attribute]) -> bool {
    let only_test = |a: &syn::Attribute| {
        a.path().is_ident("cfg")
            && a.parse_args::<syn::Path>()
                .is_ok_and(|p| p.is_ident("test"))
    };
    attrs.iter().any(only_test)
}

fn last(path: &syn::Path) -> String {
    path.segments.last().expect("segment").ident.to_string()
}

impl Functions {
    fn within(&mut self, name: String, visit: impl FnOnce(&mut Self)) {
        self.scope.push(name);
        visit(self);
        self.scope.pop();
    }

    fn function(&mut self, name: &syn::Ident, visit: impl FnOnce(&mut Self)) {
        self.within(name.to_string(), |this| {
            this.found.push(this.scope.join("::"));
            visit(this);
        });
    }
}

impl<'ast> Visit<'ast> for Functions {
    fn visit_item(&mut self, item: &'ast syn::Item) {
        match item {
            syn::Item::Mod(m) if is_test(&m.attrs) => {}
            syn::Item::Mod(m) => self.within(m.ident.to_string(), |f| visit::visit_item_mod(f, m)),
            syn::Item::Fn(f) if is_test(&f.attrs) => {}
            syn::Item::Impl(i) => {
                let syn::Type::Path(of) = &*i.self_ty else {
                    panic!("an impl for a type without a name");
                };
                let of = last(&of.path);
                let name = match &i.trait_ {
                    Some((_, name, _)) => format!("{{{} for {of}}}", last(name)),
                    None => format!("{{{of}}}"),
                };
                self.within(name, |f| visit::visit_item_impl(f, i));
            }
            syn::Item::Trait(t) => {
                self.within(t.ident.to_string(), |f| visit::visit_item_trait(f, t));
            }
            syn::Item::Macro(_) => panic!("a macro can hide a function from this test"),
            _ => visit::visit_item(self, item),
        }
    }

    fn visit_item_fn(&mut self, f: &'ast syn::ItemFn) {
        self.function(&f.sig.ident, |this| visit::visit_item_fn(this, f));
    }

    fn visit_impl_item_fn(&mut self, f: &'ast syn::ImplItemFn) {
        self.function(&f.sig.ident, |this| visit::visit_impl_item_fn(this, f));
    }

    fn visit_trait_item_fn(&mut self, f: &'ast syn::TraitItemFn) {
        if f.default.is_some() {
            self.function(&f.sig.ident, |this| visit::visit_trait_item_fn(this, f));
        }
    }
}

fn functions_in(module: &str, source: &str) -> Vec<String> {
    let mut functions = Functions {
        scope: vec![module.to_owned()],
        found: Vec::new(),
    };
    functions.visit_file(&syn::parse_file(source).expect("Rust"));
    functions.found
}

/// The same for every Rust file in `dir`, which holds the submodules of `module`.
fn functions_below(module: &str, dir: &Path) -> Vec<String> {
    let mut all = Vec::new();
    for entry in fs::read_dir(dir).expect("source directory") {
        let path = entry.expect("entry").path();
        let name = path.file_stem().expect("name").to_str().expect("UTF-8");
        let within = match name {
            "lib" | "mod" => module.to_owned(),
            _ => format!("{module}::{name}"),
        };
        if path.is_dir() {
            all.extend(functions_below(&within, &path));
        } else {
            let source = fs::read_to_string(&path).expect("source");
            all.extend(functions_in(&within, &source));
        }
    }
    all
}

/// The path that Aeneas writes, with `{impl core::clone::Clone for krate::T}` as `{Clone for T}`
/// and `{krate::T<u8>}` as `{T}`.
fn short(path: &str) -> String {
    let last = |path: &str| {
        let path = path.split('<').next().unwrap_or_default();
        path.rsplit("::").next().unwrap_or_default().to_owned()
    };
    let Some((module, rest)) = path.split_once('{') else {
        return path.to_owned();
    };
    let (of, function) = rest.rsplit_once('}').expect("closing brace");
    let of = match of
        .strip_prefix("impl ")
        .and_then(|of| of.split_once(" for "))
    {
        Some((name, of)) => format!("{} for {}", last(name), last(of)),
        None => last(of),
    };
    format!("{module}{{{of}}}{function}")
}

/// The functions of an extraction. Aeneas writes the Rust path above each: `/-- [path]:`.
fn extracted_functions(lean: &str) -> Vec<String> {
    let path = |line: &str| Some(short(line.strip_prefix("/-- [")?.strip_suffix("]:")?));
    lean.lines().filter_map(path).collect()
}

/// Charon extracts only the functions in `start_from` of a kernel's `Cargo.toml`, if it has
/// that list. One that is missing there has no proof, and nothing else in the gate notices.
#[test]
fn every_kernel_function_is_extracted() {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    for (kernel, extracted) in [
        ("tauten_analyzer_kernel", "TautenAnalyzerKernel"),
        ("tauten_pool_kernel", "TautenPoolKernel"),
    ] {
        let dir = repo.join("crates").join(kernel.replace('_', "-"));
        let functions = functions_below(kernel, &dir.join("src"));
        assert!(functions.len() > 5, "{functions:?}");
        let extracted = repo.join(format!("proofs/Extracted/{extracted}.lean"));
        let extracted = extracted_functions(&fs::read_to_string(extracted).expect("extraction"));
        for function in functions {
            assert!(extracted.contains(&function), "{function} is not extracted");
        }
    }
}

#[test]
fn every_function_of_a_source_is_found() {
    let source = "//! fn no()
        #[cfg(test)] fn no() {}
        pub fn a(x: u8) { fn inner() {} }
        pub fn
            b<T>() {}
        impl T { /** fn no() */ pub const fn c(self) {} }
        impl core::cmp::PartialEq<T> for m::T<u8> { fn eq(&self, _: &T) -> bool { true } }
        trait Slots { fn no(&self); fn first(&self) {} }
        mod m { pub(crate) fn d() {} }
        #[cfg(test)] mod tests { fn no() {} }
        #[cfg(not(test))] mod real { fn e() {} }
        fn after_the_tests() {}";
    let found = [
        "k::a",
        "k::a::inner",
        "k::b",
        "k::{T}::c",
        "k::{PartialEq for T}::eq",
        "k::Slots::first",
        "k::m::d",
        "k::real::e",
        "k::after_the_tests",
    ];
    assert_eq!(functions_in("k", source), found);
}

/// A function is not excused by another one of the same name, such as a derived `eq`.
#[test]
fn an_extracted_function_has_its_whole_path() {
    let lean = "/-- [k::LIMIT]\n/-- [k::f]: loop 0:\n/-- [k::f]:\n    Source: 'src/lib.rs'\n\
                /-- [k::m::{k::m::T<u8>}::c]:\n\
                /-- [k::{impl core::cmp::PartialEq<k::T> for k::T}::eq]:\n";
    let found = ["k::f", "k::m::{T}::c", "k::{PartialEq for T}::eq"];
    assert_eq!(extracted_functions(lean), found);
}
