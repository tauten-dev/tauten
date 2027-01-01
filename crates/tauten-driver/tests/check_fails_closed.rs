//! `check` must not exit 0 when it has not checked the workspace (#299).
//!
//! Every refusal is tested for its exit code and for a message that names the
//! cause. Each test first shows that the same workspace passes without the fault.

use std::fs::{self, File};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, SystemTime};

use serde_json::Value;

struct Fixture {
    dir: PathBuf,
}

impl Drop for Fixture {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.dir);
    }
}

struct Outcome {
    code: Option<i32>,
    stdout: String,
    stderr: String,
}

impl Outcome {
    #[track_caller]
    fn passes(&self) -> &Self {
        assert_eq!(
            self.code,
            Some(0),
            "stdout:\n{}\nstderr:\n{}",
            self.stdout,
            self.stderr
        );
        self
    }

    /// Exit `code`, no summary of a check, and every one of `parts` in stderr.
    #[track_caller]
    fn refuses(&self, code: i32, parts: &[&str]) {
        println!("exit {:?}\n{}", self.code, self.stderr);
        let context = format!("stdout:\n{}\nstderr:\n{}", self.stdout, self.stderr);
        assert_eq!(self.code, Some(code), "{context}");
        assert!(!self.stdout.contains("error(s)"), "{context}");
        for part in parts {
            assert!(self.stderr.contains(part), "no `{part}` in {context}");
        }
    }

    #[track_caller]
    fn finds(&self, rule: &str, item: &str) {
        println!("exit {:?}\n{}", self.code, self.stdout);
        let found = self.stdout.contains(rule) && self.stdout.contains(item);
        assert!(
            self.code == Some(1) && found,
            "no {rule} on {item}: exit {:?}\nstdout:\n{}\nstderr:\n{}",
            self.code,
            self.stdout,
            self.stderr
        );
    }
}

const POLICY: &str = "[components.app]\nmatch = [\"app\"]\neffects = []\n\n\
                      [components.store]\nmatch = [\"store\"]\neffects = [\"fs\"]\n";
const WRITES: &str = "pub fn f() { let _ = std::fs::write(\"f\", b\"\"); }\n";
const CLEAN_APP: &str = "pub fn g() -> u32 { 1 }\n";

impl Fixture {
    /// `store` may write files; `app` must be pure, and is.
    fn new(name: &str) -> Self {
        let dir = std::env::temp_dir().join(format!("tauten-closed-{name}-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        let fx = Self { dir };
        fx.write(
            "Cargo.toml",
            "[workspace]\nresolver = \"3\"\nmembers = [\"crates/*\"]\n",
        )
        .write("tauten.v2.toml", POLICY)
        .package("store", "", WRITES)
        .package(
            "app",
            "\n[dependencies]\nstore = { path = \"../store\" }\n",
            CLEAN_APP,
        );
        fx
    }

    fn write(&self, rel: &str, text: &str) -> &Self {
        let path = self.dir.join(rel);
        fs::create_dir_all(path.parent().expect("parent")).expect("mkdir");
        fs::write(path, text).expect("write fixture file");
        self
    }

    fn package(&self, name: &str, manifest: &str, lib: &str) -> &Self {
        self.write(
            &format!("crates/{name}/Cargo.toml"),
            &format!(
                "[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"2024\"\n{manifest}"
            ),
        )
        .write(&format!("crates/{name}/src/lib.rs"), lib)
    }

    fn facts(&self) -> PathBuf {
        self.dir.join("target/tauten-v2/facts")
    }

    /// Delete every fact file of `krate`, the cached compilations included.
    fn forget(&self, krate: &str) {
        for dir in [self.facts(), self.facts().join("variants")] {
            for entry in fs::read_dir(dir).expect("facts") {
                let entry = entry.expect("entry");
                let name = entry.file_name();
                if name.to_string_lossy().starts_with(&format!("{krate}-")) {
                    fs::remove_file(entry.path()).expect("remove facts");
                }
            }
        }
    }

    /// Run the tool in `cwd`, a directory of the workspace, without `--manifest-path`.
    fn run_in(&self, cwd: &str, args: &[&str]) -> Outcome {
        self.run_with(cwd, args, Path::new(env!("CARGO_BIN_EXE_tauten-driver")))
    }

    fn run_with(&self, cwd: &str, args: &[&str], driver: &Path) -> Outcome {
        let out = Command::new(env!("CARGO_BIN_EXE_tauten-v2"))
            .args(args)
            .current_dir(self.dir.join(cwd))
            .env("TAUTEN_DRIVER_BIN", driver)
            .output()
            .expect("spawn tauten-v2");
        Outcome {
            code: out.status.code(),
            stdout: String::from_utf8_lossy(&out.stdout).into_owned(),
            stderr: String::from_utf8_lossy(&out.stderr).into_owned(),
        }
    }

    fn run(&self, args: &[&str]) -> Outcome {
        self.run_in(".", args)
    }
}

fn edit_json(path: &Path, edit: impl FnOnce(&mut Value)) {
    let mut facts: Value =
        serde_json::from_slice(&fs::read(path).expect("read facts")).expect("parse facts");
    edit(&mut facts);
    fs::write(path, facts.to_string()).expect("write facts");
}

#[test]
fn no_facts_at_all_are_refused() {
    let fx = Fixture::new("none");
    fx.run(&["check", "--no-extract", "--facts-dir", "missing"])
        .refuses(1, &["no facts", "missing", "--no-extract"]);
    fs::create_dir(fx.dir.join("empty")).expect("mkdir");
    fx.run(&["check", "--no-extract", "--facts-dir", "empty"])
        .refuses(1, &["no facts", "empty"]);
}

#[test]
fn a_member_without_facts_is_refused() {
    let fx = Fixture::new("member");
    fx.run(&["check"]).passes();
    fx.run(&["check", "--no-extract"]).passes();

    fs::remove_file(fx.facts().join("app-lib.facts.json")).expect("remove facts");
    let missing = ["no facts for lib `app` of package `app`", "delete"];
    fx.run(&["check", "--no-extract"]).refuses(1, &missing);

    // Without that flag they are extracted again, the cached copy gone or not,
    // although no source has changed.
    fx.forget("app");
    fx.run(&["check"]).passes();
    fx.run(&["check", "--no-extract"]).passes();
}

#[test]
fn a_member_outside_the_run_is_refused() {
    let fx = Fixture::new("outside");
    fx.run(&["check"]).passes();
    fx.package("extra", "", "pub fn h() {}\n");
    let extra = ["lib `extra` of package `extra`", "not part of"];
    fx.run(&["check", "--no-extract"]).refuses(1, &extra);
    fx.run(&["check", "--", "--exclude", "extra"])
        .refuses(1, &extra);
    fx.run(&["check"]).passes();
}

/// The reproduction in #299: fact files deleted while Cargo's cache is fresh.
#[test]
fn deleted_facts_do_not_turn_a_failing_check_green() {
    let fx = Fixture::new("repro");
    fx.write("crates/app/src/lib.rs", "pub fn g() { store::f() }\n");
    fx.run(&["check"]).finds("TAU-E001", "app::g");

    fs::remove_file(fx.facts().join("app-lib.facts.json")).expect("remove facts");
    fx.run(&["check"]).finds("TAU-E001", "app::g");

    fs::remove_dir_all(fx.facts()).expect("remove the facts directory");
    fx.run(&["check"]).finds("TAU-E001", "app::g");
}

#[test]
fn facts_outside_the_run_are_refused() {
    let fx = Fixture::new("foreign");
    fx.run(&["check"]).passes();
    let ghost = fx.facts().join("ghost-lib.facts.json");
    fs::copy(fx.facts().join("store-lib.facts.json"), &ghost).expect("copy facts");
    edit_json(&ghost, |f| {
        f["crate_name"] = "ghost".into();
        f["artifact"] = "ghost-0123456789abcdef".into();
    });
    for args in [&["check", "--no-extract"][..], &["check"][..]] {
        fx.run(args)
            .refuses(1, &["ghost-lib.facts.json", "not part of"]);
    }

    // The right name, and the facts of another compilation.
    fs::remove_file(&ghost).expect("remove the foreign facts");
    fx.run(&["check"]).passes();
    edit_json(&fx.facts().join("store-lib.facts.json"), |f| {
        f["artifact"] = "store-0123456789abcdef".into();
    });
    fx.run(&["check", "--no-extract"]).refuses(
        1,
        &["store-lib.facts.json", "store-0123456789abcdef", "last run"],
    );
}

#[test]
fn facts_of_another_tauten_version_are_refused() {
    let fx = Fixture::new("version");
    fx.run(&["check"]).passes();
    let store = fx.facts().join("store-lib.facts.json");
    edit_json(&store, |f| f["tauten_version"] = "0.0.1".into());
    fx.run(&["check", "--no-extract"]).refuses(
        1,
        &[
            "store-lib.facts.json",
            "written by tauten 0.0.1",
            env!("CARGO_PKG_VERSION"),
        ],
    );
    edit_json(&store, |f| {
        f.as_object_mut().expect("object").remove("tauten_version");
    });
    fx.run(&["check", "--no-extract"])
        .refuses(1, &["store-lib.facts.json", "another tauten version"]);
}

#[test]
fn a_missing_configuration_is_refused() {
    let fx = Fixture::new("config");
    fx.write("crates/app/src/lib.rs", "pub fn g() { store::f() }\n");
    // From a member's directory the policy is still the workspace's.
    fx.run_in("crates/app", &["check"])
        .finds("TAU-E001", "app::g");

    fs::remove_file(fx.dir.join("tauten.v2.toml")).expect("remove the configuration");
    for args in [&["check"][..], &["modules"][..], &["effects"][..]] {
        fx.run(args)
            .refuses(2, &["no configuration", "tauten.v2.toml", "--no-config"]);
    }
    fx.run(&["check", "--no-config"]).passes();
    fx.write("tauten.v2.toml", POLICY);
    fx.run(&["check", "--no-config", "--config", "tauten.v2.toml"])
        .refuses(2, &["`--no-config` and `--config` exclude each other"]);
}

#[test]
fn an_unknown_key_is_refused() {
    let fx = Fixture::new("key");
    for (text, key) in [
        (
            "[component.app]\nmatch = [\"app\"]\neffects = []\n",
            "component",
        ),
        ("[structure]\ndeny_panic = true\n", "deny_panic"),
        (
            "[components.app]\nmatch = [\"app\"]\neffect = []\n",
            "effect",
        ),
        ("[startup]\nstrict-ambient = true\n", "strict-ambient"),
        ("[protocol]\nmust_finnish = []\n", "must_finnish"),
        ("[modules]\nrequire_coverage = true\n", "require_coverage"),
        ("[persisted]\nlockfile = \"x\"\n", "lockfile"),
        ("[dependencies_policy]\nban = [\"x\"]\n", "ban"),
        ("[proofs]\nkernel = \"x\"\n", "kernel"),
        ("[effects]\nexternal = {}\n", "external"),
        (
            "[effects.extern]\n\"x::**\" = { effects = [\"net\"], ambiant = true }\n",
            "ambiant",
        ),
        ("[structure.ratchet]\npanic = {}\n", "panic"),
        ("[structure.ratchet.adts.\"a::B\"]\nfield = 3\n", "field"),
        (
            "[advise.accepted.\"a::B\"]\nrule = \"R\"\nreason = \"r\"\nby = \"x\"\n",
            "by",
        ),
        ("[advise]\naccept = 1\n", "accept"),
    ] {
        fx.write("tauten.v2.toml", text);
        fx.run(&["check"])
            .refuses(2, &["tauten.v2.toml", &format!("unknown field `{key}`")]);
    }
}

#[test]
fn an_unknown_key_in_a_ratchet_file_is_an_error() {
    let fx = Fixture::new("ratchet");
    let boundaries = "require_boundary_annotations = true\n";
    for (section, more, rule) in [
        ("structure", "", "TAU-C001"),
        ("modules", "", "TAU-M002"),
        ("startup", "", "TAU-S050"),
        ("persisted", boundaries, "TAU-P002"),
    ] {
        fx.write(
            "tauten.v2.toml",
            &format!("{POLICY}\n[{section}]\nratchet_file = \"ratchet.toml\"\n{more}"),
        )
        .write("ratchet.toml", "");
        fx.run(&["check"]).passes();
        fx.write("ratchet.toml", "[typo]\nx = 1\n");
        fx.run(&["check"]).finds(rule, "unknown field `typo`");
    }
}

#[test]
fn a_flag_the_subcommand_does_not_use_is_refused() {
    let fx = Fixture::new("flags");
    for (args, flag) in [
        (&["check", "--lock"][..], "--lock"),
        (&["persisted", "--no-extract", "--lock"][..], "--lock"),
        (&["check", "--record"][..], "--record"),
        (&["check", "--write-ratchet"][..], "--write-ratchet"),
        (&["check", "--top", "3"][..], "--top"),
        (&["audit", "--markdown"][..], "--markdown"),
        (&["modules", "--record"][..], "--record"),
        (&["extract", "--config", "x"][..], "--config"),
        (&["extract", "--no-extract"][..], "--no-extract"),
        (&["emit-lean", "--facts-dir", "missing"][..], "--facts-dir"),
        (&["proofs", "--config", "x"][..], "--config"),
    ] {
        let does_not_use = format!("`{}` does not use `{flag}`", args[0]);
        fx.run(args).refuses(2, &[&does_not_use, "it accepts"]);
    }
    // Flags that are used only together with another one.
    for (args, message) in [
        (
            &["effects", "--record"][..],
            "`--record` has no effect without `--lock`",
        ),
        (
            &["modules", "--allow-increase"][..],
            "`--allow-increase` has no effect without `--write-ratchet`",
        ),
        (
            &["init", "--force"][..],
            "`--force` has no effect without `--write`",
        ),
        (
            &["check", "--no-extract", "--all-targets"][..],
            "`--all-targets` has no effect with `--no-extract`",
        ),
        (
            &["check", "--no-extract", "--", "--locked"][..],
            "arguments after `--` have no effect with `--no-extract`",
        ),
    ] {
        fx.run(args).refuses(2, &[message]);
    }
    fx.run(&["check", "--no-extrakt"])
        .refuses(2, &["unknown flag `--no-extrakt`"]);
    fx.run(&["chekc"])
        .refuses(2, &["unknown subcommand `chekc`"]);
}

#[test]
fn a_driver_that_cannot_write_facts_fails_the_run() {
    let fx = Fixture::new("write");
    // A dangling link where the driver needs a directory: refused to root as well.
    fs::create_dir_all(fx.facts()).expect("mkdir");
    std::os::unix::fs::symlink("/nonexistent/facts", fx.facts().join("variants")).expect("link");
    let out = fx.run(&["check"]);
    assert_ne!(out.code, Some(0), "stdout:\n{}", out.stdout);
    out.refuses(101, &["cannot write the facts of `store`", "variants"]);
}

/// Replace a source file by one that is not newer, as unpacking an archive or
/// sharing one build directory between two checkouts does.
fn replace_with_old_mtime(path: &Path, text: &str) {
    fs::write(path, text).expect("write source");
    let past = SystemTime::now() - Duration::from_secs(86_400);
    let file = File::options().write(true).open(path).expect("open source");
    file.set_modified(past).expect("set mtime");
}

#[test]
fn stale_facts_are_not_reused() {
    let fx = Fixture::new("stale");
    fx.run(&["check"]).passes();
    let again = fx.run(&["check"]);
    again.passes();
    assert!(!again.stderr.contains("Checking"), "{}", again.stderr);

    let source = fx.dir.join("crates/app/src/lib.rs");
    replace_with_old_mtime(&source, "pub fn g() { store::f() }\n");
    fx.run(&["check"]).finds("TAU-E001", "app::g");

    // Nothing extracts again here, so the facts can only be refused.
    fx.write("crates/app/src/lib.rs", CLEAN_APP);
    fx.run(&["check", "--no-extract"])
        .refuses(1, &["app-lib.facts.json", "lib.rs", "changed"]);

    // Also for a file that is read but is not a module.
    fx.write("crates/app/src/note.txt", "one").write(
        "crates/app/src/lib.rs",
        "pub const NOTE: &str = include_str!(\"note.txt\");\n",
    );
    fx.run(&["check"]).passes();
    fx.write("crates/app/src/note.txt", "two");
    fx.run(&["check", "--no-extract"])
        .refuses(1, &["app-lib.facts.json", "note.txt", "changed"]);
}

/// Cargo cannot know that a second facts directory is empty or old.
#[test]
fn facts_are_written_again_for_another_directory() {
    let fx = Fixture::new("dirs");
    fx.run(&["check", "--facts-dir", "a"]).passes();
    fx.write("crates/app/src/lib.rs", "pub fn g() { store::f() }\n");
    fx.run(&["check", "--facts-dir", "b"])
        .finds("TAU-E001", "app::g");
    fx.run(&["check", "--facts-dir", "a"])
        .finds("TAU-E001", "app::g");
}

/// Both binaries are called `tool`; neither may hide the other.
#[test]
fn two_binaries_of_one_name_are_both_checked() {
    let fx = Fixture::new("bins");
    for name in ["app", "store"] {
        fx.write(
            &format!("crates/{name}/src/bin/tool.rs"),
            "fn main() { let _ = std::fs::read(\"f\"); }\n",
        );
    }
    fx.write(
        "tauten.v2.toml",
        &format!("{POLICY}\n[components.tool]\nmatch = [\"tool\"]\neffects = []\n"),
    );
    let out = fx.run(&["check"]);
    for name in ["app", "store"] {
        out.finds("TAU-E001", &format!("crates/{name}/src/bin/tool.rs"));
    }
}

/// Cargo leaves out a target whose required features are off. That is allowed,
/// but it is said.
#[test]
fn a_target_left_out_by_cargo_is_named() {
    let fx = Fixture::new("features");
    fx.package(
        "app",
        "\n[features]\nextra = []\n\n[[bin]]\nname = \"tool\"\npath = \"src/tool.rs\"\n\
         required-features = [\"extra\"]\n",
        CLEAN_APP,
    )
    .write("crates/app/src/tool.rs", "fn main() {}\n");
    let out = fx.run(&["check"]);
    out.passes();
    let note = "not analysed: bin `tool` of package `app`";
    assert!(out.stderr.contains(note), "{}", out.stderr);
    let out = fx.run(&["check", "--", "--features", "app/extra"]);
    out.passes();
    assert!(!out.stderr.contains(note), "{}", out.stderr);
}

const DENY_PANICS: &str = "\n[structure]\ndeny_panics = true\n";

/// A build script gets a member compiled for the host, here with a feature that the
/// compilation for the target does not have. Cargo reports the two in any order.
#[test]
fn a_violation_only_in_the_host_compilation_is_found() {
    for round in 0..8 {
        let fx = Fixture::new(&format!("host{round}"));
        fx.write("tauten.v2.toml", &format!("{POLICY}{DENY_PANICS}"))
            .package(
                "pure",
                "\n[features]\nextra = []\n",
                "#[cfg(feature = \"extra\")]\npub fn p(x: Option<u8>) -> u8 { x.unwrap() }\n",
            )
            .package(
                "app",
                "\n[build-dependencies]\npure = { path = \"../pure\", features = [\"extra\"] }\n",
                CLEAN_APP,
            )
            .write("crates/app/build.rs", "fn main() { pure::p(Some(1)); }\n");
        fx.run(&["check"]).finds("TAU-U004", "pure::p");

        // The ratchet sees what the check sees, whichever compilation it is in.
        fx.run(&["structure", "--no-extract", "--write-ratchet"])
            .passes();
        fx.write(
            "tauten.v2.toml",
            &format!("{POLICY}{DENY_PANICS}ratchet_file = \"tauten-structure-ratchet.toml\"\n"),
        );
        fx.run(&["check"]).passes();
    }
}

/// Each group of rules goes through the compilations by itself. Where code exists
/// for the target too, the worse of its two forms counts.
#[test]
fn every_rule_looks_at_the_host_compilation() {
    let fx = Fixture::new("rules");
    let policy = format!(
        "{POLICY}\n[components.pure]\nmatch = [\"pure\"]\nallowed_deps = []\n\
         strict_ambient = true\nexternal_deps = [\"outside\"]\n\n\
         [components.inner]\nmatch = [\"pure::inner\"]\n\n\
         [components.host]\nmatch = [\"pure::host\"]\nexternal_deps = []\n{DENY_PANICS}max_struct_fields = 1\n\
         max_cognitive_complexity = 1\nmax_nesting_depth = 1\n\n\
         [persisted]\ntypes = [\"pure::Record\"]\n"
    );
    fx.write("tauten.v2.toml", &policy)
        .write(
            "Cargo.toml",
            "[workspace]\nresolver = \"3\"\nmembers = [\"crates/*\"]\nexclude = [\"outside\"]\n",
        )
        .write(
            "outside/Cargo.toml",
            "[package]\nname = \"outside\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
        )
        .write("outside/src/lib.rs", "pub fn o() {}\n")
        .package(
            "pure",
            "\n[features]\nextra = [\"dep:store\", \"dep:outside\"]\n\n\
             [dependencies]\nstore = { path = \"../store\", optional = true }\n\
             outside = { path = \"../../outside\", optional = true }\n",
            "pub mod inner { pub fn i() {} }\n\
             pub fn always(p: *const u8) -> u8 {\n\
                 inner::i();\n\
                 let _ = std::fs::read(\"g\");\n\
                 unsafe { *p }\n}\n\
             #[unsafe(no_mangle)]\n\
             pub extern \"C\" fn both(x: u32) { if x > 1 { panic!() } }\n\
             #[cfg(feature = \"extra\")]\npub mod host { pub fn h() { outside::o() } }\n\
             pub struct Record { pub a: u8, #[cfg(feature = \"extra\")] pub b: u8 }\n\
             pub fn nested(x: u32) -> u32 {\n\
                 #[cfg(feature = \"extra\")]\n\
                 if x > 1 { if x > 2 { return 1 } }\n\
                 x\n}\n\
             #[cfg(feature = \"extra\")]\npub fn calls() { store::f() }\n\
             #[cfg(feature = \"extra\")]\npub fn reads() { let _ = std::fs::read(\"f\"); }\n\
             #[cfg(feature = \"extra\")]\n#[unsafe(no_mangle)]\n\
             pub extern \"C\" fn exported(x: u32) { if x > 1 { panic!() } }\n",
        )
        .package(
            "app",
            "\n[build-dependencies]\npure = { path = \"../pure\", features = [\"extra\"] }\n",
            CLEAN_APP,
        )
        .write("crates/app/build.rs", "fn main() { pure::nested(1); }\n");
    let out = fx.run(&["check"]);
    for (rule, text) in [
        ("TAU-C001", "pure::nested"),
        ("TAU-C002", "pure::nested"),
        ("TAU-C004", "pure::Record"),
        // Once in each compilation, and only in one.
        ("TAU-M002", "on `inner` (`pure::inner`) (1 reference(s))"),
        ("TAU-M002", "on `store` (`store`) (1 reference(s))"),
        (
            "TAU-M004",
            "`host` in crate `pure` references external package `outside`",
        ),
        ("TAU-P001", "pure::Record"),
        ("TAU-S050", "std::fs::read"),
        ("TAU-U003", "pure::both"),
        ("TAU-U003", "pure::exported"),
        ("TAU-U004", "pure::exported"),
    ] {
        let lines = out.stdout.lines();
        let found = lines
            .filter(|l| l.contains(rule) && l.contains(text))
            .count();
        // `std::fs::read` is called in two functions, and the record has two shapes.
        let expected = if ["TAU-S050", "TAU-P001"].contains(&rule) {
            2
        } else {
            1
        };
        assert_eq!(found, expected, "{rule} with {text} in {}", out.stdout);
    }
    // Reports count code, not compilations.
    let out = fx.run(&["startup", "--no-extract"]);
    assert!(
        out.stdout.contains(" 3 ambient call site(s)"),
        "{}",
        out.stdout
    );
    let out = fx.run(&["audit", "--no-extract"]);
    assert!(
        out.stdout.contains(" 2 total unsafe sites"),
        "{}",
        out.stdout
    );

    // The lock holds both shapes, and a change of either is seen.
    fx.run(&["persisted", "--no-extract", "--record"]).passes();
    fx.run(&["persisted", "--no-extract"]).passes();
    let lock = fx.dir.join("tauten-persisted.lock");
    let recorded = fs::read_to_string(&lock).expect("lock");
    assert!(
        recorded.contains("pure::Record [compiled differently: "),
        "{recorded}"
    );
    let source = fx.dir.join("crates/pure/src/lib.rs");
    let text = fs::read_to_string(&source).expect("source");
    fs::write(&source, text.replace("pub b: u8", "pub b: u16")).expect("write source");
    fx.run(&["persisted"])
        .finds("TAU-P001", "compiled differently");

    // A lock that cannot be read is no lock.
    fs::remove_file(&lock).expect("remove the lock");
    fs::create_dir(&lock).expect("mkdir");
    fx.run(&["persisted", "--no-extract"])
        .finds("TAU-P001", "invalid persisted lockfile");
}

/// Whichever of two target platforms has the violation.
#[test]
fn a_violation_for_one_of_two_targets_is_found() {
    let targets = ["x86_64-unknown-linux-gnu", "aarch64-unknown-linux-gnu"];
    for arch in ["x86_64", "aarch64"] {
        let fx = Fixture::new(&format!("targets-{arch}"));
        fx.write("tauten.v2.toml", &format!("{POLICY}{DENY_PANICS}"))
            .write(
                "crates/app/src/lib.rs",
                &format!(
                    "#[cfg(target_arch = \"{arch}\")]\n\
                     pub fn p(x: Option<u8>) -> u8 {{ x.unwrap() }}\n"
                ),
            );
        fx.run(&[
            "check", "--", "--target", targets[0], "--target", targets[1],
        ])
        .finds("TAU-U004", "app::p");
    }
}

fn copy_dir(from: &Path, to: &Path) {
    let status = Command::new("cp").arg("-a").args([from, to]).status();
    assert!(status.expect("spawn cp").success());
}

#[test]
fn facts_of_another_checkout_are_refused() {
    let fx = Fixture::new("checkout");
    fx.run(&["check"]).passes();
    let copy = Fixture {
        dir: fx.dir.with_extension("copy"),
    };
    let _ = fs::remove_dir_all(&copy.dir);
    copy_dir(&fx.dir, &copy.dir);
    copy.write("crates/app/src/lib.rs", "pub fn g() { store::f() }\n");
    let root = fx.dir.to_str().expect("UTF-8 path");
    copy.run(&["check", "--no-extract"])
        .refuses(1, &["another workspace", root]);
    copy.run(&["check"]).finds("TAU-E001", "app::g");

    // One build directory for both.
    let shared = fx.dir.join("shared");
    let shared = shared.to_str().expect("UTF-8 path");
    fx.run(&["check", "--target-dir", shared]).passes();
    fx.run(&["check", "--target-dir", shared, "--no-extract"])
        .passes();
    copy.run(&["check", "--target-dir", shared, "--no-extract"])
        .refuses(1, &["another workspace", root]);
    copy.run(&["check", "--target-dir", shared])
        .finds("TAU-E001", "app::g");
}

/// Three at a time in one build directory, with nothing wrong.
#[test]
fn concurrent_checks_do_not_refuse_each_other() {
    let fx = Fixture::new("concurrent");
    fx.run(&["check"]).passes();
    let modes: [&[&str]; 3] = [&["check"], &["check"], &["check", "--no-extract"]];
    for _ in 0..20 {
        std::thread::scope(|s| {
            for args in modes {
                let fx = &fx;
                s.spawn(move || {
                    fx.run(args).passes();
                });
            }
        });
    }
}

#[test]
fn a_run_waits_for_another_in_the_same_directory() {
    let fx = Fixture::new("waits");
    fx.run(&["check"]).passes();
    let waiting = "waiting for another tauten run";
    let lock = File::options()
        .write(true)
        .open(fx.facts().join(".lock"))
        .expect("lock file");
    for args in [&["check"][..], &["check", "--no-extract"][..]] {
        lock.lock().expect("lock");
        std::thread::scope(|s| {
            let run = s.spawn(|| fx.run(args));
            std::thread::sleep(Duration::from_secs(1));
            assert!(!run.is_finished(), "{args:?} did not wait");
            lock.unlock().expect("unlock");
            let out = run.join().expect("run");
            out.passes();
            assert!(out.stderr.contains(waiting), "{}", out.stderr);
        });
    }
    // Two that only read do not.
    lock.lock_shared().expect("lock");
    let out = fx.run(&["check", "--no-extract"]);
    out.passes();
    assert!(!out.stderr.contains(waiting), "{}", out.stderr);
}

#[test]
fn a_deleted_source_is_a_change() {
    let fx = Fixture::new("deleted");
    fx.write(
        "crates/app/src/lib.rs",
        "pub const NOTE: &str = include_str!(\"note.txt\");\n",
    )
    .write("crates/app/src/note.txt", "one");
    fx.run(&["check"]).passes();
    fs::remove_file(fx.dir.join("crates/app/src/note.txt")).expect("remove source");
    fx.run(&["check", "--no-extract"])
        .refuses(1, &["app-lib.facts.json", "note.txt", "changed"]);
}

/// The list of compilations has an origin too, and cached facts of another version
/// are written again instead of refused.
#[test]
fn a_run_or_a_cache_of_another_version_is_not_used() {
    let fx = Fixture::new("origin");
    fx.run(&["check"]).passes();
    let of_other_version = |f: &mut Value| f["tauten_version"] = "0.0.1".into();
    edit_json(&fx.facts().join("run.json"), of_other_version);
    fx.run(&["check", "--no-extract"])
        .refuses(1, &["run.json", "written by tauten 0.0.1"]);

    for entry in fs::read_dir(fx.facts().join("variants")).expect("cache") {
        let path = entry.expect("entry").path();
        edit_json(&path, of_other_version);
        // As the driver leaves it: Cargo must not notice the change by itself.
        let file = File::options().write(true).open(path).expect("open");
        file.set_modified(SystemTime::UNIX_EPOCH)
            .expect("set mtime");
    }
    fx.run(&["check"]).passes();
    fx.run(&["check", "--no-extract"]).passes();
}

#[test]
fn a_facts_directory_that_cannot_be_updated_is_refused() {
    let fx = Fixture::new("update");
    fx.run(&["check"]).passes();
    let run = fx.facts().join("run.json");
    fs::remove_file(&run).expect("remove the list");
    fs::create_dir(&run).expect("mkdir");
    let out = fx.run(&["check"]);
    out.refuses(1, &["cannot record the units of this run", "run.json"]);
    // And what is left of the run before is not looked at.
    assert!(!out.stderr.contains("the facts do not"), "{}", out.stderr);
    fs::remove_dir(&run).expect("rmdir");
    fx.run(&["check"]).passes();

    // Neither readable as facts nor removable as a file.
    fs::create_dir(fx.facts().join("variants/x.facts.json")).expect("mkdir");
    fx.run(&["check"])
        .refuses(1, &["cannot prepare the extraction of facts"]);
}

#[test]
fn another_driver_extracts_again() {
    let fx = Fixture::new("driver");
    let driver = fx.dir.join("driver");
    // By other programs: a file this process has open for writing cannot be run.
    let change = |program: &str, args: &[&str]| {
        let status = Command::new(program).args(args).arg(&driver).status();
        assert!(status.expect("spawn").success(), "{program}");
    };
    change("cp", &[env!("CARGO_BIN_EXE_tauten-driver")]);
    let extracts = || {
        let out = fx.run_with(".", &["check"], &driver);
        out.passes();
        out.stderr.contains("Checking")
    };
    assert!(extracts());
    assert!(!extracts());
    change("touch", &["-d", "2020-01-01"]);
    assert!(extracts(), "another time");
    change("truncate", &["-s", "+1"]);
    change("touch", &["-d", "2020-01-01"]);
    assert!(extracts(), "another size");
}

#[test]
fn lean_files_that_cannot_be_written_fail_the_run() {
    let fx = Fixture::new("lean");
    fx.write("crates/app/src/lib.rs", "pub fn g(x: u32) -> u32 { x }\n");
    fx.run(&["emit-lean", "--out-dir", "lean"]).passes();
    let file = fx.dir.join("lean/App.lean");
    fs::remove_file(&file).expect("remove the output");
    fs::create_dir(&file).expect("mkdir");
    fx.write(
        "crates/app/src/lib.rs",
        "pub fn g(x: u32) -> u32 { x + 1 }\n",
    );
    fx.run(&["emit-lean", "--out-dir", "lean"])
        .refuses(101, &["cannot emit pure Lean 4"]);
}

/// A proc macro is the one thing that can touch a source at a known moment, after
/// the compiler has read it and before the driver reads it again.
#[test]
fn a_source_that_changes_while_it_is_compiled_is_an_error() {
    for (name, action, message) in [
        (
            "edit",
            "write(f, \"pub fn other() {}\")",
            "changed while it was compiled",
        ),
        ("remove", "remove_file(f)", "again"),
    ] {
        let fx = Fixture::new(name);
        let source = fx.dir.join("crates/app/src/lib.rs");
        fx.package(
            "meddle",
            "\n[lib]\nproc-macro = true\n",
            &format!(
                "#[proc_macro]\npub fn meddle(t: proc_macro::TokenStream) -> proc_macro::TokenStream {{\n\
                 let f = {source:?};\nstd::fs::{action}.unwrap();\nt\n}}\n"
            ),
        )
        .package(
            "app",
            "\n[dependencies]\nmeddle = { path = \"../meddle\" }\n",
            "meddle::meddle! { pub fn g() {} }\n",
        );
        fx.run(&["check"]).refuses(101, &["lib.rs", message]);
    }
}

/// A file that only a proc macro reads and declares.
#[test]
fn a_file_declared_by_a_proc_macro_is_an_input() {
    let fx = Fixture::new("declared");
    let schema = fx.dir.join("schema.txt");
    fx.write("schema.txt", "one")
        .package(
            "schema",
            "\n[lib]\nproc-macro = true\n",
            &format!(
                "#![feature(proc_macro_tracked_path)]\n#[proc_macro]\n\
                 pub fn schema(t: proc_macro::TokenStream) -> proc_macro::TokenStream {{\n\
                 proc_macro::tracked::path({schema:?});\nt\n}}\n"
            ),
        )
        .package(
            "app",
            "\n[dependencies]\nschema = { path = \"../schema\" }\n",
            "schema::schema! { pub fn g() {} }\n",
        );
    fx.run(&["check"]).passes();
    fx.write("schema.txt", "two");
    fx.run(&["check", "--no-extract"])
        .refuses(1, &["app-lib.facts.json", "schema.txt", "changed"]);
}

#[test]
fn a_configuration_that_decides_nothing_is_refused() {
    let fx = Fixture::new("nothing");
    fx.run(&["check"]).passes();
    for text in [
        "",
        "# later\n",
        "[structure]\n",
        "[components]\n[effects.extern]\n",
    ] {
        fx.write("tauten.v2.toml", text);
        fx.run(&["check"])
            .refuses(2, &["tauten.v2.toml", "sets nothing", "--no-config"]);
    }
    // A file that states a default does decide something.
    fx.write("tauten.v2.toml", "[structure]\ndeny_panics = false\n");
    fx.run(&["check"]).passes();
    // Two instructions that contradict each other.
    fx.run(&["check", "--no-config"])
        .refuses(2, &["--no-config", "tauten.v2.toml", "exists"]);
}

#[test]
fn a_component_that_matches_nothing_is_refused() {
    let fx = Fixture::new("unmatched");
    fx.write(
        "crates/app/src/lib.rs",
        "pub mod api;\npub fn g() { store::f() }\n",
    )
    .write("crates/app/src/api.rs", "pub trait OnlyATrait {}\n");
    let component = |pattern: &str| {
        let text = format!("[components.app]\nmatch = [\"{pattern}\"]\neffects = []\n");
        fx.write("tauten.v2.toml", &text);
        fx.run(&["check"])
    };
    component("ap").refuses(2, &["component `app`", "\"ap\"", "matches no module"]);
    component("app::apis").refuses(2, &["component `app`", "matches no module"]);
    component("app").finds("TAU-E001", "app::g");
    // A module without any code is a module.
    component("app::api").passes();

    // Code that this run leaves out cannot be looked for.
    fx.write("crates/app/tests/cli.rs", "#[test]\nfn t() {}\n");
    component("cli").passes();
    fx.run(&["check", "--all-targets"]).passes();
}

/// Known gaps: these pass and should not. Cargo decides by the time of a file
/// whether to run a build script and to compile a dependency again, and tauten
/// does not look behind that (RFC 2027-01-01-check-fails-closed, "Limits"). A
/// change here that makes one of them fail closes a gap: update the documents.
mod known_gaps {
    use super::*;

    const SCRIPT: &str = "fn main() {\n\
        println!(\"cargo::rustc-check-cfg=cfg(writes)\");\n\
        println!(\"cargo::rerun-if-changed=build.rs\");\n\
        println!(\"cargo::rerun-if-changed=flags.txt\");\n\
        let flags = std::fs::read_to_string(\"flags.txt\").unwrap();\n\
        if flags.contains(\"writes\") { println!(\"cargo::rustc-cfg=writes\"); }\n}\n";

    fn with_build_script(name: &str) -> Fixture {
        let fx = Fixture::new(name);
        fx.write("crates/app/build.rs", SCRIPT)
            .write("crates/app/flags.txt", "")
            .write(
                "crates/app/src/lib.rs",
                "#[cfg(writes)]\npub fn g() { store::f() }\n",
            );
        fx.run(&["check"]).passes();
        fx
    }

    #[track_caller]
    fn passes_until_extracted_afresh(fx: &Fixture) {
        fx.run(&["check"]).passes();
        fs::remove_dir_all(fx.dir.join("target/tauten-v2")).expect("remove the build");
        fx.run(&["check"]).finds("TAU-E001", "app::g");
    }

    /// Two checkouts that take turns at one path with one build directory.
    #[test]
    fn a_build_script_with_an_old_time() {
        let fx = with_build_script("gap-script");
        replace_with_old_mtime(
            &fx.dir.join("crates/app/build.rs"),
            &SCRIPT.replace("contains(\"writes\")", "is_empty()"),
        );
        passes_until_extracted_afresh(&fx);
    }

    #[test]
    fn an_input_of_a_build_script_with_an_old_time() {
        let fx = with_build_script("gap-input");
        replace_with_old_mtime(&fx.dir.join("crates/app/flags.txt"), "writes");
        passes_until_extracted_afresh(&fx);
    }

    #[test]
    fn a_macro_of_an_outside_dependency_with_an_old_time() {
        let fx = Fixture::new("gap-macro");
        let lib =
            |body: &str| format!("#[macro_export]\nmacro_rules! body {{ () => {{ {body} }} }}\n");
        fx.write(
            "Cargo.toml",
            "[workspace]\nresolver = \"3\"\nmembers = [\"crates/*\"]\nexclude = [\"outside\"]\n",
        )
        .write(
            "outside/Cargo.toml",
            "[package]\nname = \"outside\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
        )
        .write("outside/src/lib.rs", &lib("()"))
        .package(
            "app",
            "\n[dependencies]\nstore = { path = \"../store\" }\noutside = { path = \"../../outside\" }\n",
            "pub fn g() { outside::body!() }\n",
        );
        fx.run(&["check"]).passes();
        replace_with_old_mtime(&fx.dir.join("outside/src/lib.rs"), &lib("store::f()"));
        passes_until_extracted_afresh(&fx);
    }

    /// With a new time, Cargo sees it; `--no-extract` does not ask Cargo.
    #[test]
    fn a_build_script_changed_before_no_extract() {
        let fx = with_build_script("gap-no-extract");
        fx.write("crates/app/flags.txt", "writes");
        fx.run(&["check", "--no-extract"]).passes();
        fx.run(&["check"]).finds("TAU-E001", "app::g");
    }
}
