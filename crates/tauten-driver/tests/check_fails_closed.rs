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
        let out = Command::new(env!("CARGO_BIN_EXE_tauten-v2"))
            .args(args)
            .current_dir(self.dir.join(cwd))
            .env("TAUTEN_DRIVER_BIN", env!("CARGO_BIN_EXE_tauten-driver"))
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
        .refuses(2, &["--no-config", "--config"]);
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
