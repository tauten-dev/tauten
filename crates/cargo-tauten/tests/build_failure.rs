//! A failed build must not retire baseline entries from the failed crate (#143).
#[cfg(test)]
mod build_failure {
    use std::{fs, path::Path, process::Command};

    #[test]
    fn partial_compiler_output_cannot_replace_a_baseline() {
        let root = Path::new(env!("CARGO_TARGET_TMPDIR")).join("partial-build");
        for name in ["healthy", "needs-tool"] {
            let dir = root.join(name);
            fs::create_dir_all(dir.join("src")).expect("fixture");
            fs::write(dir.join("Cargo.toml"), format!(
                "[package]\nname='{name}'\nversion='0.1.0'\nedition='2024'\n[package.metadata.tauten]\ntier='edge'\n"
            )).expect("crate");
            fs::write(dir.join("src/lib.rs"),
                "//! Example.\n/// Drop a result.\npub fn forget() { let _ = std::fs::remove_file(\"x\"); }\n").expect("lib");
        }
        fs::write(root.join("Cargo.toml"), "[workspace]\nresolver='3'\nmembers=['healthy','needs-tool']\n[profile.release]\noverflow-checks=true\n").expect("workspace");
        fs::write(
            root.join("needs-tool/build.rs"),
            r#"fn main() {
            println!("cargo:rerun-if-env-changed=TAUTEN_TEST_PREREQ");
            if std::env::var_os("TAUTEN_TEST_PREREQ").is_none() { std::process::exit(1); }
        }"#,
        )
        .expect("build script");
        let invoke = |args: &[&str], ready: bool| {
            let mut command = Command::new(env!("CARGO_BIN_EXE_cargo-tauten"));
            command
                .current_dir(&root)
                .arg("tauten")
                .args(args)
                .env_remove("TAUTEN_TEST_PREREQ");
            if ready {
                command.env("TAUTEN_TEST_PREREQ", "yes");
            }
            command.output().expect("tauten")
        };
        let first = invoke(&["baseline", "--allow-increase"], true);
        assert!(first.status.success(), "{first:?}");
        let path = root.join("tauten-baseline.json");
        let old = fs::read_to_string(&path).expect("baseline");
        assert!(
            old.contains("healthy") && old.contains("needs-tool"),
            "{old}"
        );
        for args in [
            vec!["check"],
            vec!["baseline"],
            vec!["baseline", "--allow-increase"],
        ] {
            let fail = invoke(&args, false);
            let err = String::from_utf8_lossy(&fail.stderr);
            assert!(
                !fail.status.success()
                    && err.contains("needs-tool")
                    && err.contains("not all crates were checked"),
                "{fail:?}"
            );
            assert_eq!(fs::read_to_string(&path).expect("baseline"), old);
        }
        assert!(invoke(&["check"], true).status.success());
    }
}
