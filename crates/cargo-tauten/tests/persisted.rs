//! The lock on the shape of persisted types (#113, TAU-R005) end to end, on
//! `fixtures/persisted` (accept) and `fixtures/rej-persisted` (reject).

#[cfg(test)]
mod persisted {
    use std::fs;
    use std::path::{Path, PathBuf};
    use std::process::{Command, Output};

    fn fixtures(name: &str) -> PathBuf {
        Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../fixtures")
            .join(name)
    }

    fn tauten(args: &[&str], root: &Path) -> Output {
        Command::new(env!("CARGO_BIN_EXE_cargo-tauten"))
            .arg("tauten")
            .args(args)
            .arg("--manifest-path")
            .arg(root.join("Cargo.toml"))
            .output()
            .expect("run cargo-tauten")
    }

    fn copy(from: &Path, to: &Path) {
        fs::create_dir_all(to).expect("mkdir");
        for entry in fs::read_dir(from).expect("read dir") {
            let entry = entry.expect("entry");
            let name = entry.file_name();
            if name == "target" {
                continue;
            }
            if entry.file_type().expect("type").is_dir() {
                copy(&entry.path(), &to.join(&name));
            } else {
                fs::copy(entry.path(), to.join(&name)).expect("copy");
            }
        }
    }

    fn scratch(fixture: &str, name: &str) -> PathBuf {
        let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("persisted-{name}"));
        let _ = fs::remove_dir_all(&dir);
        copy(&fixtures(fixture), &dir);
        dir
    }

    /// The TAU-R005 messages of a structure-only check, and its exit code.
    fn r005(root: &Path) -> (Vec<String>, Option<i32>) {
        let output = tauten(&["check", "--structure-only", "--format", "json"], root);
        let messages = String::from_utf8_lossy(&output.stdout)
            .lines()
            .filter_map(|l| serde_json::from_str::<serde_json::Value>(l).ok())
            .filter(|d| d["id"] == "TAU-R005")
            .map(|d| {
                assert_eq!(d["severity"], "error");
                d["message"].as_str().unwrap_or("").to_owned()
            })
            .collect();
        (messages, output.status.code())
    }

    fn lock(root: &Path) -> String {
        fs::read_to_string(root.join("tauten-persisted.lock")).expect("lock")
    }

    fn edit(root: &Path, file: &str, from: &str, to: &str) {
        let path = root.join(file);
        let text = fs::read_to_string(&path).expect("read");
        assert!(text.contains(from), "{from}");
        fs::write(path, text.replace(from, to)).expect("write");
    }

    const LIB: &str = "store/src/lib.rs";

    fn accept(root: &Path, disposition: &str) -> Output {
        tauten(
            &[
                "persisted",
                "--accept",
                "receipt",
                "--disposition",
                disposition,
                "--reason",
                "0.2 reads 0.1 receipts through upgrade",
                "--evidence",
                "store/tests/corpus.rs",
            ],
            root,
        )
    }

    #[test]
    fn the_reject_fixture_is_one_finding_and_the_accept_fixture_none() {
        let (messages, code) = r005(&fixtures("rej-persisted"));
        assert_eq!(code, Some(1));
        assert_eq!(messages.len(), 1, "{messages:?}");
        assert!(
            messages[0].contains("`receipt` changed since it was locked"),
            "{messages:?}"
        );
        assert!(
            messages[0].contains("item:store/src/lib.rs::Receipt"),
            "{messages:?}"
        );
        let human = tauten(&["check", "--structure-only"], &fixtures("rej-persisted"));
        let text = String::from_utf8_lossy(&human.stdout);
        assert!(text.contains("error[TAU-R005]"), "{text}");
        // A workspace-scope finding names no crate.
        assert!(
            text.contains("--> tauten-persisted.lock (workspace)"),
            "{text}"
        );
        let (messages, code) = r005(&fixtures("persisted"));
        assert_eq!((messages.len(), code), (0, Some(0)));
        // Both ways to read the declarations agree: status is the exit code.
        assert_eq!(
            tauten(&["persisted"], &fixtures("persisted")).status.code(),
            Some(0)
        );
        let status = tauten(&["persisted"], &fixtures("rej-persisted"));
        assert_eq!(status.status.code(), Some(1));
        assert!(String::from_utf8_lossy(&status.stdout).contains("receipt: changed"));
    }

    #[test]
    fn accept_clears_the_finding_and_appends_history() {
        let root = scratch("rej-persisted", "accept");
        let output = accept(&root, "migrated");
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        let (messages, code) = r005(&root);
        assert_eq!((messages.len(), code), (0, Some(0)));
        let text = lock(&root);
        let value: serde_json::Value = serde_json::from_str(&text).expect("json");
        let history = value["entries"][0]["history"].as_array().expect("history");
        assert_eq!(history.len(), 2);
        assert_eq!(history[1]["disposition"], "migrated");
        assert_eq!(history[1]["moved"][0], "item:store/src/lib.rs::Receipt");
        assert_eq!(
            history[1]["reason"],
            "0.2 reads 0.1 receipts through upgrade"
        );
        assert_eq!(history[1]["evidence"][0], "store/tests/corpus.rs");
        // Accepting again is refused: the entry no longer changed.
        let again = accept(&root, "rewritten");
        assert!(!again.status.success());
        assert_eq!(lock(&root), text);
    }

    #[test]
    fn accept_on_an_unchanged_entry_is_refused_and_writes_nothing() {
        let root = scratch("persisted", "unchanged");
        let before = lock(&root);
        let output = accept(&root, "identical");
        assert!(!output.status.success());
        assert!(String::from_utf8_lossy(&output.stderr).contains("did not change"));
        assert_eq!(lock(&root), before);
        // A reason is required.
        let bare = tauten(
            &[
                "persisted",
                "--accept",
                "receipt",
                "--disposition",
                "identical",
            ],
            &root,
        );
        assert!(!bare.status.success());
        assert_eq!(lock(&root), before);
    }

    #[test]
    fn record_locks_new_entries_and_refuses_while_one_changed() {
        let root = scratch("persisted", "record");
        fs::remove_file(root.join("tauten-persisted.lock")).expect("rm");
        let (messages, code) = r005(&root);
        assert_eq!((messages.len(), code), (1, Some(1)));
        assert!(
            messages[0].contains("declared and not locked"),
            "{messages:?}"
        );
        let output = tauten(&["persisted", "--record"], &root);
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        let (messages, _) = r005(&root);
        assert!(messages.is_empty(), "{messages:?}");
        // A changed entry refuses --record, and the file is not touched.
        let before = lock(&root);
        edit(&root, LIB, "pub id: u64,", "pub id: u32,");
        let refused = tauten(&["persisted", "--record"], &root);
        assert!(!refused.status.success());
        assert!(String::from_utf8_lossy(&refused.stderr).contains("`receipt` changed"));
        assert_eq!(lock(&root), before);
    }

    #[test]
    fn formatting_docs_and_bodies_do_not_move_the_shape() {
        let root = scratch("persisted", "benign");
        edit(&root, LIB, "/// The id.", "/// The identifier, reworded.");
        edit(&root, LIB, "receipt.id\n", "receipt.id.saturating_add(0)\n");
        edit(&root, LIB, "pub id: u64", "pub  id :  u64");
        let (messages, code) = r005(&root);
        assert_eq!((messages.len(), code), (0, Some(0)), "{messages:?}");
    }

    #[test]
    fn a_hand_replaced_fingerprint_is_a_finding() {
        let root = scratch("rej-persisted", "hand");
        // Replace the locked fingerprint by the current one, with no history.
        let status = tauten(&["persisted"], &root);
        assert_eq!(status.status.code(), Some(1));
        let mut value: serde_json::Value = serde_json::from_str(&lock(&root)).expect("json");
        let current = {
            let scan = scratch("rej-persisted", "hand-scan");
            assert!(accept(&scan, "rewritten").status.success());
            let accepted: serde_json::Value = serde_json::from_str(&lock(&scan)).expect("json");
            accepted["entries"][0]["inputs"].clone()
        };
        value["entries"][0]["inputs"] = current;
        fs::write(root.join("tauten-persisted.lock"), value.to_string()).expect("write");
        let (messages, code) = r005(&root);
        assert_eq!(code, Some(1));
        assert!(
            messages[0].contains("does not hold the shape of its last recorded step"),
            "{messages:?}"
        );
    }

    #[test]
    fn a_removed_declaration_needs_retired() {
        let root = scratch("persisted", "retired");
        let manifest = fs::read_to_string(root.join("Cargo.toml")).expect("read");
        let cut = manifest.find("[[workspace.metadata").expect("entry");
        fs::write(root.join("Cargo.toml"), &manifest[..cut]).expect("write");
        let (messages, code) = r005(&root);
        assert_eq!(code, Some(1));
        assert!(messages[0].contains("no longer declared"), "{messages:?}");
        assert!(!tauten(&["persisted", "--record"], &root).status.success());
        assert!(!accept(&root, "migrated").status.success());
        assert!(accept(&root, "retired").status.success());
        let (messages, code) = r005(&root);
        assert_eq!((messages.len(), code), (0, Some(0)));
        assert!(lock(&root).contains("\"retired\""));
    }

    #[test]
    fn a_file_that_cannot_be_parsed_or_an_item_not_found_is_a_finding() {
        let root = scratch("persisted", "unreadable");
        fs::write(root.join(LIB), "pub struct Receipt {").expect("write");
        let (messages, code) = r005(&root);
        assert_eq!(code, Some(1));
        assert_eq!(messages.len(), 1);
        assert!(messages[0].contains("cannot be parsed"), "{messages:?}");
        assert!(!tauten(&["persisted", "--record"], &root).status.success());
        let missing = scratch("persisted", "missing");
        edit(&missing, LIB, "pub struct Receipt", "pub struct Renamed");
        let (messages, _) = r005(&missing);
        assert!(
            messages[0].contains("`Receipt` is not found"),
            "{messages:?}"
        );
    }

    #[test]
    fn a_newer_lock_is_refused_by_name_and_no_declaration_means_no_finding() {
        let root = scratch("persisted", "newer");
        let text = lock(&root).replace("\"version\": 1", "\"version\": 2");
        fs::write(root.join("tauten-persisted.lock"), text).expect("write");
        let output = tauten(&["check", "--structure-only"], &root);
        assert_eq!(output.status.code(), Some(2));
        assert!(String::from_utf8_lossy(&output.stderr).contains("newer tauten"));
        // Nothing declared, no lock: no finding and the verb says so.
        let bare = scratch("persisted", "bare");
        fs::remove_file(bare.join("tauten-persisted.lock")).expect("rm");
        let manifest = fs::read_to_string(bare.join("Cargo.toml")).expect("read");
        let cut = manifest.find("[[workspace.metadata").expect("entry");
        fs::write(bare.join("Cargo.toml"), &manifest[..cut]).expect("write");
        let (messages, code) = r005(&bare);
        assert_eq!((messages.len(), code), (0, Some(0)));
        let status = tauten(&["persisted"], &bare);
        assert_eq!(status.status.code(), Some(0));
    }

    #[test]
    fn a_package_run_lists_the_rule_as_not_run() {
        let root = fixtures("rej-persisted");
        let output = tauten(&["check", "--structure-only", "--package", "store"], &root);
        let text = format!(
            "{}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        assert!(!text.contains("error[TAU-R005]"), "{text}");
        assert!(text.contains("TAU-R005"), "{text}");
    }
}
