//! The kernel program and the direct one have the same output, status and ledger.
use sketch_batch::decide::sign;
use std::{fs, path::{Path, PathBuf}, process::Command};

fn repo(name: &str, claims: &[(&str, String)]) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(dir.join("claims/deep/er")).unwrap();
    fs::write(dir.join("policy.txt"), "allow ann s1\nallow bob s2\n").unwrap();
    for (path, text) in claims { fs::write(dir.join("claims").join(path), text).unwrap(); }
    dir
}
fn signed(key: &str, secret: &str, body: &str) -> String { format!("key {key}\nsig {:x}\n{body}", sign(secret, body)) }

fn run(program: &str, dir: &Path, args: &[&str]) -> (Option<i32>, String, String, Option<Vec<u8>>) {
    let _ = fs::remove_file(dir.join("ledger.txt"));
    let o = Command::new(program).args(args).current_dir(dir).output().unwrap();
    (o.status.code(), String::from_utf8(o.stdout).unwrap(), String::from_utf8(o.stderr).unwrap(), fs::read(dir.join("ledger.txt")).ok())
}
fn both(dir: &Path, args: &[&str]) -> (Option<i32>, String, String, Option<Vec<u8>>) {
    let kernel = run(env!("CARGO_BIN_EXE_sketch-batch"), dir, args);
    assert_eq!(kernel, run(env!("CARGO_BIN_EXE_sketch-batch-direct"), dir, args), "{args:?}");
    kernel
}

#[test]
fn the_two_programs_agree() {
    let good = repo("good", &[("a.claim", signed("ann", "s1", "x")), ("deep/er/b.claim", signed("bob", "s2", "y")), ("note", "no claim".into())]);
    assert_eq!(both(&good, &["check"]).0, Some(0));
    assert_eq!(both(&good, &["check", "--quiet"]).1, "");
    assert_eq!(both(&good, &["--help"]).0, Some(0));
    assert_eq!(both(&good, &["--version"]).1, "batch 0.0.0\n");
    for bad in [&["--policy"][..], &["what"], &[], &["check", "--policy", "none.txt"], &["check", "--policy", "no/such.txt"]] { assert_eq!(both(&good, bad).0, Some(2)); }

    let mixed = repo("mixed", &[("a.claim", signed("ann", "s2", "x")), ("b.claim", signed("eve", "s1", "x")), ("c.claim", "??".into()), ("deep/d.claim", signed("bob", "s2", "ok"))]);
    let (code, out, _, ledger) = both(&mixed, &["check"]);
    assert_eq!((code, out.as_str()), (Some(1), "4 claims, 1 accepted\n"));
    assert_eq!(String::from_utf8(ledger.unwrap()).unwrap(), "BadSignature claims/a.claim\nUnknownKey claims/b.claim\nMalformed claims/c.claim\nAccepted claims/deep/d.claim\n");
    fs::write(mixed.join("policy.txt"), "allow ann s1\nallow ann s2\n").unwrap();
    assert_eq!(both(&mixed, &["check"]).2, "policy: a key is allowed twice\n");
    // From elsewhere: a repository and a policy that arguments name.
    let good = good.to_str().unwrap();
    assert_eq!(both(&mixed, &["--repo", good, "check", "--policy", &format!("{good}/policy.txt")]).1, "2 claims, 2 accepted\n");
}

/// A new publication does not touch a file that a killed run left under the first name it would use.
#[test]
fn a_leftover_is_neither_used_nor_removed() {
    let dir = repo("leftover", &[("a.claim", signed("ann", "s1", "x"))]);
    fs::write(dir.join("ledger.txt.tauten-0"), "half of a").unwrap();
    let (code, .., ledger) = run(env!("CARGO_BIN_EXE_sketch-batch"), &dir, &["check"]);
    assert_eq!((code, ledger.unwrap().as_slice()), (Some(0), &b"Accepted claims/a.claim\n"[..]));
    assert_eq!(fs::read(dir.join("ledger.txt.tauten-0")).unwrap(), b"half of a");
    assert!(!dir.join("ledger.txt.tauten-1").exists());
}
