//! Runs the command on a workspace, as a person does, and reads what it wrote.
#![allow(dead_code)] // each test takes a part of it
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::{env, fs};
use tauten_rules::{Answer, Duties, Fault, Judged, State, Unit};

pub struct Ran {
    pub code: i32,
    pub out: String,
    pub err: String,
    /// The answer and the kernels of `result.json`, if it was written.
    pub result: Option<(Answer, Vec<Unit>)>,
    /// What each unit owes, and what is wrong in the manifest.
    pub owed: Vec<Duties>,
    pub manifest: Vec<Fault>,
    /// Of each build that was judged the artifacts, the hash and the answer. What is above is that of all of them.
    pub builds: Vec<(Vec<String>, String, Answer)>,
}

/// What a workspace has to say for a kernel in it to be judged.
pub const CHECKED: &str = "[profile.release]\noverflow-checks = true\n";

impl Ran {
    pub fn functions(&self) -> impl Iterator<Item = &Judged> {
        self.result.as_ref().unwrap_or_else(|| panic!("no result: {}{}", self.out, self.err)).1.iter().flat_map(|u| &u.functions)
    }
    /// The one function with this name.
    pub fn function(&self, name: &str) -> &Judged {
        let all: Vec<_> = self.functions().filter(|f| last(&f.definition) == name).collect();
        assert_eq!(all.len(), 1, "functions with the name {name}");
        all[0]
    }
    /// Whether the function with this name owes a law, and how that stands.
    pub fn state(&self, name: &str) -> Option<&State> { self.owed.iter().flat_map(|d| &d.owes).find(|o| o.name == name).map(|o| &o.state) }
    /// What is said of a mark or a waiver that is none.
    pub fn faults(&self) -> Vec<&str> { self.owed.iter().flat_map(|d| &d.faults).chain(&self.manifest).map(|f| f.text.as_str()).collect() }
    pub fn answer(&self) -> &Answer { &self.result.as_ref().unwrap_or_else(|| panic!("no result: {}{}", self.out, self.err)).0 }
}

pub fn last(definition: &str) -> &str { definition.rsplit("::").next().unwrap_or(definition) }

/// A directory of this test alone, empty.
pub fn directory(name: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
    if dir.exists() {
        fs::remove_dir_all(&dir).unwrap();
    }
    fs::create_dir_all(&dir).unwrap();
    dir
}

/// Files by their path.
pub fn write(dir: &Path, files: &[(&str, &str)]) {
    for (path, text) in files {
        let path = dir.join(path);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, text).unwrap();
    }
}

pub fn check(dir: &Path) -> Ran { check_with(dir, &[]) }

pub fn check_with(dir: &Path, variables: &[(&str, &str)]) -> Ran {
    let program = env!("CARGO_BIN_EXE_cargo-tauten");
    let reader = Path::new(program).with_file_name("tauten-reader");
    assert!(reader.exists(), "{} is not built; `cargo build --workspace` with the same profile builds it", reader.display());
    // The variables that Cargo sets for a test are not those of a person.
    let mut command = Command::new(program);
    for (name, _) in env::vars().filter(|(n, _)| n.starts_with("CARGO_PKG") || n.starts_with("CARGO_MANIFEST") || n == "CARGO_PRIMARY_PACKAGE") {
        command.env_remove(name);
    }
    let out = command.args(["tauten", "check", "--offline"]).envs(variables.iter().copied()).current_dir(dir).output().unwrap();
    let (mut owed, mut manifest, mut builds) = (vec![], vec![], vec![]);
    let result = fs::read_to_string(dir.join("target/tauten/result.json")).ok().map(|text| {
        let all: BTreeMap<String, serde_json::Value> = serde_json::from_str(&text).unwrap();
        assert_eq!(all["format"], 4);
        let mut kernels: Vec<Unit> = vec![];
        for b in all["builds"].as_array().unwrap() {
            kernels.extend(serde_json::from_value::<Vec<Unit>>(b["kernels"].clone()).unwrap());
            owed.extend(serde_json::from_value::<Vec<Duties>>(b["owed"].clone()).unwrap());
            manifest.extend(serde_json::from_value::<Vec<Fault>>(b["manifest"].clone()).unwrap());
            builds.push((serde_json::from_value(b["artifacts"].clone()).unwrap(), b["hash"].as_str().unwrap().to_owned(), serde_json::from_value(b["answer"].clone()).unwrap()));
        }
        (serde_json::from_value(all["answer"].clone()).unwrap(), kernels)
    });
    let text = |bytes: &[u8]| String::from_utf8(bytes.to_vec()).unwrap();
    Ran { code: out.status.code().unwrap(), out: text(&out.stdout), err: text(&out.stderr), result, owed, manifest, builds }
}

/// What the reader prints when it is called by hand.
pub fn reader(arguments: &[&str]) -> String {
    let out = Command::new(Path::new(env!("CARGO_BIN_EXE_cargo-tauten")).with_file_name("tauten-reader")).args(arguments).output().unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    String::from_utf8(out.stdout).unwrap()
}

/// The top of the repository.
pub fn repository() -> PathBuf { Path::new(env!("CARGO_MANIFEST_DIR")).join("../../..").canonicalize().unwrap() }

/// Compares with a file in `v3/recorded/`, or writes it while TAUTEN_BLESS is set.
pub fn recorded(name: &str, now: &str) {
    let file = repository().join("v3/recorded").join(name);
    if env::var_os("TAUTEN_BLESS").is_some() {
        fs::create_dir_all(file.parent().unwrap()).unwrap();
        fs::write(&file, now).unwrap();
    }
    let before = fs::read_to_string(&file).unwrap_or_else(|e| panic!("{}: {e}", file.display()));
    assert!(before == now, "{} says something else. Now:\n{now}", file.display());
}

pub fn copy(from: &Path, to: &Path) {
    fs::create_dir_all(to).unwrap();
    for entry in fs::read_dir(from).unwrap() {
        let entry = entry.unwrap();
        if entry.file_type().unwrap().is_dir() {
            if entry.file_name() != "target" {
                copy(&entry.path(), &to.join(entry.file_name()));
            }
        } else {
            fs::copy(entry.path(), to.join(entry.file_name())).unwrap();
        }
    }
}
