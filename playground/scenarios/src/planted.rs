//! The tool under test for the ship trial (#112): the shipped `cargo-tauten`
//! and a build with the two historical defects planted.
//!
//! The planted defects are not in the shipped crates, behind no feature,
//! cfg or environment variable there. They are text patches applied to a
//! copy of the source tree, built in its own target directory (a shared one
//! would mix the copy's crates with the real ones: Cargo names a workspace
//! member's artifacts by its path relative to the workspace). Only in the
//! copy is each defect switched by `TAUTEN_PLANT`, as the queue example's
//! modes are by `QUEUE_MODE`. A release build of the repository cannot
//! contain a defect because the repository does not. A patch that no longer
//! applies (the code moved) fails the trial's build loudly, never silently
//! plants nothing.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

/// A historical defect of ship-level reuse, planted in the copy.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Planted {
    /// Before #79: a claim's `lean:` inputs are the declarations of the one
    /// extracted file its function is in, not the whole translation.
    PerFileClosure,
    /// Before #80: a mutant with no known definition is fingerprinted as the
    /// empty text, so it is reused as if bound.
    EmptyMutantFingerprint,
    /// A wrong narrowing of #94 (the mention rule without its field-notation
    /// rule): `x.f` binds nothing it is only a suffix of.
    FieldNotationUnbound,
    /// A wrong narrowing of #92 (the import cone without downward imports):
    /// what the files that import a changed file themselves import is not
    /// bound.
    ConeWithoutImports,
}

impl Planted {
    /// The variable that switches this defect on, and its value.
    #[must_use]
    pub const fn switch(self) -> (&'static str, &'static str) {
        match self {
            Self::PerFileClosure => ("TAUTEN_PLANT", "pre79"),
            Self::EmptyMutantFingerprint => ("TAUTEN_PLANT", "pre80"),
            Self::FieldNotationUnbound => ("TAUTEN_PLANT", "nofield"),
            Self::ConeWithoutImports => ("TAUTEN_PLANT", "nodown"),
        }
    }
}

const FILE: &str = "crates/tauten-check/src/proofs/inputs.rs";
const SWITCHED: &str = "std::env::var(\"TAUTEN_PLANT\").as_deref() == Ok(";

/// Each patch: text that occurs once in [`FILE`], and its replacement.
fn patches() -> [(String, String); 4] {
    [
        (
            "    for name in index.reach(roots) {\n        out.insert(format!(\"lean:{name}\"), index.print(name));\n    }\n".to_string(),
            format!("    let home: BTreeSet<String> = sources\n        .extracted\n        .values()\n        .map(|t| declarations(t))\n        .find(|d| function.is_some_and(|f| d.contains_key(f)))\n        .map(|d| d.into_keys().collect())\n        .unwrap_or_default();\n    let per_file = {SWITCHED}\"pre79\");\n    for name in index.reach(roots) {{\n        if !per_file || home.contains(name) {{\n            out.insert(format!(\"lean:{{name}}\"), index.print(name));\n        }}\n    }}\n"),
        ),
        (
            "                out.insert(\n                    format!(\"{UNBOUND}mutant:{mutant}\"),\n                    \"definition not found\".to_owned(),\n                );\n".to_string(),
            format!("                if {SWITCHED}\"pre80\") {{\n                    out.insert(format!(\"mutant:{{mutant}}\"), print(mutant, \"\"));\n                }} else {{\n                    out.insert(\n                        format!(\"{{UNBOUND}}mutant:{{mutant}}\"),\n                        \"definition not found\".to_owned(),\n                    );\n                }}\n"),
        ),
        (
            "        let qualified = !token.field && self.namespaces.contains(first);\n        if !qualified {\n".to_string(),
            format!("        let qualified = !token.field && self.namespaces.contains(first);\n        if !qualified && !({SWITCHED}\"nofield\")) {{\n"),
        ),
        (
            "            if cone.insert(path.clone()) {\n                todo.extend(self.edges(&path)?);\n            }\n        }\n        Some(cone)".to_string(),
            format!("            if cone.insert(path.clone()) && !({SWITCHED}\"nodown\")) {{\n                todo.extend(self.edges(&path)?);\n            }}\n        }}\n        Some(cone)"),
        ),
    ]
}

/// The repository root.
#[must_use]
pub fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

/// The seed project the trial generates around.
#[must_use]
pub fn fixture_dir() -> PathBuf {
    repo_root().join("fixtures/proofs-subsume")
}

/// Where builds go: the caller's `CARGO_TARGET_DIR`, else the repository's.
#[must_use]
pub fn target_dir() -> PathBuf {
    std::env::var_os("CARGO_TARGET_DIR").map_or_else(|| repo_root().join("target"), PathBuf::from)
}

fn build(manifest: &Path, target: &Path, binary: &str) -> Result<PathBuf, String> {
    let out = Command::new("cargo")
        .args([
            "build",
            "--locked",
            "--quiet",
            "-p",
            "cargo-tauten",
            "--manifest-path",
        ])
        .arg(manifest)
        .arg("--target-dir")
        .arg(target)
        .output()
        .map_err(|e| format!("cargo: {e}"))?;
    if !out.status.success() {
        return Err(String::from_utf8_lossy(&out.stderr).into_owned());
    }
    let path = target.join("debug").join(binary);
    if path.is_file() {
        Ok(path)
    } else {
        Err(format!("{} was not built", path.display()))
    }
}

/// The shipped `cargo-tauten`, built from the repository.
///
/// # Errors
/// The build's error.
pub fn shipped() -> Result<PathBuf, String> {
    build(
        &repo_root().join("Cargo.toml"),
        &target_dir(),
        "cargo-tauten",
    )
}

fn copy_tree(from: &Path, to: &Path) -> Result<(), String> {
    fs::create_dir_all(to).map_err(|e| e.to_string())?;
    for entry in fs::read_dir(from).map_err(|e| e.to_string())? {
        let entry = entry.map_err(|e| e.to_string())?;
        let name = entry.file_name();
        if name == "target" || name == "tests" {
            continue;
        }
        let dest = to.join(&name);
        if entry.file_type().map_err(|e| e.to_string())?.is_dir() {
            copy_tree(&entry.path(), &dest)?;
        } else {
            write_if_changed(&dest, &fs::read(entry.path()).map_err(|e| e.to_string())?)?;
        }
    }
    Ok(())
}

/// Keep the file's time when its bytes are the same, so a rebuild reuses
/// what it can.
fn write_if_changed(path: &Path, bytes: &[u8]) -> Result<(), String> {
    if fs::read(path).ok().as_deref() == Some(bytes) {
        return Ok(());
    }
    if let Some(dir) = path.parent() {
        fs::create_dir_all(dir).map_err(|e| e.to_string())?;
    }
    fs::write(path, bytes).map_err(|e| e.to_string())
}

/// A `cargo-tauten` with both defects planted (each switched by
/// [`Planted::switch`]), built from a patched copy of the workspace kept
/// under the target directory.
///
/// # Errors
/// A patch that does not apply exactly once, or the build's error.
pub fn planted() -> Result<PathBuf, String> {
    let root = repo_root();
    let base = target_dir().join("tauten-planted");
    let copy = base.join("src");
    for top in ["Cargo.toml", "Cargo.lock", "rust-toolchain.toml"] {
        write_if_changed(
            &copy.join(top),
            &fs::read(root.join(top)).map_err(|e| e.to_string())?,
        )?;
    }
    copy_tree(&root.join("crates"), &copy.join("crates"))?;
    let path = copy.join(FILE);
    let mut text = fs::read_to_string(&path).map_err(|e| e.to_string())?;
    for (before, after) in patches() {
        if text.matches(before.as_str()).count() != 1 {
            return Err(format!(
                "{FILE}: a planted-defect patch does not apply exactly once"
            ));
        }
        text = text.replacen(before.as_str(), &after, 1);
    }
    write_if_changed(&path, text.as_bytes())?;
    build(
        &copy.join("Cargo.toml"),
        &base.join("target"),
        "cargo-tauten",
    )
}
