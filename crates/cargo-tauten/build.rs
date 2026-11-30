//! Records the commit `cargo-tauten` was built from, when it was built from
//! a checkout of the tauten repository, as `TAUTEN_REVISION` (the
//! `tool.revision` of a proof record). A build from a published crate has
//! none.

use std::path::Path;
use std::process::Command;

fn main() {
    let manifest = std::env::var("CARGO_MANIFEST_DIR").unwrap_or_default();
    let dir = Path::new(&manifest);
    // Only the repository's own checkout: `<repo>/crates/cargo-tauten` with
    // `<repo>/.git` beside `crates`, never an enclosing project's.
    let repo = dir.parent().and_then(Path::parent);
    let Some(repo) = repo.filter(|r| r.join(".git").exists()) else {
        return;
    };
    println!(
        "cargo:rerun-if-changed={}",
        repo.join(".git").join("logs").join("HEAD").display()
    );
    let output = Command::new("git")
        .args(["rev-parse", "--short=12", "HEAD"])
        .current_dir(repo)
        .output();
    if let Ok(output) = output
        && output.status.success()
        && let Ok(text) = String::from_utf8(output.stdout)
    {
        let revision = text.trim();
        if !revision.is_empty() {
            println!("cargo:rustc-env=TAUTEN_REVISION={revision}");
        }
    }
}
