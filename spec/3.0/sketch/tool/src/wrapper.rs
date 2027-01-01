//! Page 10 lines 34-44, run: a product outside the library's workspace, the library with the page's `compile_error!`,
//! and a wrapper that does the one thing the page needs of it, setting `tauten_reader`.
use std::{fs, os::unix::fs::PermissionsExt, path::Path, process::Command};

fn cargo(dir: &Path, args: &[&str]) -> String {
    let o = Command::new("cargo").args(args).args(["--offline", "--quiet"]).current_dir(dir)
        .env("CARGO_TARGET_DIR", dir.join("target")).env_remove("RUSTFLAGS").output().expect("cargo runs");
    if o.status.success() { return "builds".into() }
    let text = String::from_utf8_lossy(&o.stderr).into_owned();
    text.lines().find(|l| l.contains("error")).unwrap_or("fails").into()
}

pub fn run() -> bool {
    let root = crate::built().join("sketch-wrapper");
    let _ = fs::remove_dir_all(&root);
    let write = |path: &str, text: &str| { let p = root.join(path); fs::create_dir_all(p.parent().unwrap()).unwrap(); fs::write(p, text).unwrap() };
    write("library/Cargo.toml", "[package]\nname = \"tauten\"\nversion = \"3.0.0\"\nedition = \"2024\"\n[workspace]\n");
    write("library/src/lib.rs", "#[cfg(not(tauten_reader))]\ncompile_error!(\"tauten must be built through its reader\");\n");
    write("tauten-rustc", "#!/bin/sh\nexec \"$@\" --cfg tauten_reader\n");
    fs::set_permissions(root.join("tauten-rustc"), fs::Permissions::from_mode(0o755)).unwrap();
    for (key, args) in [("rustc-workspace-wrapper", &["check"][..]), ("rustc-wrapper", &["check"]), ("rustc-wrapper", &["doc"]), ("rustc-wrapper", &["test", "--doc"])] {
        let _ = fs::remove_dir_all(root.join("product"));
        write("product/Cargo.toml", "[package]\nname = \"product\"\nversion = \"0.0.0\"\nedition = \"2024\"\n[dependencies]\ntauten = { path = \"../library\" }\n[workspace]\n");
        write("product/src/lib.rs", "//! A product.\npub fn f() {}\n");
        // An absolute path, so that Cargo does not look the wrapper up.
        write("product/.cargo/config.toml", &format!("[build]\n{key} = \"{}\"\n", root.join("tauten-rustc").display()));
        println!("{key:<24} cargo {:<11} {}", args.join(" "), cargo(&root.join("product"), args));
    }
    true
}
