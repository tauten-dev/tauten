//! The library's guard as the design has it, in a product outside the library's workspace, with a wrapper that does the
//! one thing the guard needs of it.
use std::{fs, os::unix::fs::PermissionsExt, path::Path, process::Command};

fn cargo(dir: &Path, args: &[&str], flags: &str) -> String {
    let mut c = Command::new("cargo");
    c.args(args).args(["--offline", "--quiet"]).current_dir(dir).env("CARGO_TARGET_DIR", dir.join("target")).env_remove("RUSTFLAGS");
    if !flags.is_empty() { c.env("RUSTFLAGS", flags); }
    let o = c.output().expect("cargo runs");
    if o.status.success() { return "builds".into() }
    String::from_utf8_lossy(&o.stderr).lines().find(|l| l.contains("error")).unwrap_or("fails").into()
}

/// A guard, and whether the product's configuration names a documentation tool too. Each run with what it ended in.
fn runs(name: &str, guard: &str, rustdoc: bool) -> Vec<bool> {
    let root = crate::built().join(name);
    let _ = fs::remove_dir_all(&root);
    let write = |path: &str, text: &str| { let p = root.join(path); fs::create_dir_all(p.parent().unwrap()).unwrap(); fs::write(p, text).unwrap() };
    write("library/Cargo.toml", "[package]\nname = \"tauten\"\nversion = \"3.0.0\"\nedition = \"2024\"\n[workspace]\n");
    write("library/src/lib.rs", &format!("#[cfg({guard})]\ncompile_error!(\"tauten must be built through its reader\");\n"));
    for (tool, line) in [("tauten-rustc", "exec \"$@\" --cfg tauten_reader"), ("tauten-rustdoc", "exec rustdoc \"$@\" --cfg tauten_reader")] {
        write(tool, &format!("#!/bin/sh\n{line}\n"));
        fs::set_permissions(root.join(tool), fs::Permissions::from_mode(0o755)).unwrap();
    }
    let mut builds = vec![];
    for (key, args, flags) in [("rustc-wrapper", &["check"][..], ""), ("rustc-wrapper", &["build"], ""), ("rustc-wrapper", &["doc"], ""), ("rustc-wrapper", &["test", "--doc"], ""),
        ("rustc-workspace-wrapper", &["check"], ""), ("no wrapper", &["check"], ""), ("no wrapper", &["doc"], ""), ("no wrapper", &["check"], "--cfg doc")] {
        let _ = fs::remove_dir_all(root.join("product"));
        write("product/Cargo.toml", "[package]\nname = \"product\"\nversion = \"0.0.0\"\nedition = \"2024\"\n[dependencies]\ntauten = { path = \"../library\" }\n[workspace]\n");
        write("product/src/lib.rs", "//! A product.\n//! ```\n//! product::f();\n//! ```\npub fn f() {}\n");
        // An absolute path, so that Cargo does not look the wrapper up.
        let tool = |name: &str| root.join(name).display().to_string();
        let also = if rustdoc { format!("rustdoc = \"{}\"\n", tool("tauten-rustdoc")) } else { String::new() };
        if key != "no wrapper" { write("product/.cargo/config.toml", &format!("[build]\n{key} = \"{}\"\n{also}", tool("tauten-rustc"))); }
        let got = cargo(&root.join("product"), args, flags);
        println!("  {key:<24} cargo {:<11} {:<10} {got}", args.join(" "), flags);
        builds.push(got == "builds");
    }
    builds
}

pub fn run() -> bool {
    println!("the design's first guard, which lets the documentation tool through by a flag that anyone can set:");
    let by_flag = runs("sketch-guard", "not(any(tauten_reader, doc))", false);
    println!("\nthe design's guard, with a documentation tool beside the wrapper:");
    let by_tool = runs("sketch-guard-tool", "not(tauten_reader)", true);
    by_flag == [true, true, true, true, false, false, false, true] && by_tool == [true, true, true, true, false, false, false, false]
}
