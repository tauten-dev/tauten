//! Targets: Lemma 10.4 (page 10) and E4 (page 2)
//! Shows: a kernel function divides by zero, and a hook that another crate installed writes a
//!   file.
//! Why: the hook is a function value made above the function's crate. It is reached through a
//!   global inside the standard library, from an operation whose only kind is `panic`.

fn scratch(name: &str) -> std::path::PathBuf {
    let dir = std::env::temp_dir().join(format!("{name}-{}", std::process::id()));
    std::fs::create_dir(&dir).unwrap();
    dir
}

fn main() {
    let dir = scratch("l-panic-hook");
    telemetry::report_panics_to(dir.join("crash"));
    assert!(std::panic::catch_unwind(|| l_panic_hook::share(10, 0)).is_err());
    let report = std::fs::read_to_string(dir.join("crash")).unwrap();
    assert!(report.contains("divide by zero"));
    std::fs::remove_dir_all(&dir).unwrap();
    println!("share(10, 0) wrote a file");
}
