//! The reader links the compiler's own library, which lies in the toolchain that builds it.
use std::process::Command;

fn rustc(args: &[&str]) -> String {
    let rustc = std::env::var("RUSTC").expect("Cargo sets RUSTC");
    let out = Command::new(rustc).args(args).output().expect("rustc runs");
    assert!(out.status.success(), "rustc {args:?}");
    String::from_utf8(out.stdout).expect("UTF-8").trim().to_owned()
}

fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    println!("cargo:rustc-link-arg=-Wl,-rpath,{}/lib", rustc(&["--print", "sysroot"]));
}
