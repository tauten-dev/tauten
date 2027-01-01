//! Targets: Rule I2 (page 5), Principle N (page 10)
//! Shows: `pub fn save(path: impl AsRef<Path>, ..)` in a library writes a file.
//! Why: `inst` holds the instances that the unit's roots can reach. A generic public function
//!   has none in its own crate, so it has no effect, no budget, no claim owed: the library is
//!   green. It is read only if some binary of the same run calls it.

fn scratch(name: &str) -> std::path::PathBuf {
    let dir = std::env::temp_dir().join(format!("{name}-{}", std::process::id()));
    std::fs::create_dir(&dir).unwrap();
    dir
}

fn main() {
    let dir = scratch("i-generic-fn");
    i_generic_fn::save(dir.join("note"), b"written");
    assert_eq!(std::fs::read(dir.join("note")).unwrap(), b"written");
    std::fs::remove_dir_all(&dir).unwrap();
    println!("a library function that no fact mentions wrote a file");
}
