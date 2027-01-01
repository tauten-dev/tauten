//! What the rules cost the author of `sketch-batch`, counted from the sources. Lines are lines with code: no blank
//! line, no line that is only a comment, no test.

/// The kernel crates of the sketch, for Rule B.
pub const KERNELS: &[(&str, &[&str])] = &[
    ("sketch-batch", &["batch/src/types.rs", "batch/src/decide.rs", "batch/src/kernel.rs"]),
    ("sketch-cargo-tauten", &["cargo-tauten/src/types.rs", "cargo-tauten/src/verdict.rs", "cargo-tauten/src/kernel.rs"]),
    ("sketch-interactive", &["interactive/src/kernel.rs"]),
];

/// The code lines of a file between `// region: name` and `// end`, or of the whole file.
fn lines(file: &str, region: Option<&str>) -> usize {
    let text = std::fs::read_to_string(crate::sketch().join(file)).unwrap();
    let text = text.split("#[cfg(test)]").next().unwrap();
    let mut inside = region.is_none();
    let mut n = 0;
    for l in text.lines().map(str::trim) {
        if let Some(r) = l.strip_prefix("// region: ") { inside = region.is_none() || region == Some(r); continue }
        if l == "// end" { inside = region.is_none(); continue }
        if inside && !l.is_empty() && !l.starts_with("//") { n += 1; }
    }
    assert!(n > 0, "{file} {region:?} is empty");
    n
}
fn count(file: &str, what: &str) -> usize { std::fs::read_to_string(crate::sketch().join(file)).unwrap().matches(what).count() }

pub fn run() -> bool {
    let b = |f: &str| format!("batch/src/{f}.rs");
    println!("sketch-batch: one behaviour, written twice; `cargo test -p sketch-batch` compares the two");
    println!("{:<52} {:>7} {:>7}", "lines of code", "direct", "kernel");
    let row = |what: &str, d: usize, k: usize| println!("{what:<52} {d:>7} {k:>7}");
    let (d1, k1) = (lines(&b("direct"), Some("types")), lines(&b("types"), None));
    let (d2, k2) = (lines(&b("direct"), Some("decisions")), lines(&b("decide"), None));
    let (d3, k3) = (lines(&b("direct"), Some("arguments")), lines(&b("kernel"), Some("configure")));
    let (d4, k4) = (lines(&b("direct"), Some("effects")), lines(&b("kernel"), Some("machine")));
    row("types", d1, k1);
    row("decisions (parse, verify, render)", d2, k2);
    row("arguments, --help, --version", d3, k3);
    row("order of effects", d4, k4);
    row("together", d1 + d2 + d3 + d4, k1 + k2 + k3 + k4);
    let (refined, plain) = (count(&b("types"), "#[tauten::refined"), count(&b("types"), "#[tauten::plain"));
    println!("wrapper types that only Rule B asks for: {} ({refined} refined, {plain} plain, so {plain} relaxations)", refined + plain);
    println!("unwrapping (`.get()`, `.into_inner()`, `.0`) in decisions and machine: {}", ["decide", "kernel"].iter().map(|f| [".get()", ".into_inner()", ".0"].iter().map(|w| count(&b(f), w)).sum::<usize>()).sum::<usize>());
    let phases = std::fs::read_to_string(crate::sketch().join(b("kernel"))).unwrap();
    let phases = syn::parse_file(&phases).unwrap().items.into_iter().find_map(|i| match i { syn::Item::Enum(e) if e.ident == "Phase" => Some(e.variants.len()), _ => None }).unwrap();
    println!("effects in the direct program: {} calls in sequence; positions in the kernel's state: {phases}", count(&b("direct"), "// effect"));
    true
}
