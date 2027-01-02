//! What has to be true of a build before anything is said of its kernels.
use crate::owed::Fault;
use tauten_facts::{CrateId, Facts};

/// The crates in the program of a kernel that are neither of the standard library nor another kernel of the same run, by the
/// compiler's own identity of a crate: whatever brought it there, also a flag that Cargo does not know the meaning of.
pub fn not_a_leaf(kernels: &[&Facts]) -> Vec<Fault> {
    let own = |f: &&Facts| f.crates.first().map(|c| c.id);
    let known: Vec<u64> = kernels.iter().filter_map(own).collect();
    let mut found = vec![];
    for f in kernels {
        for c in f.header.beside.iter().map(|c: &CrateId| &f.crates[c.index()]).filter(|c| !known.contains(&c.id)) {
            let text = format!("the kernel `{}` has the crate `{}` in its program, which is no kernel of this run: a kernel depends on the standard library and on other kernels only", f.header.package, c.name);
            found.push(Fault { at: None, text });
        }
    }
    found
}

/// Why nothing that an engine shows holds of this build.
pub fn not_judged(f: &Facts) -> Vec<Fault> {
    let (b, mut why) = (&f.header.build, vec![]);
    if !b.overflow_checks {
        why.push("is built without overflow checks, and the verifier reasons about a program that panics there: set `overflow-checks = true` in the profile".to_owned());
    }
    if !["unwind", "abort"].contains(&b.panic.as_str()) {
        why.push(format!("is built with the panic strategy `{}`, in which a check may have no effect", b.panic));
    }
    why.into_iter().map(|why| Fault { at: None, text: format!("the kernel `{}` {why}", f.header.package) }).collect()
}
