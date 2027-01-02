#!/usr/bin/env bash
# Is the second form still the sketch's? The sketch's own tests of verdict.rs, with its texts and sets made into hashes and sorted lists.
# Writes raw/same.txt.
set -euo pipefail
cd "$(dirname "$0")"
c=target/same; rm -rf $c; mkdir -p $c; cp -r crate/Cargo.toml crate/src $c/
python3 - ../../sketch/iface/src/design/verdict.rs $c <<'P'
import re, sys
t = open(sys.argv[1]).read(); t = t[t.index("#[cfg(test)]"):]
def sub(a, b, n=None):
    global t
    assert t.count(a) == n if n else t.count(a) > 0, (t.count(a), a)
    t = t.replace(a, b)
sub("use crate::design::program::RunId;", """use crate::program::RunId;
    fn name(text: &str) -> Hash256 { let mut b = [0; 32]; b[..text.len()].copy_from_slice(text.as_bytes()); Hash256(b) }
    fn set(mut list: Vec<Hash256>) -> Hashes { list.sort_by(|a, b| a.0.cmp(&b.0)); Hashes::checked(list).unwrap() }""")
t = re.sub(r'(kind|subject|statement|toolchain|target|profile): ("\w+")\.into\(\)', r"\1: name(\2)", t)
sub("BTreeSet::new()", "set(vec![])")
t = re.sub(r"bases: \[(Base::\w+)\]\.into\(\)", r"bases: vec![\1]", t)
sub("Coverage::Replayed(n.iter().map(|n| Hash256([*n; 32])).collect())", "Coverage::Replayed(set(n.iter().map(|n| Hash256([*n; 32])).collect()))")
sub('["solver".to_owned()].into()', 'set(vec![name("solver")])')
sub("all.iter().map(|a| (*a).into()).collect()", "set(all.iter().map(|a| name(a)).collect())")
sub("Coverage::Replayed([Hash256([1; 32])].into())", "Coverage::Replayed(set(vec![Hash256([1; 32])]))")
t = t.rstrip()[:-1] + """    /// Of this form only.
    #[test]
    fn a_set_rises() {
        let of = |l: &[u8]| Hashes::checked(l.iter().map(|n| Hash256([*n; 32])).collect()).is_some();
        assert!(of(&[]) && of(&[1]) && of(&[1, 2, 9]) && !of(&[1, 1]) && !of(&[2, 1]) && !of(&[1, 3, 2]));
    }
}
"""
open(sys.argv[2] + "/src/verdict.rs", "a").write("\n" + t)
open(sys.argv[2] + "/src/program.rs", "a").write("#[cfg(test)]\nimpl RunId { pub fn numbered(n: u8) -> RunId { RunId([n; 16]) } }\n")
P
(cd $c && CARGO_TARGET_DIR=$PWD/../same-target nice -n 10 cargo test -j 6 --offline --lib 2>&1) | grep -E '^test |^error|test result' -A4 | grep -vE '^--|^$' | tee raw/same.txt
