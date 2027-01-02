#!/usr/bin/env bash
# The sketch's own derive, `Data`, on the types of the second form. Its macro is run on the host, and what it writes is put in the crate, so that the
# container needs no dependency. Two forms of the implementations for the types of the library: the sketch's, and one with loops.
#   derived.sh sketch|loops       writes raw/data-NAME.txt
set -euo pipefail
cd "$(dirname "$0")"
n=$1 e=target/expand
rm -rf $e "target/data-$n"; mkdir -p $e/src "target/data-$n/crate/src"
cp crate/src/program.rs crate/src/verdict.rs $e/src/
printf 'pub mod design;\npub mod program;\npub mod verdict;\nextern crate self as tauten;\n' >$e/src/lib.rs
cat >$e/src/design.rs <<'R'
pub struct Explorer(());
pub trait Data { fn copy(&self, by: &Explorer) -> Self; }
impl<T: Clone> Data for T { fn copy(&self, _: &Explorer) -> Self { self.clone() } }
R
sed -i -e 's/, Hash)\]$/, Hash, tauten_iface_macros::Data)]/' $e/src/verdict.rs $e/src/program.rs
# Only what is written is wanted, so it does not matter that this crate does not compile.
cat >$e/Cargo.toml <<T
[package]
name = "expand"
version = "0.0.0"
edition = "2024"
[dependencies]
tauten-iface-macros = { path = "../../../../sketch/iface-macros" }
[workspace]
T
cp ../../sketch/Cargo.lock $e/
(cd $e && RUSTC_BOOTSTRAP=1 CARGO_TARGET_DIR=$PWD/../expand-target nice -n 10 cargo rustc -j 6 --offline --lib -- -Zunpretty=expanded >../expanded.rs 2>../expanded.err) || true
python3 - "$n" <<'P'
import re, sys
n = sys.argv[1]; c = f"target/data-{n}/crate/src/"
x = open("target/expanded.rs").read()
impls = re.findall(r"^    impl ::tauten::design::Data for .*?^    }\n", x, re.S | re.M)
print("implementations that the derive wrote:", len(impls))
out = {"verdict": "", "program": ""}
for i in impls:
    name = re.search(r"Data for\s+(\w+)", i).group(1)
    out["program" if name == "RunId" else "verdict"] += i.replace("::tauten::design::", "crate::data::")
for m in out:
    open(c + m + ".rs", "w").write(open(f"crate/src/{m}.rs").read() + "\n" + out[m])
open(c + "lib.rs", "w").write("pub mod data;\npub mod program;\npub mod verdict;\n")
open(c + "data.rs", "w").write(open(f"others/data-{n}.rs").read())
P
cp crate/Cargo.toml "target/data-$n/crate/"
# The trait asks for Debug and Hash, so nothing is left out here.
../a-lean/in-image.sh a2-lean ./translate.sh "target/data-$n/crate" "/work/spec/measure/a2-lean/target/data-$n" >"target/data-$n.txt" 2>&1 || true
{
  sed -E 's/\x1b\[[0-9;]*m|\[9[0-9]m|\[39m//g' "target/data-$n.txt" | grep -vE '^(Raised|Called|Re-raised) '
  f=target/data-$n/V.lean
  [ ! -f "$f" ] || { echo "without a meaning (axiom, opaque, sorry), $(wc -l <"$f") lines:"; grep -E '^ *(noncomputable )?(axiom|opaque)\b|\bsorry\b' "$f" | sed 's/^/  /' || echo "  none"; }
} >"raw/data-$n.txt"
