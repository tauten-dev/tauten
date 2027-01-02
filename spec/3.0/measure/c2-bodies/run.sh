#!/usr/bin/env bash
# Measurement C2: the probe of C, and the same with the library's bodies walked, about every function of the kernels of C.
#   ADOPTER=<checkout of the adopter> CRATE=<its kernel, below it> ./run.sh
# The adopter's crate is taken with `git archive` at COMMIT, the one of part C. Everything is written below target/, which is ignored;
# raw/ gets the counts, and no name of the adopter's.
# The probe is the one of attacks/ with ../c-fragment/probe.patch (before) and with probe.patch on top (after). No list is changed.
set -euo pipefail
cd "$(dirname "$0")"
here=$PWD repo=$(cd ../../../.. && pwd) c=$(cd ../c-fragment && pwd) COMMIT=${COMMIT:-bdd7cb3f}
mkdir -p target/work raw
WORK=$(cd target/work && pwd)
for p in c c2; do
  mkdir -p "$WORK/$p" && rm -rf "$WORK/$p/attacks/probe/src"
  git -C "$repo" archive HEAD spec/3.0/attacks spec/3.0/fragment | tar -x -C "$WORK/$p" --strip-components=2
  patch -s -d "$WORK/$p/attacks/probe/src" -p1 <"$c/probe.patch"
done
patch -s -d "$WORK/c2/attacks/probe/src" -p1 <probe.patch
for v in adopter std; do
  rm -rf "${WORK:?}/$v" && mkdir -p "$WORK/$v"
  git -C "$ADOPTER" archive "$COMMIT" "$CRATE/src" "$CRATE/Cargo.toml" | tar -x -C "$WORK/$v" --strip-components="$(tr -cd / <<<"$CRATE" | wc -c)"
  mv "$WORK/$v/$(basename "$CRATE")" "$WORK/$v/k"
  printf '[package]\nname = "adopter-kernel"\nversion = "0.0.0"\nedition = "2024"\n[workspace]\n' >"$WORK/$v/k/Cargo.toml"
done
sed -i -e '/^#!\[no_std\]/d' "$WORK/std/k/src/lib.rs"
while awk '{exit !($1>24)}' /proc/loadavg; do sleep 10; done
nice -n 10 docker run --init --rm --pull never --network none --cpus 6 --memory 12g --user "$(id -u):$(id -g)" \
  -e HOME=/tmp -e CARGO_HOME=/tmp/cargo -e CARGO_BUILD_JOBS=6 -e CARGO_TERM_COLOR=never \
  -v "$repo:/work/repo:ro" -v "$WORK:/work/m" -v "$here:/work/here:ro" -v "$c:/work/c:ro" -v "${CARGO_HOME:-$HOME/.cargo}/registry:/registry:ro" \
  "${SPEC3_IMAGE:-ghcr.io/tauten-dev/tauten-lean:v2.11.1}" bash /work/here/in-image.sh
python3 count.py "$WORK/out" >raw/counts.txt
cp "$WORK/out/times.txt" raw/times.txt
