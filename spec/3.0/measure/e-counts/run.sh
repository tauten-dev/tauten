#!/usr/bin/env bash
# Measurement E: what the answers of the adopter's functions are made of, and where a bare value comes in.
#   WORK=<the folder of c-fragment/run.sh, after it ran> ./run.sh
set -euo pipefail
cd "$(dirname "$0")"
here=$PWD
WORK=$(cd "$WORK" && pwd)
rm -rf "$WORK/e" && mkdir -p "$WORK/e/answers" "$WORK/e/raw-values" raw
cp -r "$WORK/attacks" "$WORK/fragment" "$WORK/e/" && rm -rf "$WORK/e/attacks/probe/target"
patch -s -d "$WORK/e/attacks/probe/src" -p1 <answers.patch
while awk '{exit !($1>24)}' /proc/loadavg; do sleep 10; done
nice -n 10 docker run --init --rm --pull never --network none --cpus 6 --memory 12g --user "$(id -u):$(id -g)" \
  -e HOME=/tmp -e CARGO_HOME=/tmp -e CARGO_BUILD_JOBS=6 -e CARGO_TERM_COLOR=never \
  -v "$WORK:/work/m" -v "$here:/work/here:ro" -v "${CARGO_HOME:-$HOME/.cargo}/registry:/registry:ro" \
  "${SPEC3_IMAGE:-ghcr.io/tauten-dev/tauten-lean:v2.11.1}" bash -euo pipefail -c '
    ln -s /registry $CARGO_HOME/registry; RUSTUP_TOOLCHAIN=$(basename "$(rustc --print sysroot)"); export RUSTUP_TOOLCHAIN
    cd /work/m/e/attacks/probe && cargo build --offline --locked --quiet
    export ATTACKS_RULES=new ATTACKS_CATALOG=/work/m/attacks/catalog.tsv RUSTC_WORKSPACE_WRAPPER=$PWD/target/debug/probe RUSTFLAGS="--cfg tauten_reader -Zmir-opt-level=0"
    for q in answers raw-values; do
      mkdir -p /work/m/e/t-$q && cp /work/here/$q.tsv /work/m/e/t-$q/adopter.tsv
      (cd /work/m/std/k && ATTACKS_TABLES=/work/m/e/t-$q PROBE_OUT=/work/m/e/$q cargo check --offline --quiet --target-dir /work/m/e/target-$q)
    done'
python3 count.py "$WORK/e" | tee raw/counts.txt
