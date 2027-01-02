#!/usr/bin/env bash
# The part of run.sh that runs in the image.
set -euo pipefail
mkdir -p $CARGO_HOME && ln -s /registry $CARGO_HOME/registry
RUSTUP_TOOLCHAIN=$(basename "$(rustc --print sysroot)"); export RUSTUP_TOOLCHAIN
cd /work/m
(cd attacks/probe && cargo build --locked --offline --quiet)
export ATTACKS_RULES=new ATTACKS_CATALOG=/work/m/attacks/catalog.tsv RUSTC_WORKSPACE_WRAPPER=/work/m/attacks/probe/target/debug/probe
export RUSTFLAGS="--cfg tauten_reader -Zmir-opt-level=0" CARGO_PROFILE_DEV_OPT_LEVEL=0
for v in adopter std; do
  mkdir -p /work/m/tables out/$v && cp /work/here/adopter.tsv /work/m/tables/adopter.tsv
  rm -rf target/$v
  (cd $v/k && ATTACKS_TABLES=/work/m/tables PROBE_OUT=/work/m/out/$v cargo check --offline --quiet --target-dir /work/m/target/$v) 2>&1 | tail -20
done
rm -rf target/sketch out/sketch; mkdir -p out/sketch; cp /work/here/sketch.tsv tables/sketch.tsv; cp /work/here/sketch.tsv tables/tauten.tsv
cd /work/repo/spec/3.0/sketch
ATTACKS_TABLES=/work/m/tables PROBE_OUT=/work/m/out/sketch cargo check --locked --offline --quiet --target-dir /work/m/target/sketch \
  -p sketch-batch -p sketch-interactive -p sketch-publish -p sketch-cargo-tauten
