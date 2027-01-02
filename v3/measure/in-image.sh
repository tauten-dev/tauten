#!/usr/bin/env bash
# The part of run.sh that runs in the image: three runs from nothing, and after each an edit of one file, which gets one function more.
set -euo pipefail
cargo build --workspace --release --locked --quiet
work=$PWD/target/measure tauten=$PWD/target/release/cargo-tauten
# The folder of the example names the toolchain of this machine; the image has one.
RUSTUP_TOOLCHAIN=$(basename "$(rustc --print sysroot)"); export RUSTUP_TOOLCHAIN
TIMEFORMAT=%R
check() { # FOLDER: prints the seconds. 0 and 1 are answers, and anything else is none.
  local code=0
  { time (cd "$work/$1" && "$tauten" tauten check --offline --target-dir target >"$work/$1.out" 2>"$work/$1.err") || code=$?; } 2>"$work/seconds"
  [ $code -le 1 ] || { cat "$work/$1.err" >&2; exit 1; }
  cat "$work/seconds"
}
for v in as-written with-std sketch; do check $v >/dev/null; cp "$work/$v/target/tauten/result.json" "$work/$v.json"; done
n=0
measure() { # FOLDER FILE
  for i in 1 2 3; do
    rm -rf "${work:?}/$1/target"
    load=$(cut -d' ' -f1 /proc/loadavg)
    nothing=$(check "$1")
    n=$((n + 1)); echo "#[allow(dead_code)] fn edited_$n() -> u32 { $n }" >>"$work/$1/$2"
    edit=$(check "$1")
    grep -q "edited_$n" "$work/$1/target/tauten/result.json" || { echo "the edit was not read" >&2; exit 1; }
    printf '%s\t%s\t%s\t%s\t%s\n' "$1" $i "$nothing" "$edit" "$load" >>"$work/times.tsv"
  done
}
measure as-written src/block.rs
measure sketch cargo-tauten/src/kernel.rs
