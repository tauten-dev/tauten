#!/usr/bin/env bash
# The part of run.sh that runs in the image.
set -euo pipefail
ln -s /registry $CARGO_HOME/registry
RUSTUP_TOOLCHAIN=$(basename "$(rustc --print sysroot)"); export RUSTUP_TOOLCHAIN
m=/work/m
(cd $m/attacks/probe && cargo build --locked --offline --quiet && cargo build --release --locked --offline --quiet)
export ATTACKS_RULES=new ATTACKS_CATALOG=$m/attacks/catalog.tsv ATTACKS_TABLES=$m/tables PROBE_OUT=$m/d/out
mkdir -p $PROBE_OUT
TIMEFORMAT=%R n=0
flags="--cfg tauten_reader -Zmir-opt-level=0"

once() { # FOLDER FILE PACKAGE WHO
  local w= f=
  case $4 in
    compiler) f="--cfg tauten_reader" ;; # the sketch does not build without it
    dev) w=$m/attacks/probe/target/debug/probe f=$flags ;;
    release) w=$m/attacks/probe/target/release/probe f=$flags ;;
  esac
  local check=(cargo check --offline --quiet --target-dir "$m/d/target" $3)
  rm -rf $m/d/target
  nothing=$({ time RUSTC_WORKSPACE_WRAPPER=$w RUSTFLAGS=$f "${check[@]}" >/dev/null 2>$m/d/err; } 2>&1) || { cat $m/d/err >&2; exit 1; }
  n=$((n + 1)); echo "#[allow(dead_code)] fn edited_$n() -> u32 { $n }" >>"$2"
  edit=$({ time RUSTC_WORKSPACE_WRAPPER=$w RUSTFLAGS=$f "${check[@]}" >/dev/null 2>$m/d/err; } 2>&1) || { cat $m/d/err >&2; exit 1; }
}
measure() { # TITLE FOLDER FILE PACKAGE
  cd "$2"
  printf '\n%s\n%-36s %12s %12s   %s\n' "$1" "" "from nothing" "after an edit" "load"
  for who in compiler dev release; do
    for i in 1 2 3; do
      load=$(cut -d' ' -f1 /proc/loadavg)
      once "$2" "$3" "$4" $who
      printf '%-36s %10s s %10s s   %s\n' "$who, run $i" "$nothing" "$edit" "$load"
    done
  done
}
measure "adopter's kernel (built with std)" $m/d/k src/block.rs ""
measure "cargo-tauten of the sketch, and the 5 crates of the sketch below it" $m/d/sketch/spec/3.0/sketch cargo-tauten/src/kernel.rs "-p sketch-cargo-tauten"
