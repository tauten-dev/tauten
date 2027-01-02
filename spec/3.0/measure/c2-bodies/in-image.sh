#!/usr/bin/env bash
# The part of run.sh that runs in the image.
set -euo pipefail
mkdir -p $CARGO_HOME && ln -s /registry $CARGO_HOME/registry
RUSTUP_TOOLCHAIN=$(basename "$(rustc --print sysroot)"); export RUSTUP_TOOLCHAIN
m=/work/m
for p in c c2; do
  (cd $m/$p/attacks/probe && cargo build --locked --offline --quiet && cargo build --release --locked --offline --quiet)
done
mkdir -p $m/tables
cp /work/c/adopter.tsv /work/c/sketch.tsv /work/here/c2.tsv $m/tables
cp /work/c/sketch.tsv $m/tables/tauten.tsv
rm -rf $m/control && cp -r /work/here/control $m/control
export ATTACKS_RULES=new ATTACKS_TABLES=$m/tables RUSTFLAGS="--cfg tauten_reader -Zmir-opt-level=0" CARGO_PROFILE_DEV_OPT_LEVEL=0
sketch="--locked -p sketch-batch -p sketch-interactive -p sketch-publish -p sketch-cargo-tauten"

ask() { # PROBE OUT FOLDER ARGUMENTS
  export ATTACKS_CATALOG=$m/$1/attacks/catalog.tsv RUSTC_WORKSPACE_WRAPPER=$m/$1/attacks/probe/target/${profile:-release}/probe PROBE_OUT=$m/out/$2
  mkdir -p $PROBE_OUT && rm -rf $m/target
  (cd "$3" && cargo check --offline --quiet --target-dir $m/target ${4:-}) 2>$m/err || { cat $m/err >&2; exit 1; }
}
all() { # PROBE OUT
  ask $1 $2/adopter $m/adopter/k
  ask $1 $2/std $m/std/k
  ask $1 $2/sketch /work/repo/spec/3.0/sketch "$sketch"
  RUSTFLAGS="-Zcrate-attr=feature(substr_range) $RUSTFLAGS" ask $1 $2/control $m/control
}
all c before
all c2 after
C2_DROPS=silent all c2 after-drops-silent
C2_CONSTS=walked all c2 after-consts

# Beside D: the whole check from nothing, three times each.
TIMEFORMAT=%R
printf '%-34s %-8s %-28s %8s %8s %8s   %s\n' kernel reader rules "run 1" "run 2" "run 3" load
for what in "adopter-std|$m/std/k|" "cargo-tauten|/work/repo/spec/3.0/sketch|--locked -p sketch-cargo-tauten"; do
  IFS='|' read -r title folder args <<<"$what"
  for profile in release dev; do
    for p in c c2; do
      load=$(cut -d' ' -f1 /proc/loadavg) t=()
      for i in 1 2 3; do t+=("$({ time profile=${profile/dev/debug} ask $p time "$folder" "$args"; } 2>&1)"); done
      printf '%-34s %-8s %-28s %8s %8s %8s   %s\n' "$title" $profile "$([ $p = c ] && echo "part C, a line per call" || echo "the bodies are walked")" "${t[@]}" "$load"
    done
  done
done >$m/out/times.txt
