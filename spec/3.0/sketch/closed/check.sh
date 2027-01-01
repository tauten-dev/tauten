#!/usr/bin/env bash
# Asks the rule of page 3 (../../attacks/probe) about the library's vector with a brand, and about a refined type that is
# data, each as it is now and as it was. Compares with expected.txt.
#   ATTACKS_IMAGE=<image with the toolchain> ./check.sh [--update]
# The crates that the macros are built with come from Cargo's registry on this machine, as for ../../attacks/reached.sh.
set -euo pipefail
cd "$(dirname "$0")"
if [[ -n "${ATTACKS_IMAGE:-}" ]]; then
  repo=$(cd ../../../.. && pwd)
  exec docker run --init --pull never --network none --cpus 6 --memory 12g --user "$(id -u):$(id -g)" --rm \
    -e HOME=/tmp -e CARGO_HOME=/tmp/cargo -v "$repo:/work/repo" \
    -v "${CARGO_HOME:-$HOME/.cargo}/registry:/registry:ro" -w /work/repo/spec/3.0/sketch/closed \
    "$ATTACKS_IMAGE" bash -c 'mkdir -p $CARGO_HOME && ln -s /registry $CARGO_HOME/registry && exec ./check.sh "$@"' _ "$@"
fi
attacks=$(cd ../../attacks && pwd)
export CARGO_BUILD_JOBS="${CARGO_BUILD_JOBS:-6}" CARGO_TERM_QUIET=true
RUSTUP_TOOLCHAIN=$(cd "$attacks" && basename "$(rustc --print sysroot)") # and not the one that the sketch names
export RUSTUP_TOOLCHAIN ATTACKS_RULES=new RUSTC_WORKSPACE_WRAPPER=$attacks/probe/target/debug/probe
export RUSTFLAGS="--cfg tauten_reader -Zmir-opt-level=0" CARGO_PROFILE_DEV_OPT_LEVEL=0
mkdir -p "$attacks/target/runs"
out=$(mktemp -d "$attacks/target/runs/closed-XXXXXX")
(cd "$attacks/probe" && nice -n 10 cargo build --locked --offline)

ask() { # words, package, query
  printf '%s\t-\t-\t-\t-\t-\tlib:%s\t-\t-\t-\t-\n' "$2" "$3" >"$out/${2%%-*}.tsv"
  # The probe answers while it compiles.
  rm -rf "$attacks/target/closed"/debug/{build,.fingerprint}/"$2"{,-*} "$out/$2.txt"
  (cd .. && ATTACKS_TABLES=$out PROBE_OUT=$out nice -n 10 cargo check --locked --offline --target-dir "$attacks/target/closed" -p "$2" >"$out/log" 2>&1) || { cat "$out/log" >&2; exit 2; }
  echo "  $1: $(sed -n 's/^answer  //p' "$out/$2.txt")"
}
{
  echo "may anything but a type's own functions make or change a value, and can one of these stop half way:"
  ask "the vector with a brand, before" sketch-closed brand:OldVec+OldBrand+OldId+with_old_brand:new,push
  ask "the vector with a brand, now" tauten-iface brand:BrandedVec+Brand+Id+with_brand:new,push
  ask "a refined type that is data, before" sketch-closed closed:OldLevel:try_new
  ask "a refined type that is data, now" sketch-closed closed:Level:try_new,lit
} >"$out/closed"
if [[ "${1:-}" == --update ]]; then cp "$out/closed" expected.txt; fi
diff -u expected.txt "$out/closed" || { echo "CHANGED: sketch/closed/expected.txt" >&2; exit 1; }
cat expected.txt
