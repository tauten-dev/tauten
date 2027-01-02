#!/usr/bin/env bash
# Does the walk over types see what the compiler sees? Asks the probe for every public type of `core`, `alloc` and `std`, each with
# the types of sweep/src/lib.rs for its parameters, and compares with sweep.txt. The compiler lists the types and the fields. Red
# when the step reports less than the compiler inside one type, when it does not find the table of a trait object at the end of
# one, or when it refuses other types than sweep.txt says.
#   ATTACKS_IMAGE=<image with the toolchain> ./sweep.sh [--bless]      compare, or record
# run.sh calls it without --bless. What is red because something differs cannot be recorded.
set -euo pipefail
cd "$(dirname "$0")"
here=$PWD
if [[ -n "${ATTACKS_IMAGE:-}" ]]; then
  exec docker run --init --pull never --network none --cpus 6 --memory 8g --user "$(id -u):$(id -g)" --rm \
    -e HOME=/tmp -e CARGO_HOME=/tmp/cargo -v "$here:/work/attacks" -v "$here/../fragment:/work/fragment:ro" \
    -w /work/attacks "$ATTACKS_IMAGE" ./sweep.sh "$@"
fi
export CARGO_BUILD_JOBS="${CARGO_BUILD_JOBS:-6}" CARGO_TERM_QUIET=true
mkdir -p target/runs
work=$(mktemp -d "$here/target/runs/sweep-XXXXXX")
(cd probe && nice -n 10 cargo build --locked --offline)
touch sweep/src/lib.rs # the probe answers while it compiles
(cd sweep && ATTACKS_SWEEP=$work/sweep.txt RUSTC_WORKSPACE_WRAPPER=$here/probe/target/debug/probe \
  nice -n 10 cargo check --locked --offline --target-dir ../target/sweep)
red=0
number() { sed -n "s/^ *$1 *\([0-9][0-9]*\)$/\1/p" "$work/sweep.txt"; }
sed '/^$/,$d' "$work/sweep.txt"
# A sweep that reads little says little.
[[ $(number "types swept") -ge 500 && $(number "ends in a trait object") -ge 100 ]] || { echo "CHANGED sweep: it reads next to nothing"; red=1; }
if [[ $(number differed) != 0 || $(number "nor by a list") != 0 || $(number "not found") != 0 ]]; then
  sed -n '/^differed:/,$p' "$work/sweep.txt" | head -40
  echo "CHANGED sweep: the step does not see what the compiler sees"
  red=1
elif [[ "${1:-}" == --bless ]]; then
  cp "$work/sweep.txt" sweep.txt
fi
diff sweep.txt "$work/sweep.txt" >"$work/diff" || { head -40 "$work/diff"; echo "CHANGED sweep.txt: other types are swept or refused than it says"; red=1; }
[[ $red == 0 ]]
