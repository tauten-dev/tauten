#!/usr/bin/env bash
# The one command that checks the crates of 3.0. Runs every part, whatever fails, and ends with one line for each.
#   ./check.sh           builds and tests the workspace, in the image of the toolchain and without a network (in-image.sh), and runs
#                        stage 0, which shows that the judge is its definition (stage0/check.sh), and the laws of an example under
#                        the verifier (examples/check.sh), whose image VERUS_IMAGE names
#   ./check.sh --tests   that alone, without the control of this script
#   ./check.sh --spec    also runs spec/3.0/check.sh, which checks the design and takes much longer
# ADOPTER=<checkout> CRATE=<its kernel> also runs measure/run.sh, which reads the kernel of an adopter and holds the times against their limits.
# TAUTEN_IMAGE=none uses the tools of this machine.
set -uo pipefail
cd "$(dirname "$0")"
only=no spec=no
for a in "$@"; do
  case $a in --tests) only=yes ;; --spec) spec=yes ;; *) echo "usage: check.sh [--tests] [--spec]" >&2; exit 2 ;; esac
done

if [ "${TAUTEN_IMAGE:-}" != none ]; then
  # The image has no network: what Cargo.lock names has to be on this machine.
  cargo fetch --locked --quiet || exit 2
  red=0
  # Without it the example is red, and not passed over. Nothing here fetches an image.
  verus=${VERUS_IMAGE:-bakeoff-verus:latest}
  docker image inspect "$verus" >/dev/null 2>&1 || { echo "RED    the image of the verifier, $verus, is not on this machine"; verus=; red=1; }
  VERUS_IMAGE=$verus ./in-image.sh env TAUTEN_STAGE0=outside ./check.sh $([ $only = no ] || echo --tests) || red=1
  if [ $only = no ]; then
    # In a container of its own: the library of Lean in the image can be read by its root alone.
    if stage0/check.sh; then echo "green  stage 0"; else echo "RED    stage 0"; red=1; fi
    if [ -n "${ADOPTER:-}" ]; then
      measure/run.sh && echo "green  the kernel of an adopter, and the time" || { echo "RED    the kernel of an adopter, and the time"; red=1; }
    else
      echo "NOT RUN  the kernel of an adopter, and the time: ADOPTER and CRATE name none"
    fi
  fi
  if [ $spec = yes ]; then ../spec/3.0/check.sh || red=1; fi
  # What a container leaves as another user, the person who started it cannot remove.
  if foreign=$(find target ! -user "$(id -un)" 2>&1) && [ -z "$foreign" ]; then echo "green  nothing in target/ belongs to another user"
  else echo "RED    files in target/ belong to another user:"; echo "$foreign" | head -20; red=1; fi
  echo "v3: $([ $red = 0 ] && echo "green" || echo RED)"
  exit $red
fi

lines=() red=0
part() { # NAME COMMAND...
  local name=$1
  shift
  echo "== $name"
  if "$@"; then lines+=("green  $name"); else lines+=("RED    $name"); red=$((red + 1)); fi
}

part "build" cargo build --workspace --release --locked --quiet
part "tests" cargo test --workspace --release --locked --quiet
if [ $only = no ]; then
  example=$(date +%s)
  part "the example: laws from source to verdict" examples/check.sh
  lines[-1]+=" ($(($(date +%s) - example)) s)"
  part "control: one failing test turns this script red" tests/control.sh
  part "the pure crates are accepted by the check of the fragment" tests/fragment.sh
  part "planted faults: a test goes red for each" tests/planted.sh
  # Started by the lines above, stage 0 follows in its own container.
  [ "${TAUTEN_STAGE0:-}" = outside ] || part "stage 0" stage0/check.sh
fi

echo
printf '%s\n' "${lines[@]}"
echo "v3: $red of ${#lines[@]} parts red"
[ $red = 0 ]
