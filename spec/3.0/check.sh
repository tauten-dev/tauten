#!/usr/bin/env bash
# Everything that checks the 3.0 design. Runs every part, whatever fails, and ends with one line for each.
#   ./check.sh            compare; fails when a part is red
#   ./check.sh --write    first record what the Lean sources state now, and fill the pages
#   ./check.sh --strict   also fail while the rewrite is not complete: a page not converted, a regression row owed, or
#                         a snippet that is not as strict mode wants it. The relational model is then searched in full, for hours
# Lean and the attacks run in the image of the toolchain (in-image.sh), the rest on this machine, Alloy too.
set -uo pipefail
cd "$(dirname "$0")"
mode=${1:-}
case $mode in "" | --write | --strict) ;; *) echo "usage: check.sh [--write | --strict]" >&2; exit 2 ;; esac
strict=()
[ "$mode" = --strict ] && strict=(--strict)
image=${SPEC3_IMAGE:-ghcr.io/tauten-dev/tauten-lean:v2.11.1}
[ "$image" = none ] && image=
lines=() red=0
part() { # name, command...
  local name=$1
  shift
  echo "== $name"
  if "$@"; then lines+=("green  $name"); else lines+=("RED    $name"); red=$((red + 1)); fi
}

if [ "$mode" = --write ]; then
  ./in-image.sh . ./check.sh --write && pages/build.sh || echo "check: writing ended with an error; the parts below say which"
fi
part "lean: the statements and their axioms" ./in-image.sh . ./check.sh
part "programs that test the rules about Rust" env ATTACKS_IMAGE="$image" attacks/run.sh
part "sketch: interfaces, snippets, examples, stops" sketch/check.sh "${strict[@]}"
part "sketch: constructs of the library under the rule" env ATTACKS_IMAGE="$image" sketch/closed/check.sh
part "sketch: what its kernels use, against the lists" env ATTACKS_IMAGE="$image" attacks/reached.sh
part "trace: one claim of the tool and one of a product" trace/check.sh
part "model: the server against the Lean text, its search and faults" model/check.sh "$([ "$mode" = --strict ] && echo --full || echo --bounded)"
part "pages: tables, blocks and words" pages/build.sh --check "${strict[@]}"
part "pages: faults planted in the tables and pages" bash -c 'cd pages && nice -n 10 cargo test --quiet --locked'
part "pages: faults planted in Lean" pages/tests/lean.sh

echo
printf '%s\n' "${lines[@]}"
echo "3.0: $red of ${#lines[@]} parts red"
[ "$red" = 0 ]
