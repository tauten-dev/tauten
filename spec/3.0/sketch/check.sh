#!/usr/bin/env bash
# Builds the sketch, compiles every snippet of the 3.0 pages, runs the two worked examples, and compares each outcome
# with the recorded one in `expected/`. Fails when one changed.
#   check.sh            compare
#   check.sh --update   record what is there now
#   check.sh --strict   also fail while any snippet does not compile (the state to reach)
set -euo pipefail
cd "$(dirname "$0")"
mode=${1:-}
case $mode in ""|--update|--strict) ;; *) echo "usage: check.sh [--update | --strict]" >&2; exit 2 ;; esac
export CARGO_TERM_QUIET=true
bin=../../../target/sketch/debug

nice -n 10 cargo build --workspace --all-targets
nice -n 10 cargo test --workspace >/dev/null

got=$(mktemp -d)
trap 'rm -r "$got"' EXIT
failed=0
outcome() { # name, program...
    local name=$1 status=0
    shift
    nice -n 10 "$@" >"$got/$name.txt" || status=$?
    if [ "$mode" = --update ]; then cp "$got/$name.txt" "expected/$name.txt"
    elif ! diff -u "expected/$name.txt" "$got/$name.txt"; then echo "CHANGED: $name" >&2; failed=1; fi
    if [ $status -ne 0 ]; then echo "FAILED: $name" >&2; failed=1; fi
}
outcome pages "$bin/sketch-tool" pages $([ "$mode" = --strict ] && echo --strict)
outcome rule-b "$bin/sketch-tool" rule-b
outcome cost "$bin/sketch-tool" cost
outcome wrapper "$bin/sketch-tool" wrapper
outcome pool "$bin/sketch-pool"
outcome publish "$bin/sketch-publish"
outcome tiers "$bin/sketch-cargo-tauten"
outcome stops "$bin/sketch-tool" stops

# The tables of stops in FINDINGS.md are the output of the tool.
"$bin/sketch-tool" stops --markdown | grep -v '^$' | while IFS= read -r line; do
    grep -qxF -- "$line" FINDINGS.md || { echo "FINDINGS.md lacks: $line" >&2; exit 1; }
done || failed=1

grep -E '^(rust blocks|toml blocks|items of blocks|names the)' "$got/pages.txt"
grep -E ' stops, ' "$got/stops.txt"
grep -E '^(the page|no sync)' "$got/publish.txt" | head -3
grep -E '^(free_slot|wraps|keeps)' "$got/pool.txt"
grep -E '^(together|wrapper types)' "$got/cost.txt"
[ $failed -eq 0 ] && echo "sketch: every outcome is the recorded one" || { echo "sketch: FAILED" >&2; exit 1; }
