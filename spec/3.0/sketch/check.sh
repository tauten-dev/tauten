#!/usr/bin/env bash
# Builds the sketch, compiles every snippet of the 3.0 pages, runs the two worked examples, and compares each outcome
# with the recorded one in `expected/`. Fails when one changed.
#   check.sh            compare
#   check.sh --update   record what is there now
#   check.sh --strict   also fail while a snippet does not compile as printed and is not marked `rust,elided` with
#                       every ellipsis visible, or uses a guessed name (the state to reach)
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
# One recorded file for each page with a snippet, so that two changes to two pages do not meet in a file.
"$bin/sketch-tool" pages "$got/pages" $([ "$mode" = --strict ] && echo --strict) >"$got/totals" || { echo "FAILED: pages" >&2; failed=1; }
if [ "$mode" = --update ]; then rm -rf expected/pages; cp -r "$got/pages" expected/pages
elif ! diff -ruN expected/pages "$got/pages"; then echo "CHANGED: pages" >&2; failed=1; fi
# What the draft's interfaces gave, and below it what the design's give.
both() { local a=0 b=0; "$bin/sketch-tool" "$1" || a=1; echo; "$bin/sketch-stops" "$2" || b=1; [ $a = 0 ] && [ $b = 0 ]; }
export -f both; export bin
outcome rule-b bash -c 'both rule-b rule-b'
outcome cost bash -c 'both cost cost'
outcome wrapper bash -c 'both wrapper wrapper'
outcome pool "$bin/sketch-pool"
outcome publish "$bin/sketch-publish"
outcome tiers "$bin/sketch-first-tool"
outcome stops bash -c 'both stops decisions'
outcome controls "$bin/sketch-stops" controls
outcome draft "$bin/sketch-draft-walkthrough"
outcome change "$bin/sketch-change"
outcome engines "$bin/sketch-engines"

# The tables of stops in FINDINGS.md are the output of the tool. They are about the draft; the walkthrough's stops are not in them.
"$bin/sketch-tool" stops --markdown | grep -v -e '^$' -e '^| D-' | while IFS= read -r line; do
    grep -qxF -- "$line" FINDINGS.md || { echo "FINDINGS.md lacks: $line" >&2; exit 1; }
done || failed=1

grep -E '^(rust blocks|toml blocks|items of blocks|names the|reasons| )' "$got/totals"
grep -E ' stops, |^in all' "$got/stops.txt"
grep -E '^(the page|no sync)' "$got/publish.txt" | head -3
grep -E '^(free_slot|wraps|keeps)' "$got/pool.txt"
grep -E '^(together|wrapper types)' "$got/cost.txt"
[ $failed -eq 0 ] && echo "sketch: every outcome is the recorded one. What the kernel of the skeleton does is checked by trace/check.sh, and not here" || { echo "sketch: FAILED" >&2; exit 1; }
