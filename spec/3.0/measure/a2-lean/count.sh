#!/usr/bin/env bash
# The sizes: lines, and lines that are neither empty nor only a comment. Writes raw/sizes.txt.
set -euo pipefail
cd "$(dirname "$0")"
count() { printf '%-78s %5d %5d\n' "$1" "$(cat "${@:2}" | wc -l)" "$(cat "${@:2}" | perl -0pe 's{/-.*?-/}{}gs' | grep -cvE '^\s*(//|--|$)')"; }
p() { printf 'proof/%s.lean\n' "$@"; }
# shellcheck disable=SC2046
{
  printf '%-78s %5s %5s\n' "" lines code
  count "Rust, the crate that translates" crate/src/verdict.rs crate/src/program.rs
  sed -n '/^\/\/\/ `judge`, with the reasons for red\.$/,$p' crate/src/verdict.rs >target/fn.rs
  count "  of these, the function verdict, its helpers, and meets" target/fn.rs
  sed -n '/^\/\/\/ A set of hashes as/,/^\/\/\/ A claim is known/p' crate/src/verdict.rs | sed '$d' >target/sets.rs
  count "  of these, the sets: Hashes, checked, rising, before, within, holds" target/sets.rs
  count "Lean, generated, for the function verdict alone" target/form/Translated/Types.lean target/form/Translated/Funs.lean
  count "Lean, generated, for the whole file" proof/Translated/Types.lean proof/Translated/Funs.lean
  count "Lean by hand: models of the standard library (trusted)" /dev/null
  echo "The colour (item 3)"
  count "  what is stated: Statement.lean, with the reasons" $(p Statement)
  for f in Abstract Search Loops Verdict Equal; do count "  $f.lean" $(p $f); done
  count "  together" $(p Statement Abstract Search Loops Verdict Equal)
  count "The reasons, on top: Reasons.lean" $(p Reasons)
  count "Sorted lists, on top: that checked gives exactly them (Sorted.lean)" $(p Sorted)
  count "validate, on top: that it gives two of the conditions (Validate.lean)" $(p Validate)
  count "That the conditions can be met, and both colours reached (Names, Example, Reach)" $(p Names Example Reach)
  count "All of these" $(p Statement Abstract Search Loops Verdict Equal Reasons Sorted Validate Names Example Reach)
  count "For the four wrong copies (Unroll.lean, Wrong/)" proof/Unroll.lean proof/Wrong/*.lean
} | tee raw/sizes.txt
