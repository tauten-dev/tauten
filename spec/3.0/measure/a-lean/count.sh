#!/usr/bin/env bash
# The sizes: lines, and lines that are neither empty nor only a comment. Writes raw/sizes.txt.
set -euo pipefail
cd "$(dirname "$0")"
count() { printf '%-62s %5d %5d\n' "$1" "$(cat "${@:2}" | wc -l)" "$(cat "${@:2}" | perl -0pe 's{/-.*?-/}{}gs' | grep -cvE '^\s*(//|--|$)')"; }
{
  printf '%-62s %5s %5s\n' "" lines code
  count "Rust, verdict.rs and program.rs of the sketch as they are" as-is/src/verdict.rs as-is/src/program.rs
  sed -n '/^\/\/\/ `judge`, with the reasons for red\.$/,$p' as-is/src/verdict.rs >target/fn.rs
  count "  of these, the function verdict (and meets)" target/fn.rs
  count "Rust, the crate that translates" target/crate-2-loops/src/verdict.rs target/crate-2-loops/src/program.rs
  count "  of these, the function verdict, its helpers, and meets" steps/2-loops.rs
  count "Lean, generated" proof/Translated/Types.lean proof/Translated/Funs.lean
  count "Lean by hand: models of the standard library (trusted)" proof/Translated/TypesExternal.lean proof/Translated/FunsExternal.lean
  count "Lean by hand: the proof" proof/Abstract.lean proof/Loops.lean proof/Verdict.lean proof/Equal.lean
  for f in Abstract Loops Verdict Equal; do count "  $f.lean" proof/$f.lean; done
  count "Lean by hand: that there is a numbering (Names.lean)" proof/Names.lean
} | tee raw/sizes.txt
