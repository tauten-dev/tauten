#!/usr/bin/env bash
# Three runs of the translation of the crate of step 2-loops, in the files that the proof uses, and of the proof. Writes raw/times.txt,
# and says whether the generated files are the ones in proof/Translated.
set -euo pipefail
cd "$(dirname "$0")"
c=target/crate-2-loops
{
  for i in 1 2 3; do
    rm -rf $c/target target/split target/proof
    echo "run $i, load $(cut -d' ' -f1-3 /proc/loadavg)"
    # shellcheck disable=SC2016
    ./in-image.sh a-lean bash -c 'mkdir -p target/split; cd '$c'
      TIMEFORMAT="  charon, with the build: %R s"; time charon cargo --preset=aeneas --start-from verdict_2_loops::verdict::verdict --dest-file ../split/v.llbc -- --lib >/dev/null 2>&1
      TIMEFORMAT="  aeneas: %R s"; time aeneas -backend lean -no-progress-bar -split-files -namespace translated -subdir Translated -dest ../split ../split/v.llbc >/dev/null 2>&1' 2>&1
    for f in Types Funs; do cmp target/split/Translated/$f.lean proof/Translated/$f.lean && echo "  $f.lean: as committed"; done
    echo "  proof:"; ROOT=1 ./in-image.sh a-lean proof/build.sh 2>&1 | grep -E '^[A-Za-z/]+: [0-9.]+ s$|axioms|error|sorry' | sed 's/^/    /'
  done
} | tee raw/times.txt
