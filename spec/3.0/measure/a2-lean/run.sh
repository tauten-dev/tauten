#!/usr/bin/env bash
# Everything of this folder, in order. Needs the image of ../a-lean, and Spec3 built in it: (cd ../../lean && lake build).
set -euo pipefail
cd "$(dirname "$0")"
../a-lean/step.sh 2-loops; git checkout -q ../a-lean/raw; ./first-form.sh                 # the first form, once more
./form.sh form                                                                            # the second: verdict with all it calls
for t in tries/[1-4]* tries/7* tries/8*; do ./form.sh "$(basename "$t" .py)"; done        # what each change is for
for t in tries/[569]*; do ./form.sh "$(basename "$t" .py)" all; done
./form.sh file all                                                                        # the whole file, with every derive
WITHOUT=$(cat without.txt) ./form.sh file-plain all                                       # without Debug, Hash and the equality of Build
./derived.sh sketch; ./derived.sh loops                                                   # the sketch's own derive
./others.sh propagate-written propagate-while propagate-nested compare                    # the two other functions that decide
./same.sh; ./times.sh; ./wrong.sh; ./count.sh
