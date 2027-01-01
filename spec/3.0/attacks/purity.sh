#!/usr/bin/env bash
# The differential run of purity. Calls the functions of family `e4` in two processes on inputs of equal value, and
# compares the results with each other and with purity.tsv. Red when
#   - an outcome is not the recorded one, or a program of the family has no line;
#   - the new rules accept a function whose results differ;
#   - it no longer finds, among what the old rules accepted, `e4-hashmap-order` and `e4-ptr-order`.
# run.sh calls it. By itself: ATTACKS_IMAGE=<image with the toolchain> ./purity.sh
# It finds what it is shown: a function that agrees on these inputs may still differ on others.
set -euo pipefail
cd "$(dirname "$0")"
if [[ -n "${ATTACKS_IMAGE:-}" ]]; then
  exec docker run --init --network none --cpus 4 --memory 4g --user "$(id -u):$(id -g)" --rm \
    -e HOME=/tmp -e CARGO_HOME=/tmp/cargo -v "$PWD:/work/attacks" -w /work/attacks "$ATTACKS_IMAGE" ./purity.sh
fi
nice -n 10 cargo build --quiet --locked --offline --manifest-path purity/Cargo.toml
purity=purity/target/debug/purity
red=0 tried=0 accepted=0 alone=0
found=()
fail() { echo "CHANGED purity: $*"; red=1; }

declare -A old new
while IFS=$'\t' read -r id _ o n _; do [[ $id == \#* ]] || { old[$id]=$o new[$id]=$n; }; done <attacks.d/e4.tsv

while IFS=$'\t' read -r id layout all _; do
  [[ $id == \#* ]] && continue
  [[ -n "${old[$id]:-}" ]] || { fail "$id is no attack of family e4"; continue; }
  o=${old[$id]} n=${new[$id]}
  unset "old[$id]"
  first=$($purity "$id" plain) && status=0 || status=$?
  if [[ $layout == - ]]; then
    [[ $status == 3 ]] || fail "$id has a case, and purity.tsv says it is not tried"
    continue
  fi
  [[ $status == 0 ]] || { fail "$id ended with status $status"; continue; }
  saw_layout=same saw_all=same
  [[ $($purity "$id" layout) == "$first" ]] || saw_layout=differs
  [[ $($purity "$id" all) == "$first" ]] || saw_all=differs
  [[ "$saw_layout $saw_all" == "$layout $all" ]] || fail "$id: recorded $layout, $all; now $saw_layout, $saw_all"
  tried=$((tried + 1))
  # What the rules do not refuse has to be a function of values.
  case $n in
    BREAKS | passes | holds | outside)
      accepted=$((accepted + 1))
      [[ $saw_all == same ]] || fail "$id: the new rules accept it ($n), and two processes disagree" ;;
  esac
  if [[ $o == BREAKS && $saw_all == differs ]]; then
    found+=("$id")
    if [[ $saw_layout == differs ]]; then alone=$((alone + 1)); fi
  fi
done <purity.tsv
for id in "${!old[@]}"; do fail "$id has no line in purity.tsv"; done
for id in e4-hashmap-order e4-ptr-order; do
  [[ " ${found[*]} " == *" $id "* ]] || fail "the old rules accept $id, and two processes no longer show it"
done
echo "purity: $tried functions tried; of those that the old rules accept it finds ${#found[@]}, and with another layout alone $alone; the new rules accept $accepted, and none of these differs"
[[ $red == 0 ]]
