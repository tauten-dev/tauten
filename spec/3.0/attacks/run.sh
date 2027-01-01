#!/usr/bin/env bash
# Builds and runs every attack, asks the probe what the page's rules say, and compares both with
# attacks.tsv. Prints one line per attack; exits non-zero only if an outcome is not the recorded one.
#
#   ./run.sh            with the pinned toolchain of rust-toolchain.toml
#   ./run.sh --bless    also rewrite accounts/ and wrapper/measured.txt from this run
#   ATTACKS_IMAGE=<image with the toolchain> ./run.sh    the same, in a container without a network
set -euo pipefail
cd "$(dirname "$0")"
here=$PWD

if [[ -n "${ATTACKS_IMAGE:-}" ]]; then
  exec docker run --init --network none --cpus 8 --memory 12g --user "$(id -u):$(id -g)" --rm \
    -e HOME=/tmp -e CARGO_HOME=/tmp/cargo -v "$here:/work/attacks" -w /work/attacks \
    "$ATTACKS_IMAGE" ./run.sh "$@"
fi

export CARGO_BUILD_JOBS="${CARGO_BUILD_JOBS:-8}" CARGO_TERM_QUIET=true
unset ATTACK_CHANNEL RUST_BACKTRACE
ulimit -c 0 # two attacks end in a signal
bless=no
[[ "${1:-}" == --bless ]] && bless=yes
# A directory for this run alone, below the ignored target/. Builds are shared; nothing is deleted.
mkdir -p target/runs
work=$(mktemp -d "$here/target/runs/run-XXXXXX")
mkdir "$work/tmp" "$work/accounts" "$work/log"
export TMPDIR=$work/tmp # the attacks write here and nowhere else

log() { if ! nice -n 10 "$@" >"$work/log/build" 2>&1; then cat "$work/log/build" >&2; exit 2; fi; }
log cargo build --workspace --locked --offline
log cargo build --profile abort -p c-oblig-panic-abort --locked --offline
for channel in one two; do
  ATTACK_CHANNEL=$channel log cargo build -p i-build-environment --locked --offline --target-dir "target/channel-$channel"
done
(cd probe && log cargo build --locked --offline)
export ATTACKS_TSV=$here/attacks.tsv ATTACKS_CATALOG=$here/catalog.tsv PROBE_OUT=$work/accounts
# The probe answers while it compiles, so every attack has to be compiled again.
find corpus -name '*.rs' -exec touch {} +
export RUSTC_WORKSPACE_WRAPPER=$here/probe/target/debug/probe
log cargo check --workspace --exclude c-oblig-panic-abort --locked --offline --target-dir target/probe
log cargo check --profile abort -p c-oblig-panic-abort --locked --offline --target-dir target/probe
unset RUSTC_WORKSPACE_WRAPPER

# What the program shows: yes, no, or the compiler's error code for a program it refuses.
shown() {
  local id=$1 query=$2 binary=target/debug/$1
  case $id in
    c-oblig-panic-abort) binary=target/abort/$id ;;
    i-build-environment)
      if [[ "$(target/channel-one/debug/$id)" != "$(target/channel-two/debug/$id)" ]]; then echo yes; else echo no; fi
      return ;;
  esac
  if [[ $query == rustc ]]; then
    rustc --edition 2024 --emit=metadata -o "$work/tmp/refused" "refused/$id.rs" >"$work/log/$id" 2>&1 && echo compiles
    sed -n 's/^error\[\(E[0-9]*\)\].*/\1/p' "$work/log/$id" | sort -u | paste -sd,
    return
  fi
  if (cd "$work/tmp" && timeout 60 "$here/$binary") >"$work/log/$id" 2>&1; then echo yes; else echo no; fi
}

changed=0 breaks=0 total=0
while IFS=$'\t' read -r id statement outcome origin rank query answer _ needle; do
  [[ $id == \#* ]] && continue
  total=$((total + 1))
  saw=$(shown "$id" "$query")
  account=$work/accounts/$id.txt
  said=$(sed -n 's/^answer  //p' "$account" 2>/dev/null || true)
  if [[ $query == rustc ]]; then
    if [[ $saw == "$answer" ]]; then now=refused; else now="the compiler says '$saw' and not '$answer'"; fi
  elif [[ $said != "$answer" ]]; then
    now="the rules answer '$said' and not '$answer'"
  elif [[ $needle != - ]] && ! grep -qF -- "$needle" "$account"; then
    now="the compiled form no longer has '$needle'"
  elif [[ $outcome == holds ]]; then
    if [[ $saw == no ]] && grep -q '^not shown' "$work/log/$id"; then now=holds; else now="the program shows a violation or fails"; fi
  elif [[ $saw == yes ]]; then
    now=$outcome
  else
    now="the program does not show it"
  fi
  if [[ $now != "$outcome" ]]; then
    echo "CHANGED $id: recorded $outcome; now $now"
    changed=$((changed + 1))
  elif [[ $outcome == BREAKS ]]; then
    echo "BREAKS  $id: $statement"
    breaks=$((breaks + 1))
  else
    echo "failed  $id: $statement ($outcome)"
  fi
done <attacks.tsv

while IFS=$'\t' read -r kind name; do
  if ! grep -qF -- "| \`$kind::$name\` |" COVERAGE.md; then
    echo "CHANGED COVERAGE.md has no row for $kind::$name"
    changed=$((changed + 1))
  fi
done < <(probe/target/debug/probe --variants)

if [[ $bless == yes ]]; then
  mkdir -p accounts && cp "$work"/accounts/* accounts/
  wrapper/measure.sh >wrapper/measured.txt
fi
if ! diff <(wrapper/measure.sh) wrapper/measured.txt >&2; then
  echo "CHANGED wrapper/measured.txt: Cargo applies its wrappers differently"
  changed=$((changed + 1))
fi
echo "$total attacks, $breaks break a statement, $changed changed"
[[ $changed == 0 ]]
