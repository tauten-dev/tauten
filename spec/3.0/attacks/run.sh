#!/usr/bin/env bash
# Builds and runs every attack, asks the probe what the rules say, and compares both with the tables in
# attacks.d/, one for each family. Exits non-zero only if an outcome is not the recorded one.
#
#   ./run.sh                      under both sets of rules, with the pinned toolchain of rust-toolchain.toml
#   ./run.sh --rules old|new      under one: `old` is the rules of commit 7f12dd5, frozen
#   ./run.sh --bless              also rewrite accounts/ (from the old rules) and wrapper/measured.txt
#   ATTACKS_IMAGE=<image with the toolchain> ./run.sh    the same, in a container without a network
set -euo pipefail
cd "$(dirname "$0")"
here=$PWD

if [[ -n "${ATTACKS_IMAGE:-}" ]]; then
  exec docker run --init --network none --cpus 8 --memory 12g --user "$(id -u):$(id -g)" --rm \
    -e HOME=/tmp -e CARGO_HOME=/tmp/cargo -v "$here:/work/attacks" -v "$here/../fragment:/work/fragment:ro" \
    -v "$here/../status:/work/status:ro" -v "$here/../sketch/expected:/work/sketch/expected:ro" -w /work/attacks \
    "$ATTACKS_IMAGE" ./run.sh "$@"
fi

export CARGO_BUILD_JOBS="${CARGO_BUILD_JOBS:-8}" CARGO_TERM_QUIET=true
unset ATTACK_CHANNEL RUST_BACKTRACE
ulimit -c 0 # two attacks end in a signal
bless=no
rules=(old new)
while (($#)); do
  case $1 in
    --bless) bless=yes ;;
    --rules)
      case ${2:-} in old | new) rules=("$2") ;; *) echo "run.sh: --rules takes old or new" >&2; exit 2 ;; esac
      shift ;;
    *) echo "usage: run.sh [--rules old|new] [--bless]" >&2; exit 2 ;;
  esac
  shift
done
# A directory for this run alone, below the ignored target/. Builds are shared; nothing is deleted.
mkdir -p target/runs
work=$(mktemp -d "$here/target/runs/run-XXXXXX")
mkdir "$work/tmp" "$work/log"
export TMPDIR=$work/tmp # the attacks write here and nowhere else

log() { if ! nice -n 10 "$@" >"$work/log/build" 2>&1; then cat "$work/log/build" >&2; exit 2; fi; }
log cargo build --workspace --locked --offline
log cargo build --profile abort -p c-oblig-panic-abort --locked --offline
for channel in one two; do
  ATTACK_CHANNEL=$channel log cargo build -p i-build-environment --locked --offline --target-dir "target/channel-$channel"
done
(cd probe && log cargo build --locked --offline)
export ATTACKS_TABLES=$here/attacks.d ATTACKS_CATALOG=$here/catalog.tsv
export RUSTC_WORKSPACE_WRAPPER=$here/probe/target/debug/probe
for r in "${rules[@]}"; do
  export ATTACKS_RULES=$r PROBE_OUT=$work/accounts/$r
  mkdir -p "$PROBE_OUT"
  # The probe answers while it compiles, so every attack has to be compiled again.
  find corpus -name '*.rs' -exec touch {} +
  log cargo check --workspace --exclude c-oblig-panic-abort --locked --offline --target-dir target/probe
  log cargo check --profile abort -p c-oblig-panic-abort --locked --offline --target-dir target/probe
done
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

declare -A seen # what each program shows does not depend on the rules
compare() { # rules
  local r=$1 table id statement old new answer_old answer_new query needle outcome answer account said now saw
  local changed=0 breaks=0 total=0
  for table in attacks.d/*.tsv; do
    while IFS=$'\t' read -r id statement old new _ _ query answer_old answer_new _ needle; do
      [[ $id == \#* ]] && continue
      total=$((total + 1))
      if [[ $r == old ]]; then outcome=$old answer=$answer_old; else outcome=$new answer=$answer_new; fi
      [[ -n "${seen[$id]:-}" ]] || seen[$id]=$(shown "$id" "$query")
      saw=${seen[$id]}
      account=$work/accounts/$r/$id.txt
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
    done <"$table"
  done
  echo "rules $r: $total attacks, $breaks break a statement, $changed changed"
  [[ $changed == 0 ]]
}

red=0
for r in "${rules[@]}"; do compare "$r" || red=1; done

while IFS=$'\t' read -r kind name; do
  if ! grep -qF -- "| \`$kind::$name\` |" COVERAGE.md; then
    echo "CHANGED COVERAGE.md has no row for $kind::$name"
    red=1
  fi
done < <(probe/target/debug/probe --variants)

# The lists of the fragment have one line for each variant and none for anything else.
unlisted() { # the two lists
  diff <(probe/target/debug/probe --variants | sed 's/\t/::/' | sort) \
    <(cut -f1 "$@" | grep -E '^[A-Za-z]+::' | grep -v '^std::' | sort) || true
}
lists=(../fragment/constructs.tsv ../fragment/types.tsv)
while read -r side name; do
  case $side in
    '<') echo "CHANGED fragment/ has no line for $name"; red=1 ;;
    '>') echo "CHANGED fragment/ has a line for $name, which the compiler does not have, or has two"; red=1 ;;
  esac
done < <(unlisted "${lists[@]}")
# The control: without the line of one construct the same comparison is red.
grep -v '^BinOp::Offset' "${lists[0]}" >"$work/tmp/constructs.tsv"
if ! unlisted "$work/tmp/constructs.tsv" "${lists[1]}" | grep -q '^< BinOp::Offset$'; then
  echo "CHANGED a construct that is missing in fragment/ is not noticed"
  red=1
fi
./purity.sh || red=1
./lines.sh || red=1
./conditions.sh || red=1
./steps.sh || red=1
./sweep.sh || red=1

if [[ $bless == yes ]]; then
  [[ ! -d $work/accounts/old ]] || cp "$work"/accounts/old/* accounts/
  wrapper/measure.sh >wrapper/measured.txt
fi
if ! diff <(wrapper/measure.sh) wrapper/measured.txt >&2; then
  echo "CHANGED wrapper/measured.txt: Cargo applies its wrappers differently"
  red=1
fi
[[ $red == 0 ]]
