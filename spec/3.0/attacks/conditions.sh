#!/usr/bin/env bash
# Does each condition of page 3 matter, and of the form of a law on page 4? As lines.sh does for the lists of page 2: asks the probe to turn round every line of
# conditions.tsv and owned.tsv that a program of c, b, n or s meets, one at a time, without building anything again, and compares
# what follows with their last columns. The words `tried by` and `shadowed by` are those of lines.sh.
#   ATTACKS_IMAGE=<image with the toolchain> ./conditions.sh [--bless]      compare, or write the columns
# run.sh calls it without --bless. It also compares the counts with the row `conditions.tried` of ../status/P03.tsv.
set -euo pipefail
cd "$(dirname "$0")"
here=$PWD
if [[ -n "${ATTACKS_IMAGE:-}" ]]; then
  exec docker run --init --pull never --network none --cpus 6 --memory 8g --user "$(id -u):$(id -g)" --rm \
    -e HOME=/tmp -e CARGO_HOME=/tmp/cargo -v "$here:/work/attacks" -v "$here/../fragment:/work/fragment:ro" \
    -v "$here/../status:/work/status:ro" -w /work/attacks "$ATTACKS_IMAGE" ./conditions.sh "$@"
fi
export CARGO_BUILD_JOBS="${CARGO_BUILD_JOBS:-6}" CARGO_TERM_QUIET=true
mkdir -p target/runs
work=$(mktemp -d "$here/target/runs/conditions-XXXXXX")
mkdir "$work/programs"
(cd probe && nice -n 10 cargo build --locked --offline)
# The programs whose question is one of page 3, or is about the form of a law (page 4).
mapfile -t programs < <(grep -hP '\t(lib:)?(closed|brand|finished|boundary|form):' attacks.d/{c,b,n,s}.tsv | cut -f1)

ask() { # the programs and the options of Cargo
  if ! ATTACKS_LINES=1 ATTACKS_RULES=new ATTACKS_TABLES=$here/attacks.d ATTACKS_CATALOG=$here/catalog.tsv \
    PROBE_OUT=$work/programs RUSTC_WORKSPACE_WRAPPER=$here/probe/target/debug/probe \
    nice -n 10 cargo check "$@" --locked --offline --target-dir target/probe >"$work/log" 2>&1; then
    cat "$work/log" >&2
    exit 2
  fi
}
options=()
for p in "${programs[@]}"; do
  find "corpus/$p" -name '*.rs' -exec touch {} + # the probe answers while it compiles
  [[ $p == c-oblig-panic-abort ]] || options+=(-p "$p")
done
ask "${options[@]}"
ask --profile abort -p c-oblig-panic-abort

# The best that any program shows for each line: tried before shadowed, few shadows before many.
for f in "$work"/programs/*.txt; do
  awk -F'\t' -v OFS='\t' -v p="$(basename "$f" .txt)" '{
    rank = $1 == "tried" ? 0 : split($3, many, ", ")
    gsub(/condition:/, "", $3)
    gsub(/step:/, "the step of the rule ", $3)
    gsub(/owned:/, "no line for ", $3)
    print $2, rank, p == "c-oblig-one-line-each", p, $1 == "tried" ? "tried by " p : "shadowed by " $3 " in " p
  }' "$f"
done | LC_ALL=C sort -t$'\t' -k1,1 -k2,2n -k3,3n -k4,4 | awk -F'\t' -v OFS='\t' '$1 != last { print $1, $5; last = $1 }' >"$work/best"

column() { # which list, which column of the file
  awk -F'\t' -v OFS='\t' -v list="$1" -v n="$2" '
    NR == FNR { best[$1] = $2; next }
    !/^# / { $n = (list ":" $1) in best ? best[list ":" $1] : "-" }
    { print }' "$work/best" -
}
column condition 5 <conditions.tsv >"$work/conditions.tsv"
column owned 4 <owned.tsv >"$work/owned.tsv"
count() { # name, file, column
  grep -v '^# ' "$work/$2" | cut -f"$3" | awk -v name="$1" '
    /^tried/ { t++ } /^shadowed/ { s++ } /^-$/ { n++ }
    END { printf "%s: %d tried, %d shadowed, %d untried\n", name, t, s, n }'
}
if [[ "${1:-}" == --bless ]]; then cp "$work"/{conditions,owned}.tsv .; fi
red=0
for f in conditions.tsv owned.tsv; do
  diff "$f" "$work/$f" >&2 || { echo "CHANGED $f: other lines matter than it says"; red=1; }
done
said=$(awk -F'\t' '$1 == "conditions.tried" { print $5 }' ../status/P03.tsv)
while read -r line; do
  echo "$line"
  [[ $said == *"$line"* ]] || { echo "CHANGED status/P03.tsv: the row conditions.tried does not say \"$line\""; red=1; }
done < <(count conditions conditions.tsv 5; count "standard library" owned.tsv 4)
[[ $red == 0 ]]
