#!/usr/bin/env bash
# Does each line of the fragment matter? Asks the probe to turn every line round that a program of e4, i, l or s asks, one at
# a time and without building anything again, and compares what follows with the last columns of the lists:
#   tried by PROGRAM                turned round alone, the line changes the new answer about the program
#   shadowed by LINES in PROGRAM    alone it does not; with these other lines loosened it does
#   -                               nothing shows that the line matters
# A line that refuses is loosened, also where it has a condition; a line that allows is made to refuse. In types.tsv each
# of the two answers is a line of its own. A line of traits.tsv that is checked elsewhere says where, and that has to be there.
#   ATTACKS_IMAGE=<image with the toolchain> ./lines.sh [--bless]      compare, or write the columns and the counts
# run.sh calls it without --bless. It also compares the counts with the row `lists.tried` of ../status/P02.tsv.
set -euo pipefail
cd "$(dirname "$0")"
here=$PWD
if [[ -n "${ATTACKS_IMAGE:-}" ]]; then
  exec docker run --init --pull never --network none --cpus 6 --memory 8g --user "$(id -u):$(id -g)" --rm \
    -e HOME=/tmp -e CARGO_HOME=/tmp/cargo -v "$here:/work/attacks" -v "$here/../fragment:/work/fragment" \
    -v "$here/../status:/work/status:ro" -v "$here/../sketch/expected:/work/sketch/expected:ro" -w /work/attacks "$ATTACKS_IMAGE" ./lines.sh "$@"
fi
export CARGO_BUILD_JOBS="${CARGO_BUILD_JOBS:-6}" CARGO_TERM_QUIET=true
mkdir -p target/runs
work=$(mktemp -d "$here/target/runs/lines-XXXXXX")
mkdir "$work/fragment"
(cd probe && nice -n 10 cargo build --locked --offline)
programs=()
for p in corpus/{e4,i,l,s}-*; do programs+=(-p "${p#corpus/}"); done

ask() { # the folder with the lists, the folder for what the programs say
  mkdir "$2"
  find corpus/{e4,i,l,s}-* -name '*.rs' -exec touch {} + # the probe answers while it compiles
  if ! ATTACKS_LINES=1 ATTACKS_FRAGMENT=$1 ATTACKS_RULES=new ATTACKS_TABLES=$here/attacks.d ATTACKS_CATALOG=$here/catalog.tsv \
    PROBE_OUT=$2 RUSTC_WORKSPACE_WRAPPER=$here/probe/target/debug/probe \
    nice -n 10 cargo check "${programs[@]}" --locked --offline --target-dir target/probe >"$work/log" 2>&1; then
    cat "$work/log" >&2
    exit 2
  fi
}

# The best that any program shows for each line: tried before shadowed, few shadows before many. The program that was
# written for single lines is named only where no other will do.
best() { # the folder with what the programs say
  for f in "$1"/*.txt; do
    p=$(basename "$f" .txt)
    awk -F'\t' -v OFS='\t' -v p="$p" '{
    rank = $1 == "tried" ? 0 : split($3, many, ", ")
    gsub(/(construct|data|body|item):/, "", $3)
    gsub(/entry:/, "no entry for ", $3)
    print $2, rank, p == "e4-one-line-each", p, $1 == "tried" ? "tried by " p : "shadowed by " $3 " in " p
  }' "$f"
  done | LC_ALL=C sort -t$'\t' -k1,1 -k2,2n -k3,3n -k4,4 | awk -F'\t' -v OFS='\t' '$1 != last { print $1, $5; last = $1 }'
}
ask "$here/../fragment" "$work/programs"
best "$work/programs" >"$work/best"

column() { # which list, which column of the file
  awk -F'\t' -v OFS='\t' -v list="$1" -v n="$2" '
    NR == FNR { best[$1] = $2; next }
    !/^#/ { $n = (list ":" $1) in best ? best[list ":" $1] : "-" }
    { print }' "$work/best" -
}
column construct 5 <../fragment/constructs.tsv >"$work/fragment/constructs.tsv"
column data 5 <../fragment/types.tsv | column body 6 >"$work/fragment/types.tsv"
column item 6 <../fragment/items.tsv >"$work/fragment/items.tsv"
# A line with `see` keeps it, if what it names is there and is itself checked. `missing` notices otherwise.
missing() { # the file: every line whose reference does not hold
  local trait how
  while IFS=$'\t' read -r trait _ _ _ how; do
    case $how in
      "see condition "*) awk -F'\t' -v n="${how#see condition }" '$1 == n && $5 != "-" { f = 1 } END { exit !f }' conditions.tsv ;;
      "see line "*) awk -F'\t' -v n="${how#see line }" '{ split(n, p, " of ") } $1 == p[1] && $0 ~ /\t(tried by|probe\t)/ { f = 1 } END { exit !f }' "$work/fragment/${how##* }" ;;
      "see run "*) grep -qF -- "${how#see run }" ../sketch/expected/engines.txt ;;
      "see row "*) grep -qP "^${how#see row }\t" ../status/P09.tsv ;;
      "see issue #"[0-9]*) ;;
      "see "*) false ;;
    esac || echo "$trait"
  done <"$1"
}
awk -F'\t' -v OFS='\t' 'NR == FNR { best[$1] = $2; next }
  !/^#/ && $5 !~ /^see / { $5 = ("trait:" $1) in best ? best["trait:" $1] : "-" } { print }' \
  "$work/best" ../fragment/traits.tsv >"$work/fragment/traits.tsv"

count() { # name, file, columns
  grep -v '^#' "$work/fragment/$2" | cut -f"$3" | tr '\t' '\n' | awk -v name="$1" '
    /^tried/ { t++ } /^shadowed/ { s++ } /^-$/ { n++ }
    END { printf "%s: %d tried, %d shadowed, %d untried\n", name, t, s, n }'
}
number() { sed -n "s/^$1 *//p" ../fragment/reached.txt; }
{
  count constructs constructs.tsv 5
  count types types.tsv 5,6
  count items items.tsv 6
  count traits traits.tsv 5 | sed "s/\$/, $(grep -c $'\tsee ' "$work/fragment/traits.tsv") checked elsewhere/"
  listed=$(number "entries listed") used=$(number "tried by a program")
  echo "entries: $used of $listed used by a program"
} >"$work/fragment/lines.txt"

if [[ "${1:-}" == --bless ]]; then cp "$work"/fragment/* ../fragment/; fi
red=0
for f in constructs.tsv types.tsv items.tsv traits.tsv lines.txt; do
  diff "../fragment/$f" "$work/fragment/$f" >&2 || { echo "CHANGED fragment/$f: other lines matter than it says"; red=1; }
done
while read -r trait; do echo "CHANGED fragment/traits.tsv: what the line of \`$trait\` names is not there, or is not checked"; red=1; done < <(missing ../fragment/traits.tsv)
# The control: a line that names a condition which is not there.
sed 's/see condition dropped$/see condition no-such/' ../fragment/traits.tsv >"$work/wrong.tsv"
[[ $(missing "$work/wrong.tsv") == "std::ops::Drop of an obligation" ]] || { echo "CHANGED a line of traits.tsv that names nothing is not noticed"; red=1; }
# The control: a line that others shadow is loosened in a copy of the lists. No answer changes, and this check has to see it.
mkdir "$work/loosened"
cp ../fragment/*.tsv "$work/loosened/"
sed -i 's/^CastKind::ReifyFnPointer\tunknown\t/CastKind::ReifyFnPointer\tyes\t/' "$work/loosened/constructs.tsv"
ask "$work/loosened" "$work/control"
best "$work/control" >"$work/best"
if column construct 5 <"$work/loosened/constructs.tsv" | cmp -s - "$work/loosened/constructs.tsv"; then
  echo "CHANGED a shadowed line that is loosened is not noticed"
  red=1
fi
said=$(awk -F'\t' '$1 == "lists.tried" { print $5 }' ../status/P02.tsv)
while read -r line; do
  [[ $said == *"$line"* ]] || { echo "CHANGED status/P02.tsv: the row lists.tried does not say \"$line\""; red=1; }
done <"$work/fragment/lines.txt"
cat "$work/fragment/lines.txt"
[[ $red == 0 ]]
