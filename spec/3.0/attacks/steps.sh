#!/usr/bin/env bash
# Does each rule go through the one step, and refuse what the step has no answer for? First a search of the sources: outside
# probe/src/step.rs no new rule may ask the compiler about a field, a call or an implementation. Then, as in lines.sh, the probe
# turns each line of steps.tsv round that a program meets, and what follows is compared with the last column: with the line
# turned, the rule takes the missing answer for a good one. The same for refusals.tsv, which has a line for each place where a missing
# answer is refused: with that one turned, the rest of the step stays as it is. A place that no program reaches says why.
#   ATTACKS_IMAGE=<image with the toolchain> ./steps.sh [--bless]      compare, or write the column
# run.sh calls it without --bless. It also compares the counts with the rows `steps.tried` and `refusals.tried` of ../status/P02.tsv.
set -euo pipefail
cd "$(dirname "$0")"
here=$PWD
if [[ -n "${ATTACKS_IMAGE:-}" ]]; then
  exec docker run --init --pull never --network none --cpus 6 --memory 8g --user "$(id -u):$(id -g)" --rm \
    -e HOME=/tmp -e CARGO_HOME=/tmp/cargo -v "$here:/work/attacks" -v "$here/../fragment:/work/fragment:ro" \
    -v "$here/../status:/work/status:ro" -w /work/attacks "$ATTACKS_IMAGE" ./steps.sh "$@"
fi
export CARGO_BUILD_JOBS="${CARGO_BUILD_JOBS:-6}" CARGO_TERM_QUIET=true
mkdir -p target/runs
work=$(mktemp -d "$here/target/runs/steps-XXXXXX")
red=0

# The words with which a rule would ask the compiler by itself. In rule_i.rs, nv.rs, effects.rs and lemma.rs the frozen rules
# begin at `fn old`; the files named `constructs.rs`, `obligations.rs` and `boundary.rs` are the frozen rules.
direct='try_resolve|all_local_trait_impls.*type_of|resolve_drop_glue|resolve_closure|expect_resolve|normalize|instantiate_mir|\.ty\(tcx, args\)|all_impls|non_blanket|for_each_relevant|is_std|is_automatically_derived|vtable_entries|reachable\(|parts\('
asks() { # the folder with the rules
  local f
  for f in effects/fragment constructs/closure obligations/loss boundary/enters; do
    grep -nE "$direct" "$1/$f.rs" | sed "s|^|$f.rs:|"
  done
  for f in rule_i nv effects lemma; do
    awk '/^fn old\(/ { exit } { print FNR ":" $0 }' "$1/$f.rs" | grep -E "$direct" | sed "s|^|$f.rs:|"
  done
} 
while read -r line; do echo "CHANGED a rule asks the compiler by itself: $line"; red=1; done < <(asks probe/src/rules | grep -vE ':\s*//')
# The control: a rule that resolves a call by itself.
cp -r probe/src/rules "$work/rules"
echo 'fn f() { Instance::try_resolve(tcx, env, d, a) }' >>"$work/rules/obligations/loss.rs"
[[ $(asks "$work/rules") == *obligations/loss.rs:*try_resolve* ]] || { echo "CHANGED a rule that resolves by itself is not noticed"; red=1; }

# Each place has one line, and is in the sources once. The step makes no error elsewhere.
named() { grep -ohP 'refused\(\s*"\K[^"]+' "$1/step.rs" -r "$1/rules" | LC_ALL=C sort; }
made() { # the folder with the sources: what is wrong with its refusals
  diff <(grep -v '^# ' refusals.tsv | cut -f1 | LC_ALL=C sort) <(named "$1") | grep '^[<>]' || true
  grep -nE 'Err\((format!|")' "$1/step.rs" || true
}
while read -r line; do echo "CHANGED a refusal that refusals.tsv does not say, or says and is not there: $line"; red=1; done < <(made probe/src)
# The controls: a refusal without a line, one line for two places, and an error that the step makes by itself.
for more in 'fn f() { refused("another", (), || why) }' 'fn f() { refused("unsettled-type", (), || why) }' 'fn f() { Err(format!("no")) }'; do
  rm -rf "$work/src"
  cp -r probe/src "$work/src"
  echo "$more" >>"$work/src/step.rs"
  [[ -n $(made "$work/src") ]] || { echo "CHANGED a refusal without a line of its own is not noticed: $more"; red=1; }
done

(cd probe && nice -n 10 cargo build --locked --offline)
check() { # which lines are turned round, the table, which column says what follows, the row with the counts, how many are open
  local programs=$work/$1 new=$work/$2 line said
  mkdir "$programs"
  find corpus -name '*.rs' -exec touch {} + # the probe answers while it compiles
  if ! ATTACKS_LINES=$1 ATTACKS_RULES=new ATTACKS_TABLES=$here/attacks.d ATTACKS_CATALOG=$here/catalog.tsv \
    PROBE_OUT=$programs RUSTC_WORKSPACE_WRAPPER=$here/probe/target/debug/probe \
    nice -n 10 cargo check --workspace --exclude c-oblig-panic-abort --locked --offline --target-dir target/probe >"$work/log" 2>&1; then
    cat "$work/log" >&2
    exit 2
  fi
  for f in "$programs"/*.txt; do
    awk -F'\t' -v OFS='\t' -v p="$(basename "$f" .txt)" -v list="$1" 'sub("^" list ":", "", $2) {
      rank = $1 == "tried" ? 0 : split($3, many, ", ")
      gsub(list ":", "", $3)
      gsub(/step:/, "the step of the rule ", $3)
      print $2, rank, p, $1 == "tried" ? "tried by " p : "shadowed by " $3 " in " p
    }' "$f"
  done | LC_ALL=C sort -t$'\t' -k1,1 -k2,2n -k3,3 | awk -F'\t' -v OFS='\t' '$1 != last { print $1, $4; last = $1 }' >"$work/best"
  awk -F'\t' -v OFS='\t' -v n="$3" 'NR == FNR { best[$1] = $2; next } !/^# / { $n = $1 in best ? best[$1] : "-" } { print }' \
    "$work/best" "$2" >"$new"
  if [[ "${bless:-}" == --bless ]]; then cp "$new" "$2"; fi
  diff "$2" "$new" >&2 || { echo "CHANGED $2: other lines matter than it says"; red=1; }
  line=$(grep -v '^# ' "$new" | awk -F'\t' -v n="$3" -v name="${2%.tsv}" -v open="$5" '
    $n ~ /^tried/ { t++ } $n ~ /^shadowed/ { s++ } $n == "-" { u++ } $n == "-" && $(n + 1) ~ /^open, #[0-9]+: / { o++ }
    END { printf "%s: %d tried, %d shadowed, %d untried%s", name, t, s, u, open == "" ? "" : sprintf(", %d of them open", o) }')
  echo "$line"
  said=$(awk -F'\t' -v row="$4" '$1 == row { print $5 }' ../status/P02.tsv)
  [[ $said == *"$line"* ]] || { echo "CHANGED status/P02.tsv: the row $4 does not say \"$line\""; red=1; }
}
bless=${1:-}
check step steps.tsv 6 steps.tried ""
check place refusals.tsv 4 refusals.tried open
# A place that no program reaches says what makes that so, or the issue where it is open. Any other says nothing.
while read -r line; do echo "CHANGED refusals.tsv: no reason, or one too many: $line"; red=1; done < <(
  grep -v '^# ' refusals.tsv | awk -F'\t' '($4 == "-") != ($5 ~ /^(never|again|open, #[0-9]+): ./)')
[[ $red == 0 ]]
