#!/usr/bin/env bash
# Does each rule go through the one step, and refuse what the step has no answer for? First a search of the sources: outside
# probe/src/step.rs no new rule may ask the compiler about a field, a call or an implementation. Then, as in lines.sh, the probe
# turns each line of steps.tsv round that a program meets, and what follows is compared with the last column: with the line
# turned, the rule takes the missing answer for a good one.
#   ATTACKS_IMAGE=<image with the toolchain> ./steps.sh [--bless]      compare, or write the column
# run.sh calls it without --bless. It also compares the counts with the row `steps.tried` of ../status/P02.tsv.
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
mkdir "$work/programs"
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

(cd probe && nice -n 10 cargo build --locked --offline)
ask() { # the options of Cargo
  if ! ATTACKS_LINES=step ATTACKS_RULES=new ATTACKS_TABLES=$here/attacks.d ATTACKS_CATALOG=$here/catalog.tsv \
    PROBE_OUT=$work/programs RUSTC_WORKSPACE_WRAPPER=$here/probe/target/debug/probe \
    nice -n 10 cargo check "$@" --locked --offline --target-dir target/probe >"$work/log" 2>&1; then
    cat "$work/log" >&2
    exit 2
  fi
}
find corpus -name '*.rs' -exec touch {} + # the probe answers while it compiles
ask --workspace --exclude c-oblig-panic-abort

for f in "$work"/programs/*.txt; do
  awk -F'\t' -v OFS='\t' -v p="$(basename "$f" .txt)" 'sub(/^step:/, "", $2) {
    rank = $1 == "tried" ? 0 : split($3, many, ", ")
    gsub(/step:/, "", $3)
    print $2, rank, p, $1 == "tried" ? "tried by " p : "shadowed by " $3 " in " p
  }' "$f"
done | LC_ALL=C sort -t$'\t' -k1,1 -k2,2n -k3,3 | awk -F'\t' -v OFS='\t' '$1 != last { print $1, $4; last = $1 }' >"$work/best"
awk -F'\t' -v OFS='\t' 'NR == FNR { best[$1] = $2; next } !/^# / { $6 = $1 in best ? best[$1] : "-" } { print }' \
  "$work/best" steps.tsv >"$work/steps.tsv"
if [[ "${1:-}" == --bless ]]; then cp "$work/steps.tsv" .; fi
diff steps.tsv "$work/steps.tsv" >&2 || { echo "CHANGED steps.tsv: other lines matter than it says"; red=1; }
line=$(grep -v '^# ' "$work/steps.tsv" | cut -f6 | awk '
  /^tried/ { t++ } /^shadowed/ { s++ } /^-$/ { n++ } END { printf "steps: %d tried, %d shadowed, %d untried", t, s, n }')
echo "$line"
said=$(awk -F'\t' '$1 == "steps.tried" { print $5 }' ../status/P02.tsv)
[[ $said == *"$line"* ]] || { echo "CHANGED status/P02.tsv: the row steps.tried does not say \"$line\""; red=1; }
[[ $red == 0 ]]
