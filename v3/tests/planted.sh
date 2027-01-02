#!/usr/bin/env bash
# Changes tauten-rules in small ways, each in a copy, and expects a test to go red for each. Which test caught which is compared with
# recorded/planted.tsv, or written there while TAUTEN_BLESS is set.
set -euo pipefail
cd "$(dirname "$0")/.."
v3=$PWD copy=$PWD/target/planted
mkdir -p "$copy/v3" && ln -sfn "$v3/../spec" "$copy/spec"
rm -rf "$copy/v3/crates" "$copy/v3/recorded"
# With the time of now: with the time of the source, Cargo takes what the last fault of an earlier run left in `target` for fresh.
tar -c --exclude=./target . | tar -x -m -C "$copy/v3"
# The tests of the command take the reader as `cargo build` leaves it.
run() { (cd "$copy/v3" && cargo build --workspace --release --locked && env -u TAUTEN_BLESS cargo test --workspace --release --locked --no-fail-fast) >"$copy/out.txt" 2>&1; }
run || { tail -40 "$copy/out.txt"; echo "planted: the copy is red before anything is changed"; exit 1; }

table=$'# fault\tthe tests that go red\n'
plant() { # WHAT FILE SED
  local file=$copy/v3/crates/tauten-rules/src/$2
  cp "$v3/crates/tauten-rules/src/$2" "$copy/before"
  sed -i "$3" "$file"
  [ "$(diff "$copy/before" "$file" | grep -c '^>')" = 1 ] || { echo "planted: '$1' does not change one line"; exit 1; }
  if run; then echo "planted: no test is red for '$1'"; exit 1; fi
  if grep -q '^error\(\[\|: could not compile\)' "$copy/out.txt"; then cat "$copy/out.txt"; echo "planted: '$1' does not compile"; exit 1; fi
  local red
  red=$(sed -n 's/^test \(.*\) \.\.\. FAILED$/\1/p' "$copy/out.txt" | sort | paste -sd, | sed 's/,/, /g')
  [ -n "$red" ] || { cat "$copy/out.txt"; echo "planted: '$1' is red without a test"; exit 1; }
  table+="$1"$'\t'"$red"$'\n'
  cp -p "$copy/before" "$file" && touch "$file"
}
plant "every function is refused" judge.rs 's/accepted: own.is_empty() && below.is_empty() && signature.is_empty(),/accepted: false,/'
plant "what stands below a function does not refuse it" judge.rs 's/accepted: own.is_empty() && below.is_empty() && /accepted: own.is_empty() \&\& /'
plant "a kernel may write files" judge.rs 's/matches!(self, Effect::Panic | Effect::Loops)/matches!(self, Effect::Panic | Effect::Loops | Effect::FsWrite)/'
plant "a function without a line is passed over" judge.rs 's/return add(Does::Unknown(Cause::UnlistedFunction), .*/return;/'
plant "a crate without the mark is judged" judge.rs 's/if !facts.header.kernel {/if false {/'
plant "a body that the compiler does not have is passed over" judge.rs 's/Code::Missing if product => .*/Code::Missing if product => {}/'
plant "a kernel without a function is accepted" judge.rs 's/unit.accepted = !unit.refused() \&\& !unit.functions.is_empty();/unit.accepted = !unit.refused();/'
plant "a construct whose condition does not hold is allowed" judge.rs 's/Allowed::When => line.when.is_some_and(holds),/Allowed::When => line.when.is_some_and(holds) || true,/'

[ -z "${TAUTEN_BLESS:-}" ] || printf %s "$table" >recorded/planted.tsv
printf %s "$table" | diff recorded/planted.tsv - || { echo "planted: recorded/planted.tsv says something else"; exit 1; }
