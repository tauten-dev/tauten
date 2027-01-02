#!/usr/bin/env bash
# Changes tauten-rules, tauten-engines and tauten-verdict in small ways, each in a copy, and expects a test to go red for each. Which test
# caught which is compared with recorded/planted.tsv, or written there while TAUTEN_BLESS is set.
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
  local file=$copy/v3/crates/$crate/src/$2
  cp "$v3/crates/$crate/src/$2" "$copy/before"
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
crate=tauten-rules
plant "every function is refused" judge.rs 's/accepted: own.is_empty() && below.is_empty() && signature.is_empty(),/accepted: false,/'
plant "what stands below a function does not refuse it" judge.rs 's/accepted: own.is_empty() && below.is_empty() && /accepted: own.is_empty() \&\& /'
plant "a kernel may write files" judge.rs 's/matches!(self, Effect::Panic | Effect::Loops)/matches!(self, Effect::Panic | Effect::Loops | Effect::FsWrite)/'
plant "a function without a line is passed over" judge.rs 's/return add(Does::Unknown(Cause::UnlistedFunction), .*/return;/'
plant "a crate without the mark is judged" judge.rs 's/if !facts.header.kernel {/if false {/'
plant "a body that the compiler does not have is passed over" judge.rs 's/Code::Missing if product => .*/Code::Missing if product => {}/'
plant "a kernel without a function is accepted" judge.rs 's/unit.accepted = !unit.refused() \&\& !unit.functions.is_empty();/unit.accepted = !unit.refused();/'
plant "a construct whose condition does not hold is allowed" judge.rs 's/Allowed::When => line.when.is_some_and(holds),/Allowed::When => line.when.is_some_and(holds) || true,/'
plant "a function that answers with an enum owes nothing" owed.rs 's/if a.variants > 1 {/if false {/'
plant "a function that no other crate can call owes a law" owed.rs 's/for (d, f) in subjects.iter().filter(|(_, f)| f.exported) {/for (d, f) in \&subjects {/'
plant "a law counts for a function that it names and does not call" owed.rs 's/\.filter(|e| e\.call)\.map/.map/'
plant "a parameter that the function changes is no answer" owed.rs 's/let after = f.takes.iter().filter(|t| .*/let after = f.takes.iter().filter(|_| false);/'
plant "a waiver that names nothing is passed over" owed.rs 's/() if !owes.contains(w.function.as_str()) => .*/() if !owes.contains(w.function.as_str()) => continue,/'
plant "a missing law is not red" owed.rs 's/|| self.owes.iter().any(|o| o.state == State::OwesALaw)//'

crate=tauten-engines
plant "a report of another version is read" report.rs 's/^    if (said("version").as_str(), said("commit").as_str()) != (VERSION, COMMIT) {/    if said("version").is_empty() {/'
plant "a verifier that was stopped has a report" report.rs 's/Ended::Killed => return Err.*/Ended::Killed => {}/'
plant "of a name that is there twice the last one counts" report.rs 's/\.and_modify(|all| \*all &= success)/.and_modify(|all| *all = success)/'
plant "what is taken on trust is not listed" report.rs 's/^            r.trusted.extend(here);/            drop(here);/'
plant "the limit of the solver is passed over" report.rs 's/^            r.limits.extend(places());/            drop(places());/'
plant "a claim that the report does not name is shown" conclude.rs 's/^        None => Err(format!("the report does not name {what}")),/        None => Ok(()),/'
plant "a function that the law leads to need not be shown" conclude.rs 's/^    for (name, at) in &c.needs {/    for (name, at) in c.needs.iter().take(0) {/'
plant "the opposite of the law may be shown too" conclude.rs 's/Some(true) => Err("the opposite of the law.*/Some(true) => Ok(()),/'
plant "nobody asks whether a law depends on the answer" conclude.rs 's/shown(c, p, r).and_then(|()| depends(c, p, u.hidden)),/shown(c, p, r),/'
plant "a function that is hidden keeps its body" source.rs 's/if hidden.contains(need.printed.as_str()) { s.hide(at.line, open) }/if false { s.hide(at.line, open) }/'

# Stage 0 refutes each of these too (stage0/wrong.py); this asks whether the tests, which run what is compiled, see them without it.
crate=tauten-verdict
plant "the key of a record is not compared" verdict.rs 's/if job.key != found.key {/if false {/'
plant "the run of a record is not compared" verdict.rs 's/if RunId::drawn(found.run) != plan.header.run \&\& !cached {/if false \&\& !cached {/'
plant "the base of a record is not compared" verdict.rs 's/if \*base != job.grant.base {/if false {/'
plant "a record may say more than its job can show" verdict.rs 's/if !job.grant.cover.includes(cover) {/if false {/'
plant "a record may hide an assumption" verdict.rs 's/if !within(job.grant.assumes.list(), assumes.list()) {/if false {/'
plant "the verdict takes a record that is not valid" verdict.rs 's/if matches!(validate(plan, f), Ok(())) {/if true {/'
plant "a job may be about what nobody owes" verdict.rs 's/if !owes(owed, \&p.job.claim) {/if false {/'
plant "two conclusions of one job pass" verdict.rs 's/if differs(records, \&p.job, first) {/if false {/'
plant "what a fresh draw showed lasts" verdict.rs 's/if r.job.purpose == Purpose::Show {/if true {/'
plant "every function owes nothing" verdict.rs 's/if owes_nothing(f, owed) {/if true {/'
plant "a minimum is met with any base" verdict.rs 's/cover.includes(wanted) \&\& admits(bases, base)/cover.includes(wanted)/'
plant "a plan may have a job twice" verdict.rs 's/if distinct(\&jobs) {/if true {/'
plant "a coverage may have no point" coverage.rs 's/if is_empty(\&points) {/if false {/'
plant "a set may have a member twice" hashes.rs 's/if rising(\&list) {/if true {/'

[ -z "${TAUTEN_BLESS:-}" ] || printf %s "$table" >recorded/planted.tsv
printf %s "$table" | diff recorded/planted.tsv - || { echo "planted: recorded/planted.tsv says something else"; exit 1; }
