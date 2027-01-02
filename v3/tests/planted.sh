#!/usr/bin/env bash
# Changes tauten-rules, tauten-verdict, tauten-ratchet and tauten-records in small ways, each in a copy, and expects a test to go red for
# each. Which test caught which is compared with recorded/planted.tsv, or written there while TAUTEN_BLESS is set.
set -euo pipefail
cd "$(dirname "$0")/.."
v3=$PWD copy=$PWD/target/planted
mkdir -p "$copy/v3" && ln -sfn "$v3/../spec" "$copy/spec"
rm -rf "$copy/v3/crates" "$copy/v3/recorded"
# With the time of now: with the time of the source, Cargo takes what the last fault of an earlier run left in `target` for fresh.
tar -c --exclude=./target . | tar -x -m -C "$copy/v3"
# The tests of the command take the reader as `cargo build` leaves it.
tested=(--workspace)
run() { (cd "$copy/v3" && cargo build --workspace --release --locked && env -u TAUTEN_BLESS cargo test "${tested[@]}" --release --locked --no-fail-fast) >"$copy/out.txt" 2>&1; }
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
# Each of the two has its own tests. Those of the ratchet play long histories, and are run for its own faults and those of its stored form.
tested=(--workspace --exclude tauten-ratchet)
crate=tauten-rules
plant "every function is refused" judge.rs 's/accepted: own.is_empty() && below.is_empty() && signature.is_empty(),/accepted: false,/'
plant "what stands below a function does not refuse it" judge.rs 's/accepted: own.is_empty() && below.is_empty() && /accepted: own.is_empty() \&\& /'
plant "a kernel may write files" judge.rs 's/matches!(self, Effect::Panic | Effect::Loops)/matches!(self, Effect::Panic | Effect::Loops | Effect::FsWrite)/'
plant "a function without a line is passed over" judge.rs 's/return add(Does::Unknown(Cause::UnlistedFunction), .*/return;/'
plant "a crate without the mark is judged" judge.rs 's/if !facts.header.kernel {/if false {/'
plant "a body that the compiler does not have is passed over" judge.rs 's/Code::Missing if product => .*/Code::Missing if product => {}/'
plant "a kernel without a function is accepted" judge.rs 's/unit.accepted = !unit.refused() \&\& !unit.functions.is_empty();/unit.accepted = !unit.refused();/'
plant "a construct whose condition does not hold is allowed" judge.rs 's/Allowed::When => line.when.is_some_and(holds),/Allowed::When => line.when.is_some_and(holds) || true,/'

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

tested=(-p tauten-ratchet -p tauten-records)
crate=tauten-ratchet
plant "a read fits another baseline and another run" baseline.rs 's/any(|r| r.0 == loss)/any(|r| r.0.change == loss.change)/'
plant "a read fits another value" baseline.rs 's/any(|r| r.0 == loss)/any(|r| r.0.baseline == loss.baseline \&\& r.0.run == loss.run \&\& r.0.change.key == loss.change.key)/'
plant "a read fits another run of its baseline" baseline.rs 's/any(|r| r.0 == loss)/any(|r| r.0.baseline == loss.baseline \&\& r.0.change == loss.change)/'
plant "what is unread is merged" baseline.rs 's/if count.number() > 0 {/if false {/'
plant "a green of another run is taken" baseline.rs 's/if green.run() != header.run {/if false {/'
plant "a green of another tree is taken" baseline.rs 's/if green.tree() != header.tree || /if /'
plant "the files of another tree are taken" baseline.rs 's/ || stated.tree != header.tree {/ {/'
plant "a run is merged twice" baseline.rs 's/if self.history.iter().any(|link| link.run == run) {/if false {/'
plant "a promise is taken that the run did not show" manifest.rs 's/\&\& !shows(items, claim, &p.minimum)/\&\& false/'
plant "the first baseline is empty" baseline.rs 's/Manifest::checked(built_in())/Manifest::checked(Vec::new())/'
plant "what was shown for another claim is taken" baseline.rs 's/filter(|l| \*l.claim() == \*claim)/filter(|_| true)/'
plant "an id forgets the merges before" baseline.rs 's/choice(1).hash(&self.id)/choice(1)/'
plant "an id does not name its run" baseline.rs 's/.bytes(&link.run.bytes())//'
plant "a history is read with any id" baseline.rs 's/if made.id == id {/if true {/'
plant "a made-up link is read" baseline.rs 's/if next.link != link {/if false {/'
plant "what cannot be compared is called looser" baseline.rs 's/else { Mark::Incomparable }/else { Mark::Looser }/'
plant "a new budget is no relaxation" order.rs 's/matches!(e, Entry::Budget(_) | /matches!(e, /'
plant "what is gone is not counted" order.rs 's/(None, Some(then)) => relaxes(then),/(None, Some(_)) => true,/'
plant "a minimum may allow a further assumption" order.rs 's/cover.includes(c) \&\& among(bases, b) \&\& within(assumes.list(), a.list())/cover.includes(c) \&\& among(bases, b)/'
plant "a minimum may admit a further base" order.rs 's/cover.includes(c) \&\& among(bases, b) \&\& within/cover.includes(c) \&\& within/'
plant "what was shown may rest on another base" order.rs 's/cover.includes(c) \&\& \*base == \*b \&\& /cover.includes(c) \&\& /'
plant "a task may go" order.rs 's/within(then.list(), now.list())/within(now.list(), then.list())/'
plant "a bound may shrink" order.rs 's/\&\& then.bounds.commands <= now.bounds.commands/\&\& true/'
plant "a floor may ask for fewer draws" order.rs 's/Amount::Draws { more: then }) => \*then <= \*now,/Amount::Draws { more: then }) => *now <= *then,/'
plant "a time may only stay" order.rs 's/=> \*now <= \*then,$/=> *now == *then,/'
plant "a key may be there twice" manifest.rs 's/if items\[i - 1\].text == items\[i\].text {/if false {/'
plant "the files may say what was shown" manifest.rs 's/find(|(key, _)| matches!(key, Key::Shown(_)))/find(|_| false)/'
plant "a waived promise needs no waiver" manifest.rs 's/\&\& \*p.minimum.minimum() == Minimum::Waived/\&\& false/'
plant "the built-in policy lets a verifier prove" manifest.rs 's/Strength::Proved => Bases::of(&\[Base::Kernel\]),/Strength::Proved => Bases::of(\&[Base::Verifier, Base::Kernel]),/'
plant "an entry may be of another kind" manifest.rs 's/if !fits(&key, &entry) {/if false {/'
plant "the seed is not in an id" bytes.rs 's/.hash(generator).number(\*seed)/.hash(generator)/'

# One value has one form (#600).
plant "a set of bases keeps the order that it is given in" entry.rs 's/sorted.sort_by(|a: &Base, b: &Base| .*;/sorted.sort_by(|_, _| std::cmp::Ordering::Equal);/'
plant "a set of bases keeps a member twice" entry.rs 's/if !out.contains(&b) {/if true {/'
plant "a minimum keeps its bases as they are written" entry.rs 's/bases: Bases::of(&bases).0, assumes/bases, assumes/'
plant "what was shown keeps the order in which it came" entry.rs 's/left.sort_by(|a: &Evidence, b: &Evidence| .*;/left.sort_by(|_, _| std::cmp::Ordering::Equal);/'
plant "what was shown may hold a refutation" entry.rs 's/if list.is_empty() || .* {$/if list.is_empty() {/'
plant "two equal texts are not equal" bytes.rs 's/a.len().cmp(&b.len())$/if a.len() < b.len() { Ordering::Less } else { Ordering::Greater }/'
# The condition of a manifest (#600).
plant "what was shown stays without its promise" manifest.rs 's/(Key::Shown(claim), _) => matches.*,$/(Key::Shown(_), _) => true,/'
plant "a waiver waits for its promise" manifest.rs 's/=> promises(items, claim, meaning),/=> true || promises(items, claim, meaning),/'
plant "a relaxation waits for its promise" manifest.rs 's/=> promises(items, &p.claim, &p.meaning),/=> true || promises(items, \&p.claim, \&p.meaning),/'
plant "a waiver is for any meaning" manifest.rs 's/if p.meaning == \*meaning)/if p.meaning == *meaning || true)/'
plant "a new waiver is not counted" order.rs 's/ | Entry::Waiver { .. } | / | /'
plant "a new relaxation is not counted" order.rs 's/ | Entry::Relaxation { .. })$/)/;s/ | Entry::Relaxation { .. }) }$/) }/'
plant "a waiver may have another content" order.rs 's/(Entry::Waiver { .. }, Entry::Waiver { .. }) | \(.*\) => \*now == \*then,/(Entry::Waiver { .. }, Entry::Waiver { .. }) => true, \1 => *now == *then,/'
plant "an id does not say for which promise a relaxation is" bytes.rs 's/self.choice(11).claim(&p.claim).hash(&p.meaning)/self.choice(11)/'
crate=tauten-records
plant "a file in another spelling is read" lib.rs 's/if write(&value) == bytes { Ok(value) }/if true { Ok(value) }/'

[ -z "${TAUTEN_BLESS:-}" ] || printf %s "$table" >recorded/planted.tsv
printf %s "$table" | diff recorded/planted.tsv - || { echo "planted: recorded/planted.tsv says something else"; exit 1; }
