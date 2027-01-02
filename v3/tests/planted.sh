#!/usr/bin/env bash
# Changes the crates in small ways, each in a copy, and expects a test to go red for each. Which test
# caught which is compared with recorded/planted.tsv, or written there while TAUTEN_BLESS is set. What only a run of the whole command can
# see is asked of the small kernels (examples/cases.py), of those that the pattern names.
#   planted.sh [WORD]    only the faults that have this in their name, and nothing is compared
set -euo pipefail
cd "$(dirname "$0")/.."
only=${1:-} v3=$PWD copy=$PWD/target/planted
mkdir -p "$copy/v3" && ln -sfn "$v3/../spec" "$copy/spec"
rm -rf "$copy/v3/crates" "$copy/v3/recorded"
# With the time of now: with the time of the source, Cargo takes what the last fault of an earlier run left in `target` for fresh.
tar -c --exclude=./target . | tar -x -m -C "$copy/v3"
# The tests of the command take the reader as `cargo build` leaves it.
tested=(--workspace)
run() { (cd "$copy/v3" && cargo build --workspace --release --locked && env -u TAUTEN_BLESS cargo test "${tested[@]}" --release --locked --no-fail-fast) >"$copy/out.txt" 2>&1; }
run || { tail -40 "$copy/out.txt"; echo "planted: the copy is red before anything is changed"; exit 1; }

table=$'# fault\tthe tests that go red\n'
change() { # WHAT FILE SED
  file=$copy/v3/crates/$crate/src/$2
  cp "$file" "$copy/before"
  sed -i "$3" "$file"
  [ "$(diff "$copy/before" "$file" | grep -c '^>')" = 1 ] || { echo "planted: '$1' does not change one line"; exit 1; }
}
put_back() { # WHAT RED
  [ -n "$2" ] || { cat "$copy/out.txt"; echo "planted: '$1' is red without a test"; exit 1; }
  table+="$1"$'\t'"$2"$'\n'
  cp -p "$copy/before" "$file" && touch "$file"
}
survivors=0
survives() { echo "planted: $2 for '$1'"; survivors=$((survivors + 1)); cp -p "$copy/before" "$file" && touch "$file"; }
compiles() { ! grep -q '^error\(\[\|: could not compile\)' "$copy/out.txt" || { cat "$copy/out.txt"; echo "planted: '$1' does not compile"; exit 1; }; }
names() { sort | paste -sd, | sed 's/,/, /g'; }
plant() { # WHAT FILE SED
  [[ $1 == *"$only"* ]] || return 0
  change "$@"
  if run; then survives "$1" "no test is red"; return 0; fi
  compiles "$1"
  put_back "$1" "$(sed -n 's/^test \(.*\) \.\.\. FAILED$/\1/p' "$copy/out.txt" | names)"
}
kernel() { # WHAT FILE SED PATTERN
  [[ $1 == *"$only"* ]] || return 0
  change "$@"
  (cd "$copy/v3" && cargo build --workspace --release --locked) >"$copy/out.txt" 2>&1 || true
  compiles "$1"
  if "$copy/v3/examples/cases.py" "$4" >"$copy/out.txt" 2>&1; then survives "$1" "no kernel has another answer"; return 0; fi
  put_back "$1" "$(sed -n 's/^RED    \(#[0-9]*\( own\)\{0,1\}: [^:]*\|stale[^:]*\): .*/\1/p' "$copy/out.txt" | tr , ' ' | names)"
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
plant "a function that answers with an enum owes nothing" owed.rs 's/"TyKind::Adt" if t.adt.*/"TyKind::Adt" if false => return Ok(choice),/'
plant "a function that no other crate can call owes a law" owed.rs 's/() if !f.exported \&\& !handed.contains(&d) =>/() if false =>/'
plant "a law counts for a function that it names and does not call" owed.rs 's/\.filter(|e| e\.call)\.map/.map/'
plant "a parameter that the function changes is no answer" owed.rs 's/let after = f.takes.iter().filter(|t| .*/let after = f.takes.iter().filter(|_| false);/'
plant "a waiver that names nothing is passed over" owed.rs 's/() if !owes.contains(w.function.as_str()) => .*/() if !owes.contains(w.function.as_str()) => continue,/'
plant "a missing law is not red" owed.rs 's/|| self.owes.iter().any(|o| o.state == State::OwesALaw)//'
plant "a function that is handed on as a value owes nothing" owed.rs 's/() if !f.exported && !handed.contains(&d) =>/() if !f.exported =>/'
plant "nobody looks at the arguments of a type" owed.rs 's/all.iter().chain(inside)/all.iter().chain(inside.take(0))/'
plant "nobody looks into an array" owed.rs 's/ | "TyKind::Array" | "TyKind::Slice" => {}/ | "TyKind::Slice" => {} "TyKind::Array" => continue,/'
plant "two laws may have one name" owed.rs 's/if laws.keys().any(|o| o != d/if laws.keys().any(|o| false \&\& o != d/'
plant "a law is about what owes nothing too" owed.rs 's/let these = if owing.is_empty() {/let these = if true {/'
plant "a constant may hold what is no data" judge.rs 's/facts.constants.iter().flat_map/facts.constants.iter().take(0).flat_map/'
kernel "a constant with an open parameter is allowed" judge.rs 's/c.open.then(/(c.open \&\& false).then(/' '#608 '
plant "nobody looks into the private fields of a type of the library" owed.rs 's/a.arguments.iter().chain(a.fields.iter().flatten())/a.arguments.iter().chain(a.fields.iter().flatten().take(0))/'
plant "a type that nobody looked into owes nothing" owed.rs 's/if adt.is_some_and(|a| a.fields.is_none()) {/if false {/'
plant "a build without overflow checks is judged" build.rs 's/if !b.overflow_checks {/if false {/'
plant "a build in which a panic may do nothing is judged" build.rs 's/if !\["unwind", "abort"\]/if false \&\& !["unwind", "abort"]/'
plant "the compiler may give a kernel any crate" build.rs 's/.filter(|c| !known.contains(&c.id))/.filter(|c| false \&\& !known.contains(\&c.id))/'
kernel "the name of a type is allowed" ../lists/functions.tsv 's/^core::any::type_name\trefused\t-\tno/core::any::type_name\tlisted\t-\tyes/' '#567 the name of a type'

crate=tauten-reader
plant "a method of a trait leaves no crate" unit.rs 's/exported: of_a_trait(tcx, d) || /exported: /'
plant "a method of a type that nobody can name leaves no crate" unit.rs 's/Level::ReachableThroughImplTrait)),/Level::Reexported)),/'
kernel "the table of expansions is not read" unit.rs 's/found.extend(read_the_build(tcx));/found.extend(read_the_build(tcx).into_iter().take(0));/' '#(606|567) .*(array|field|another name|in a macro|nothing uses|inside)'
kernel "the constant of a trait is not looked up" body.rs 's/^        \&\& step.tcx.trait_of_assoc(d).is_some()$/        \&\& false \&\& step.tcx.trait_of_assoc(d).is_some()/' '#609 the constant'

crate=tauten-engines
plant "a report of another version is read" report.rs 's/^    if (said("version").as_str(), said("commit").as_str()) != (VERSION, COMMIT) {/    if said("version").is_empty() {/'
plant "a verifier that was stopped has a report" report.rs 's/Ended::Killed => return Err.*/Ended::Killed => {}/'
plant "of a name that is there twice the last one counts" report.rs 's/\.and_modify(|all| \*all &= success)/.and_modify(|all| *all = success)/'
plant "what is taken on trust is not listed" report.rs 's/{ r.trusted.push(message) }/{ drop(message) }/'
plant "the limit of the solver is passed over" report.rs 's/r.limits.extend(of(true).map/r.limits.extend(of(true).take(0).map/'
plant "a claim that the report does not name is shown" conclude.rs 's/^        None => Err(format!("the report does not name {what}")),/        None => Ok(()),/'
plant "a function that the law leads to need not be shown" conclude.rs 's/^    for (name, _) in needs().filter/    for (name, _) in needs().take(0).filter/'
plant "the opposite of the law may be shown too" conclude.rs 's/Some(true) => Err("the opposite of the law.*/Some(true) => Ok(()),/'
plant "nobody asks whether a law depends on the answer" conclude.rs 's/shown(c, p, r).and_then(|()| depends(c, p, u.hidden, u.known)),/shown(c, p, r),/'
plant "a function that is hidden keeps its body" source.rs 's/^        if self.hidden.contains(&spot) {/        if false {/'

plant "what the verifier trusts is not held against the source" conclude.rs 's/assumed.into_iter().chain(p.disagree(&r.trusted))/assumed.into_iter()/'
plant "an assumption in a body is passed over" conclude.rs 's/= r.assumed.iter().map/= r.assumed.iter().take(0).map/'
kernel "the copy for the verifier is not compared" same.rs 's/"the copy for the verifier", Text::Copy/"the copy for the verifier", Text::Source/' '#(588|589) '
kernel "the conditions of the verifier are not held against the build" same.rs 's/^        ("", "") => Ok(()),/        _ if true => Ok(()), ("", "") => Ok(()),/' '#567 a build for another system'
kernel "the verifier is not given the conditions of the build" same.rs 's/^        passed.flat_map(/        passed.take(0).flat_map(/' '#(603|605) .*(feature that is released adds a false|sets the condition .mine)'
kernel "a macro may stand for one of the compiler" same.rs 's/"rustc_attrs", //' '#567 a macro of the crate'
kernel "a macro may stand for an annotation" same.rs 's/"macro_attr", //' '#567 a macro with the name'
plant "the compiler may read its arguments from a file" same.rs "s/if arg.starts_with('@') {/if false {/"
kernel "what else the law leads to need not be known" conclude.rs 's/(Some(false), None) => c.led.iter().filter(/(Some(false), None) => c.led.iter().take(0).filter(/' '#610 .*helper'
kernel "what is assumed of the standard library is not listed" conclude.rs 's/library.extend(rests.iter().cloned());/library.extend(rests.iter().take(0).cloned());/' '#567 the specifications'
kernel "a type is read as it is written" source.rs 's/filter(|s| s.takes.len() == f.takes.len())/filter(|s| false \&\& s.takes.len() == f.takes.len())/' '#610 .*under another name'
kernel "a trait is known by the name that the source has for it" source.rs 's/^        self.duties.implementations.iter().find(|(s, _)| \*s == spot)/        self.duties.implementations.iter().take(0).find(|(s, _)| *s == spot)/' '#610 .From. under'
kernel "the library of the verifier is not told of \`TryFrom\`" source.rs 's/^        "TryFrom" => (/        "TryFrom?" => (/' '#609 .TryFrom'
kernel "the names of the verifier are known in the code of the author" source.rs 's/^        p.files.insert(path.clone(), new);/        p.files.insert(path.clone(), format!("{new}\\n#[cfg(verus_keep_ghost)] #[allow(unused_imports)] use ::vstd::prelude::*;\\n"));/' '#607 '
kernel "nothing is unknown behind a parameter of a hidden function" source.rs 's/^                (Some(name), Some(t), None) => unknown.*/                (Some(_), Some(_), None) => {}/' '#594 '
kernel "the compiler is not asked for the conditions of the verifier" same.rs 's/"--force-warn=unexpected_cfgs"/"--allow=unexpected_cfgs"/' '#587 '
kernel "the crate may have the name of the library of the verifier" same.rs 's/taken.contains(&r.text)/false \&\& taken.contains(\&r.text)/' '#587 '
kernel "two containers that are alike are not one value" source.rs 's/^        if !self.hidden.is_empty() \&\& /        if false \&\& /' '#594 '
kernel "nobody asks whether the function takes every input" conclude.rs 's/^    for (statement, what) in c.statements.iter()/    for (statement, what) in c.statements.iter().take(1)/' 'every input'
kernel "a function that is waived makes a law red" conclude.rs 's/is_some_and(|s| p.waived.contains(s))/is_some_and(|_| false)/' '#(595|596) '

crate=cargo-tauten
kernel "only the first build that is released is judged" run.rs 's/in artifacts(&released, &metadata)?.into_iter().enumerate()/in artifacts(\&released, \&metadata)?.into_iter().take(1).enumerate()/' '#603 a feature that is released'
plant "one green build is enough" run.rs 's/all.max_by_key(/all.min_by_key(/'
kernel "a kernel may have a build script" build.rs 's/if is("custom-build") || d.1.mode == "run-custom-build" {/if false {/' 'build script'
kernel "a kernel may have a procedural macro" build.rs 's/} else if is("proc-macro") {/} else if false {/' '#567 a kernel with a procedural macro'
kernel "a kernel may depend on any crate" build.rs 's/} else if !own.contains(&d.0) {/} else if false {/' '#567 a kernel that depends on a crate'
plant "two builds are one" build.rs 's/hash: sha(&parts), inside/hash: sha(\&parts[..0]), inside/'
plant "a program may stand between Cargo and the compiler" build.rs 's/^        all.extend(keys.into_iter()/        all.extend(keys.into_iter().take(0)/'
plant "a kernel that is in no build is passed over" build.rs 's/filter(|k| !builds.iter()/filter(|k| false \&\& !builds.iter()/'
kernel "what the verifier cannot read sinks every law" test.rs 's/const WAYS: usize = 5;/const WAYS: usize = 0;/' '#(595|596) '
plant "a kernel may have a source from elsewhere" run.rs 's/^        if inside.is_none_or(/        if false \&\& inside.is_none_or(/'
kernel "the result of an older run stays" run.rs 's/Ok(m) => forget(/Ok(m) => drop(/; s/^        Ok(m) => drop(\(.*\))?,$/        Ok(m) => drop(\1),/' 'stale'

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

[ $survivors = 0 ] || exit 1
[ -z "$only" ] || { printf %s "$table"; exit 0; }
[ -z "${TAUTEN_BLESS:-}" ] || printf %s "$table" >recorded/planted.tsv
printf %s "$table" | diff recorded/planted.tsv - || { echo "planted: recorded/planted.tsv says something else"; exit 1; }
