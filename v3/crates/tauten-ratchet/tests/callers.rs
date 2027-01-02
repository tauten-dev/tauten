//! What a caller can try, with the public interface alone. What does not compile is in the documentation of the crate.
mod draw;
use draw::*;
use tauten_ratchet::*;
use tauten_verdict::coverage::Points;
use tauten_verdict::hashes::Hash256;
use tauten_verdict::run::RunId;
use tauten_verdict::verdict::*;

type Entries = Vec<(Key, Entry)>;
/// A run as the caller has it in hand.
struct Run { header: Header, green: Green, files: Stated }
fn files(tree: u8, entries: Entries) -> Stated { Stated::checked(h(tree), entries).unwrap_or_else(|_| panic!("the files have a flaw")) }
fn run(n: u8, tree: u8, entries: Entries, shown: &[(ClaimId, Purpose, Evidence)]) -> Run {
    let header = header(n, tree);
    Run { green: green(&header, shown), files: files(tree, entries), header }
}
impl Run {
    fn count(&self, b: &Baseline, reads: &[Read]) -> Count { b.count(&self.header, &self.green, &self.files, reads).unwrap_or_else(|_| panic!("there is no number")) }
    fn read(&self, b: &Baseline) -> Vec<Read> { self.count(b, &[]).unread().iter().map(Loss::acknowledge).collect() }
    fn merge(&self, b: &mut Baseline, reads: &[Read]) -> Result<(), Refused> { b.merge(&self.header, &self.green, &self.files, reads) }
    fn merged(&self, b: &mut Baseline, reads: &[Read]) { assert!(self.merge(b, reads).is_ok()) }
}
fn keys_of(c: &Count) -> Vec<&Key> { c.unread().iter().map(|l| &l.change().key).collect() }
fn refused_with(r: Result<(), Refused>, n: usize) { assert!(matches!(r, Err(Refused::Unread(c)) if c.number() == n && c.unread().len() == n)) }

/// The built-in policy and these.
fn with(more: Entries) -> Entries { built_in().into_iter().chain(more).collect() }
/// A law of this claim with its tasks, and the minimum.
fn law(n: u8, minimum: Minimum) -> Entries { vec![(Key::Promise(claim(n)), Entry::Promise(promise(minimum))), (Key::Tasks(claim(n)), Entry::Tasks(set(&[1])))] }
/// Two draws by a sampler or better, where the assumptions 1 and 2 are allowed.
fn two_draws() -> Minimum { Minimum::Need { cover: draws(2), bases: vec![Base::Sampler, Base::Verifier], assumes: set(&[1, 2]) } }
fn showed(n: u8, assumes: &[u8]) -> (ClaimId, Purpose, Evidence) { (claim(n), Purpose::Show, held(draws(2), Base::Sampler, assumes)) }

/// Trace 1 of #569, `read_fits_another_run`: the owner reads that run 2 shows the law under the assumption 1. Run 3, of the same commit,
/// shows it under the assumption 2, or not at all, or again as run 2 did. The read fits none of them.
#[test]
fn a_read_fits_no_other_run_and_no_other_value() {
    let mut b = Baseline::first();
    let commit = || with(law(1, Minimum::Structural));
    run(1, 1, commit(), &[showed(1, &[])]).merged(&mut b, &[]);
    let second = run(2, 2, commit(), &[showed(1, &[1])]);
    let reads = second.read(&b);
    assert_eq!(reads.len(), 1);
    assert!(reads[0].of().change().key == Key::Shown(claim(1)) && reads[0].of().run() == RunId::drawn(2u128.to_le_bytes()));
    for (n, tree, shown) in [(3, 2, vec![showed(1, &[2])]), (3, 2, vec![]), (3, 2, vec![showed(1, &[1])]), (2, 2, vec![showed(1, &[2])]), (2, 2, vec![]), (2, 3, vec![showed(1, &[1])])] {
        let other = run(n, tree, commit(), &shown);
        refused_with(other.merge(&mut b, &reads), 1);
        assert!(keys_of(&other.count(&b, &reads)) == [&Key::Shown(claim(1))]);
    }
    assert!(second.count(&b, &reads).number() == 0);
    second.merged(&mut b, &reads);
}
/// An acknowledgement of another baseline: of a line of the caller's own, and of this line before it moved on and came back to the same
/// entries. It may be used twice, and fits the second time as little.
#[test]
fn a_read_fits_no_other_baseline() {
    let (strict, loose) = (|| with(vec![(Key::Pin(h(1)), Entry::Fixed(h(1)))]), || with(vec![(Key::Pin(h(1)), Entry::Fixed(h(2)))]));
    let mut b = Baseline::first();
    run(1, 1, strict(), &[]).merged(&mut b, &[]);
    let back = run(9, 2, loose(), &[]);

    let mut own = Baseline::first();
    run(8, 1, strict(), &[]).merged(&mut own, &[]);
    assert!(own.entries().len() == b.entries().len() && own.entries().iter().all(|(k, e)| b.at(k).is_some_and(|x| x == *e)));
    let from_own = back.read(&own);
    assert_eq!(from_own.len(), 1);
    refused_with(back.merge(&mut b, &from_own), 1);

    let old = back.read(&b);
    for (n, entries) in [(2, loose()), (3, strict())] {
        let r = run(n, 2, entries, &[]);
        let reads = r.read(&b);
        r.merged(&mut b, &reads);
    }
    refused_with(back.merge(&mut b, &old), 1);
    let again = back.read(&b);
    back.merged(&mut b, &again);
}
/// Trace 2 of #569, `first_merge_is_free`.
#[test]
fn the_first_merge_is_counted_against_the_built_in_policy() {
    let loose = [
        (Key::Floor(ClaimKind::Law, Tier::D), Entry::Floor(Floor::Waived)),
        (Key::Admits(Strength::Proved), Entry::Admits(bases(&EVERY_BASE))),
        (Key::Seconds(Tier::D), Entry::Seconds(1_000_000)),
    ];
    let mut entries = built_in();
    for (k, e) in &loose { entries.iter_mut().find(|(key, _)| key == k).expect("the policy has it").1 = e.clone() }
    let first = run(1, 1, entries, &[]);
    let mut b = Baseline::first();
    let count = first.count(&b, &[]);
    assert_eq!(count.number(), 3);
    for (k, e) in &loose {
        let l = count.unread().iter().find(|l| l.change().key == *k).expect("it is counted by its name");
        assert!(l.change().after.as_ref() == Some(e) && l.change().before.as_ref() == b.at(k) && l.mark() == Mark::Looser && l.baseline() == Baseline::first().id());
    }
    refused_with(first.merge(&mut b, &[]), 3);
    assert!(b.history().is_empty());
    // And so is a policy that is not stated at all.
    refused_with(run(1, 1, vec![], &[]).merge(&mut b, &[]), built_in().len());
    run(1, 1, built_in(), &[]).merged(&mut b, &[]);
}
/// Trace 3 of #569, `lost_for_good`, **as it is today and not as anybody wants it**: what a fix of an older commit takes out stays out.
/// Commit 2 has fifty laws and is merged. Commit 3 is a fix of an older commit, without them, and the owner reads that. Commit 4 grew from
/// commit 2 and has lost them too, and it is merged at 0. The core has one baseline on one line and knows no commit's parents, so it does
/// not see it. Whether a fix of an older commit may become the baseline at all is for the owner
/// ([#569](https://github.com/tauten-dev/tauten/issues/569)).
#[test]
fn limit_lost_for_good() {
    let laws = with((1..=50).flat_map(|n| law(n, two_draws())).collect());
    let shown: Vec<_> = (1..=50).map(|n| showed(n, &[])).collect();
    let mut b = Baseline::first();
    run(1, 2, laws, &shown).merged(&mut b, &[]);
    let fix = run(2, 3, built_in(), &[]);
    refused_with(fix.merge(&mut b, &[]), 150);
    let reads = fix.read(&b);
    fix.merged(&mut b, &reads);
    let later = run(3, 4, built_in(), &[]);
    assert_eq!(later.count(&b, &[]).number(), 0);
    later.merged(&mut b, &[]);
}
/// #567, K5: with the law replaced by a waiver the count is one for each entry that changed, and twice that for two laws.
#[test]
fn a_law_that_becomes_a_waiver_counts_four() {
    let mut b = Baseline::first();
    let laws = [law(1, two_draws()), law(2, two_draws())].concat();
    run(1, 1, with(laws.clone()), &[showed(1, &[]), showed(2, &[])]).merged(&mut b, &[]);
    let waived = |n| vec![(Key::Promise(claim(n)), Entry::Promise(promise(Minimum::Waived))), (Key::Waiver(claim(n)), waiver())];
    let one = run(2, 2, with([waived(1), law(2, two_draws())].concat()), &[showed(2, &[])]);
    let count = one.count(&b, &[]);
    assert_eq!(count.number(), 4);
    for k in [Key::Promise(claim(1)), Key::Tasks(claim(1)), Key::Shown(claim(1)), Key::Waiver(claim(1))] { assert!(keys_of(&count).contains(&&k)) }
    assert_eq!(run(2, 2, with([waived(1), waived(2)].concat()), &[]).count(&b, &[]).number(), 8);
    // Each has to be read.
    let mut reads = one.read(&b);
    reads.pop();
    refused_with(one.merge(&mut b, &reads), 1);
}
/// #585: a green of a plan that the caller made is a green. It is refused for another run and another tree than the header's, and so are
/// files of another tree.
#[test]
fn a_green_of_a_made_up_plan_is_refused_for_another_header() {
    let mut b = Baseline::first();
    let (asked, own, same_run) = (header(1, 1), header(2, 2), header(1, 2));
    assert!(matches!(b.merge(&asked, &green(&own, &[]), &files(1, built_in()), &[]), Err(Refused::AnotherRun)));
    assert!(matches!(b.merge(&asked, &green(&header(2, 1), &[]), &files(1, built_in()), &[]), Err(Refused::AnotherRun)));
    assert!(matches!(b.merge(&asked, &green(&same_run, &[]), &files(1, built_in()), &[]), Err(Refused::AnotherTree)));
    assert!(matches!(b.merge(&asked, &green(&asked, &[]), &files(2, built_in()), &[]), Err(Refused::AnotherTree)));
    assert!(matches!(b.count(&asked, &green(&own, &[]), &files(1, built_in()), &[]), Err(Refused::AnotherRun)));
    assert!(b.history().is_empty() && b.id() == Baseline::first().id());
    b.merge(&asked, &green(&asked, &[]), &files(1, built_in()), &[]).unwrap_or_else(|_| panic!("it is of this header"));
    assert!(b.history()[0].run == asked.run && b.history()[0].tree == asked.tree);
}
/// And a green of a plan that asked for nothing does not stand for the promises of the files. What a fresh draw or a replay showed does not
/// either, for the next run has another one.
#[test]
fn a_promise_that_the_run_did_not_show_is_refused() {
    let mut b = Baseline::first();
    let less = held(draws(1), Base::Sampler, &[]);
    let base = held(draws(2), Base::Explorer, &[]);
    let under = held(draws(2), Base::Sampler, &[3]);
    let good = held(draws(2), Base::Sampler, &[]);
    for shown in [vec![], vec![(claim(1), Purpose::Show, less)], vec![(claim(1), Purpose::Show, base)], vec![(claim(1), Purpose::Show, under)], vec![(claim(2), Purpose::Show, good.clone())],
        vec![(claim(1), Purpose::FreshDraw, good.clone())], vec![(claim(1), Purpose::Replay(h(1)), good)]] {
        assert!(matches!(run(1, 1, with(law(1, two_draws())), &shown).merge(&mut b, &[]), Err(Refused::Flaw(Flaw::NotShown(c))) if c == claim(1)));
    }
    // What was shown is kept whole, without what something else there is as strong as, and only for what is promised.
    let proof = || held(cover(Points::All), Base::Verifier, &[1]);
    let all = [showed(1, &[2]), (claim(1), Purpose::Show, proof()), showed(1, &[]), showed(1, &[]), showed(2, &[])];
    run(1, 1, with(law(1, two_draws())), &all).merged(&mut b, &[]);
    assert!(matches!(b.at(&Key::Shown(claim(1))), Some(Entry::Shown(s)) if *s.list() == [held(draws(2), Base::Sampler, &[]), proof()]));
    assert!(b.at(&Key::Shown(claim(2))).is_none());
}
/// A run that was merged is not merged again, whatever it says now.
#[test]
fn a_run_is_merged_once() {
    let mut b = Baseline::first();
    let first = run(1, 1, built_in(), &[]);
    first.merged(&mut b, &[]);
    run(2, 1, built_in(), &[]).merged(&mut b, &[]);
    assert!(matches!(first.merge(&mut b, &[]), Err(Refused::MergedBefore)));
    assert!(matches!(run(1, 5, built_in(), &[]).merge(&mut b, &[]), Err(Refused::MergedBefore)));
    assert!(b.history().len() == 2);
}
#[test]
fn files_state_one_entry_for_each_key_and_nothing_shown() {
    let flaw = |more: Entries| Stated::checked(h(1), with(more)).err();
    let pin = || (Key::Pin(h(1)), Entry::Fixed(h(1)));
    assert!(flaw(vec![pin()]).is_none());
    assert!(flaw(vec![pin(), (Key::Pin(h(1)), Entry::Fixed(h(2)))]) == Some(Flaw::Twice(Key::Pin(h(1)))));
    assert!(flaw(vec![(Key::Pin(h(1)), Entry::Seconds(1))]) == Some(Flaw::AnotherKind(Key::Pin(h(1)))));
    assert!(flaw(vec![(Key::Waiver(claim(1)), Entry::Fixed(h(1)))]) == Some(Flaw::AnotherKind(Key::Waiver(claim(1)))));
    assert!(flaw(vec![(Key::Budget(h(1)), Entry::Budget(set(&[])))]) == Some(Flaw::AnotherKind(Key::Budget(h(1)))));
    let shown = || Entry::Shown(Shown::of(&[held(draws(2), Base::Sampler, &[])]).expect("one thing that held"));
    assert!(flaw(vec![(Key::Shown(claim(1)), shown())]) == Some(Flaw::OnlyARunShows(Key::Shown(claim(1)))));
    assert!(flaw(vec![(Key::Rest, shown())]) == Some(Flaw::AnotherKind(Key::Rest)));
    // A waived promise is a new promise, which is never looser. So its waiver has to be there, which is counted.
    let waived = vec![(Key::Promise(claim(1)), Entry::Promise(promise(Minimum::Waived)))];
    assert!(flaw(waived.clone()) == Some(Flaw::NoWaiver(claim(1))));
    let other = (Key::Waiver(claim(2)), waiver());
    assert!(flaw([waived.clone(), vec![other]].concat()).is_some());
    let with_waiver = run(1, 1, with([waived, vec![(Key::Waiver(claim(1)), waiver())]].concat()), &[]);
    assert!(keys_of(&with_waiver.count(&Baseline::first(), &[])) == [&Key::Waiver(claim(1))]);

    for list in [vec![], vec![Evidence::Refuted { witness: vec![1] }], vec![held(draws(2), Base::Sampler, &[]), Evidence::Refuted { witness: vec![1] }]] { assert!(Shown::of(&list).is_none()) }
}
/// #600, point 1: one value has one form, in whatever order and however often its members are given. So the read on one spelling fits the
/// merge with another.
#[test]
fn a_read_fits_every_spelling_of_its_values() {
    let need = |b: &[Base]| Minimum::Need { cover: draws(2), bases: b.to_vec(), assumes: set(&[]) };
    let spelled = |b: &[Base]| {
        let mut entries = with(vec![(Key::Promise(claim(1)), Entry::Promise(promise(need(b))))]);
        for (k, e) in &mut entries {
            match k {
                Key::Admits(Strength::Verified) => *e = Entry::Admits(bases(b)),
                Key::Floor(ClaimKind::Law, Tier::D) => *e = Entry::Floor(Floor::Need { amount: Amount::Draws { more: 1 }, bases: bases(b) }),
                _ => {}
            }
        }
        entries
    };
    let (one, other) = (held(draws(2), Base::Sampler, &[]), held(draws(2), Base::Kernel, &[]));
    let arrive = |first: &Evidence, second: &Evidence| vec![(claim(1), Purpose::Show, first.clone()), (claim(1), Purpose::Show, second.clone())];
    let mut b = Baseline::first();
    let strict = Minimum::Need { cover: draws(2), bases: vec![Base::Kernel], assumes: set(&[]) };
    run(1, 1, with(vec![(Key::Promise(claim(1)), Entry::Promise(promise(strict)))]), &arrive(&other, &held(cover(Points::All), Base::Kernel, &[]))).merged(&mut b, &[]);
    let read = run(2, 2, spelled(&[Base::Sampler, Base::Kernel]), &arrive(&one, &other));
    let reads = read.read(&b);
    assert_eq!(reads.len(), 4); // the promise, what was shown, the floor and the strength
    let (mut ids, mut last) = (vec![], None);
    for (list, shown) in [(vec![Base::Sampler, Base::Kernel], arrive(&one, &other)), (vec![Base::Kernel, Base::Sampler], arrive(&other, &one)), (vec![Base::Kernel, Base::Sampler, Base::Kernel], [arrive(&other, &one), arrive(&other, &one)].concat())] {
        let mut b = Baseline::restored(b.history().to_vec(), b.id()).unwrap_or_else(|| panic!("it is what was stored"));
        run(2, 2, spelled(&list), &shown).merged(&mut b, &reads);
        ids.push(b.id().0);
        last = Some(b);
    }
    assert!(ids[0] == ids[1] && ids[1] == ids[2], "the id depends on the spelling");
    // And a later run that changes nothing but the spelling has nothing to read, and no step.
    let mut b = last.expect("there are three");
    for (n, list, shown) in [(3, [Base::Sampler, Base::Kernel], arrive(&one, &other)), (4, [Base::Kernel, Base::Sampler], arrive(&other, &one))] {
        run(n, 2, spelled(&list), &shown).merged(&mut b, &[]);
        assert!(b.history().last().is_some_and(|l| l.steps.is_empty()), "a spelling is a step");
    }
}
/// #600, point 3: a waiver, or a relaxation that is for a promise, does not wait for it: not before it, not after it, and not with another
/// meaning.
#[test]
fn a_waiver_does_not_wait_for_its_promise() {
    let flaw = |more: Entries| Stated::checked(h(1), with(more)).err();
    let waived = |n: u8| (Key::Promise(claim(1)), Entry::Promise(Promise { meaning: h(n), ..promise(Minimum::Waived) }));
    let waiver_of = |n: u8| (Key::Waiver(claim(1)), Entry::Waiver { meaning: h(n), content: h(1) });
    let relaxed = |n: u8| (Key::Relaxation(h(1)), Entry::Relaxation { of: Some(Promised { claim: claim(1), meaning: h(n) }), content: h(1) });
    let (no_waiver, no_relaxation) = (Some(Flaw::NoPromise(Key::Waiver(claim(1)))), Some(Flaw::NoPromise(Key::Relaxation(h(1)))));
    // In advance, and left behind.
    assert!(flaw(vec![waiver_of(1)]) == no_waiver && flaw(vec![relaxed(1)]) == no_relaxation);
    assert!(flaw(vec![waived(2), waiver_of(1)]) == no_waiver && flaw(vec![waived(2), waiver_of(2), relaxed(1)]) == no_relaxation);
    // A waived promise and its waiver are read. With another meaning both are to be read again, also where the promise was gone between.
    let mut b = Baseline::first();
    let steps: [(Entries, &[Key]); 4] = [
        (vec![waived(1), waiver_of(1), relaxed(1)], &[Key::Waiver(claim(1)), Key::Relaxation(h(1))]),
        (vec![waived(2), waiver_of(2), relaxed(2)], &[Key::Promise(claim(1)), Key::Waiver(claim(1)), Key::Relaxation(h(1))]),
        (vec![], &[Key::Promise(claim(1))]),
        (vec![waived(3), waiver_of(3)], &[Key::Waiver(claim(1))]),
    ];
    for (n, (more, keys)) in steps.into_iter().enumerate() {
        let r = run(n as u8 + 1, 1, with(more), &[]);
        assert!(keys_of(&r.count(&b, &[])) == keys.iter().collect::<Vec<_>>());
        let reads = r.read(&b);
        r.merged(&mut b, &reads);
    }
}
#[test]
fn looser_and_incomparable_are_told_apart() {
    let mut b = Baseline::first();
    let first = run(1, 1, with(vec![(Key::Pin(h(1)), Entry::Fixed(h(1)))]), &[]);
    first.merged(&mut b, &[]);
    let marks = |r: &Run| r.count(&b, &[]).unread().iter().map(|l| l.mark() == Mark::Looser).collect::<Vec<_>>();
    assert_eq!(marks(&run(2, 1, with(vec![(Key::Pin(h(1)), Entry::Fixed(h(2)))]), &[])), [false]);
    assert_eq!(marks(&run(2, 1, built_in(), &[])), [true]);
}
/// What is stored is read again with its id, and nothing else is: not with a link less, one more, or one changed, and not with another id.
#[test]
fn a_history_is_read_with_its_id_only() {
    let mut b = Baseline::first();
    let first_id = b.id();
    run(1, 1, with(law(1, two_draws())), &[showed(1, &[])]).merged(&mut b, &[]);
    let first_link = b.id();
    let second = run(2, 2, built_in(), &[]);
    let reads = second.read(&b);
    second.merged(&mut b, &reads);
    let (history, id) = (b.history().to_vec(), b.id());
    let same = Baseline::restored(history.clone(), id).unwrap_or_else(|| panic!("it is what was stored"));
    assert!(same.id() == id && same.history() == b.history() && same.entries() == b.entries());
    assert!(Baseline::restored(vec![], first_id).is_some_and(|b| b.entries().len() == built_in().len()));
    assert!(Baseline::restored(history[..1].to_vec(), first_link).is_some());

    assert!(Baseline::restored(history.clone(), Hash256([0; 32])).is_none() && Baseline::restored(history.clone(), first_link).is_none());
    assert!(Baseline::restored(history[..1].to_vec(), id).is_none() && Baseline::restored(history[1..].to_vec(), id).is_none());
    let changed = |f: &dyn Fn(&mut Vec<Link>)| {
        let mut l = history.clone();
        f(&mut l);
        assert!(l != history && Baseline::restored(l, id).is_none());
    };
    changed(&|l| l[1].steps[0].read = false);
    changed(&|l| l[0].steps[0].read = true);
    changed(&|l| l[1].steps[0].after = Some(Entry::Tasks(set(&[1]))));
    changed(&|l| { l[1].steps.pop(); });
    changed(&|l| l[1].run = RunId::drawn([7; 16]));
    changed(&|l| l[1].tree = h(7));
    changed(&|l| l.swap(0, 1));
    changed(&|l| l.push(Link { run: RunId::drawn([7; 16]), tree: h(7), steps: vec![] }));
    // What was merged before is known after it was stored.
    let mut same = same;
    assert!(matches!(second.merge(&mut same, &[]), Err(Refused::MergedBefore)));
}
