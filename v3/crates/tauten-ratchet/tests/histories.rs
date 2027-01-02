//! The sentence that the crate is held to, on histories of calls: every entry that was ever in the baseline is held at least as tightly
//! now, or the owner read that change. The checker ([`Log`]) is written on the values of `model`, and asks the crate for nothing but what
//! the baseline holds and what a count names. The same histories are played on four ratchets that are wrong, and it reports each.
mod draw;
mod model;
use draw::*;
use model::{E, Ev, K, Man, held as tight, met, policy, strongest};
use std::collections::BTreeMap;
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;
use tauten_ratchet::*;
use tauten_verdict::verdict::{Base, ClaimId, Evidence, Green, Header, Minimum, Purpose};

/// A run that a caller offers, and what the test knows of it.
struct Offer { header: Header, green: Green, files: Stated, run: u64, tree: u8, fits: bool, man: Man }
impl Offer {
    /// `header`: the run and the tree that the caller writes for. The green and the files have their own.
    fn new(header: (u64, u8), run: (u64, u8), files_of: u8, entries: &[(Key, Entry)], shown: &[(ClaimId, Purpose, Evidence)]) -> Offer {
        let mut man: Man = entries.iter().map(|(k, e)| (model::key(k), model::entry(e))).collect();
        let mut by_claim: BTreeMap<K, Vec<Ev>> = BTreeMap::new();
        for (c, p, e) in shown {
            let (_, a, b, c) = model::key(&Key::Shown(c.clone()));
            if *p == Purpose::Show && man.contains_key(&("promise", a, b, c)) { by_claim.entry(("shown", a, b, c)).or_default().push(model::ev(e)) }
        }
        man.extend(by_claim.into_iter().map(|(k, all)| (k, E::Shown(strongest(&all)))));
        let files = Stated::checked(h(files_of), entries.to_vec()).unwrap_or_else(|_| panic!("the files have a flaw"));
        let fits = header == run && files_of == header.1;
        Offer { header: long_header(header.0, header.1), green: green(&long_header(run.0, run.1), shown), files, run: header.0, tree: header.1, fits, man }
    }
    /// Each promise is met by what the run showed.
    fn shows(&self) -> bool { self.man.iter().all(|(k, e)| k.0 != "promise" || met(e, self.man.get(&("shown", k.1, k.2, k.3)))) }
}

/// An entry that got looser, as it is named to the owner.
#[derive(Clone, PartialEq, Debug)]
struct Named { key: K, before: Option<E>, after: Option<E> }

/// A ratchet, the real one or a wrong one. An offer without an answer is refused without a number.
trait Ratchet {
    type Read;
    fn first() -> Self;
    /// What is counted after these reads, and for each what the owner gives who reads it.
    fn count(&self, o: &Offer, reads: &[Self::Read]) -> Option<Vec<(Named, Self::Read)>>;
    fn merge(&mut self, o: &Offer, reads: &[Self::Read]) -> bool;
    fn holds(&self) -> Man;
    /// Written down, and read again.
    fn stored(&mut self) {}
}
impl Ratchet for Baseline {
    type Read = Read;
    fn first() -> Baseline { Baseline::first() }
    fn count(&self, o: &Offer, reads: &[Read]) -> Option<Vec<(Named, Read)>> {
        let count = Baseline::count(self, &o.header, &o.green, &o.files, reads).ok()?;
        assert_eq!(count.number(), count.unread().len());
        let named = |l: &Loss| {
            let c = l.change();
            assert!(l.baseline() == self.id() && l.run() == o.header.run && l.tree() == o.header.tree, "a loss of something else");
            let n = Named { key: model::key(&c.key), before: c.before.as_ref().map(model::entry), after: c.after.as_ref().map(model::entry) };
            assert_eq!(l.mark() == Mark::Looser, tight(n.before.as_ref(), n.after.as_ref()), "the mark of {n:?}");
            (n, l.acknowledge())
        };
        Some(count.unread().iter().map(named).collect())
    }
    fn merge(&mut self, o: &Offer, reads: &[Read]) -> bool { Baseline::merge(self, &o.header, &o.green, &o.files, reads).is_ok() }
    fn holds(&self) -> Man { self.entries().into_iter().map(|(k, e)| (model::key(k), model::entry(e))).collect() }
    fn stored(&mut self) { *self = Baseline::restored(self.history().to_vec(), self.id()).expect("it is what was stored") }
}

/// A merge, as the test saw it, or a read.
struct Merge { run: u64, tree: u8 }
struct Seen { at: usize, run: u64, tree: u8, named: Named }
/// **The checker.** `states` are the baselines that there were, and the first is the policy of the design, whatever the ratchet says.
struct Log { states: Vec<Man>, merges: Vec<Merge>, reads: Vec<Seen> }
impl Log {
    fn new() -> Log { Log { states: vec![policy()], merges: vec![], reads: vec![] } }
    fn now(&self) -> &Man { self.states.last().expect("there is a first one") }
    /// Was it read, of this baseline, in this run, with these two values?
    fn was_read(&self, at: usize, run: u64, tree: u8, named: &Named) -> bool { self.reads.iter().any(|r| r.at == at && r.run == run && r.tree == tree && r.named == *named) }
    /// What the owner has to read before this offer is merged into the baseline number `at`.
    fn losses(&self, at: usize, next: &Man) -> Vec<Named> {
        let old = &self.states[at];
        let keys = old.keys().chain(next.keys().filter(|k| !old.contains_key(*k)));
        keys.filter(|k| !tight(next.get(*k), old.get(*k))).map(|k| Named { key: *k, before: old.get(k).cloned(), after: next.get(k).cloned() }).collect()
    }
    /// **The sentence**, after a merge: each entry of each baseline that there was, and each absence of something that relaxes, against the
    /// baseline now. Where it is not held, the owner read the loss of that key at one of the merges between.
    fn broken(&self) -> Option<String> {
        let last = self.states.len() - 1;
        let now = &self.states[last];
        // At which merges did the owner read a loss of this key?
        let read_at = |k: &K, from: usize| (from..last).any(|j| {
            let named = Named { key: *k, before: self.states[j].get(k).cloned(), after: self.states[j + 1].get(k).cloned() };
            !tight(named.after.as_ref(), named.before.as_ref()) && self.was_read(j, self.merges[j].run, self.merges[j].tree, &named)
        });
        for (i, then) in self.states[..last].iter().enumerate() {
            for k in then.keys().chain(now.keys().filter(|k| !then.contains_key(*k))) {
                if !tight(now.get(k), then.get(k)) && !read_at(k, i) {
                    return Some(format!("{k:?} was {:?} in the baseline {i} and is {:?}, and nobody read it", then.get(k), now.get(k)));
                }
            }
        }
        None
    }
}

/// How often each thing came up. A case that never does shows nothing.
#[derive(Default)]
struct Came { merged: AtomicU64, merged_with_a_read: AtomicU64, unread: AtomicU64, read_for_another: AtomicU64, misfit: AtomicU64, not_shown: AtomicU64, again: AtomicU64, partly_read: AtomicU64, entries_counted: AtomicU64 }
impl Came {
    fn add(n: &AtomicU64, by: u64) { n.fetch_add(by, Ordering::Relaxed); }
    fn all(&self) -> [(&'static str, u64); 9] {
        let of = |n: &AtomicU64| n.load(Ordering::Relaxed);
        [("merged", of(&self.merged)), ("merged after a read", of(&self.merged_with_a_read)), ("refused, unread", of(&self.unread)), ("refused, and a read of the same key did not fit", of(&self.read_for_another)),
            ("another run or tree", of(&self.misfit)), ("not shown", of(&self.not_shown)), ("merged before", of(&self.again)), ("refused, some of it read", of(&self.partly_read)), ("entries counted", of(&self.entries_counted))]
    }
}

/// One history on one ratchet.
struct Play<R: Ratchet> { it: R, reads: Vec<R::Read>, log: Log }
impl<R: Ratchet> Play<R> {
    fn new() -> Play<R> { Play { it: R::first(), reads: vec![], log: Log::new() } }
    /// The owner reads the losses of this offer that `which` picks.
    fn read(&mut self, o: &Offer, mut which: impl FnMut(usize) -> bool) {
        let Some(all) = self.it.count(o, &self.reads) else { return };
        for (i, (named, read)) in all.into_iter().enumerate() {
            if which(i) {
                self.log.reads.push(Seen { at: self.log.merges.len(), run: o.run, tree: o.tree, named });
                self.reads.push(read);
            }
        }
    }
    /// Is it merged? And then, is the sentence broken?
    fn merge(&mut self, o: &Offer) -> (bool, Option<String>) {
        if !self.it.merge(o, &self.reads) { return (false, None) }
        self.log.merges.push(Merge { run: o.run, tree: o.tree });
        self.log.states.push(self.it.holds());
        (true, self.log.broken())
    }
}
impl Play<Baseline> {
    /// The same on the crate, which also has to count what the checker counts, to merge where nothing stands against it, to move to what
    /// the run states and showed, and to stay where it is otherwise.
    fn merge_exactly(&mut self, o: &Offer, came: &Came) {
        let at = self.log.merges.len();
        let again = self.log.merges.iter().any(|m| m.run == o.run);
        let losses = self.log.losses(at, &o.man);
        let unread: Vec<Named> = losses.iter().filter(|n| !self.log.was_read(at, o.run, o.tree, n)).cloned().collect();
        let counts = o.fits && !again && o.shows();
        let count = Ratchet::count(&self.it, o, &self.reads).map(|all| all.into_iter().map(|(n, _)| n).collect::<Vec<_>>());
        match &count {
            None => assert!(!counts, "there is no number"),
            Some(all) => {
                assert!(counts, "there is a number for a run that is refused");
                assert!(all.len() == unread.len() && unread.iter().all(|n| all.contains(n)), "counted: {all:?}, and unread is {unread:?}");
            }
        }
        let id = self.it.id();
        let (merged, broken) = self.merge(o);
        assert_eq!(broken, None);
        assert_eq!(merged, counts && unread.is_empty(), "{unread:?}");
        if merged { assert!(*self.log.now() == o.man && self.it.id() != id, "the baseline is not what the run states and showed") }
        else { assert!(self.it.id() == id && self.it.history().len() == at, "a refusal moved the baseline") }

        Came::add(match (merged, o.fits, again, o.shows()) { (true, ..) => &came.merged, (_, false, ..) => &came.misfit, (_, _, true, _) => &came.again, (.., false) => &came.not_shown, _ => &came.unread }, 1);
        if merged && !losses.is_empty() { Came::add(&came.merged_with_a_read, 1) }
        if counts && !merged {
            Came::add(&came.entries_counted, unread.len() as u64);
            if self.log.reads.iter().any(|r| unread.iter().any(|n| n.key == r.named.key)) { Came::add(&came.read_for_another, 1) }
            if unread.len() < losses.len() { Came::add(&came.partly_read, 1) }
        }
    }
}

// Generated histories.

const SEED: u64 = 567_569_585;
const HISTORIES: u64 = 120_000;

struct Made { offers: Vec<Offer>, entries: Vec<Vec<(Key, Entry)>> }
impl Made {
    /// The next run of a caller: a commit that changes a few entries of an earlier one, or the same again.
    fn offer(&mut self, d: &mut Draw, keys: &[Key]) {
        let mut entries = if self.entries.is_empty() || d.one_in(12) { built_in() } else { d.of(&self.entries) };
        if !d.one_in(4) {
            for _ in 0..1 + d.below(3) {
                let key = d.of(keys);
                entries.retain(|(k, _)| *k != key);
                if !d.one_in(4) { let e = d.entry(&key); entries.push((key, e)) }
            }
            // A promise of nothing has its waiver, or the files are refused.
            let waived: Vec<Key> = entries.iter().filter_map(|(k, e)| match (k, e) { (Key::Promise(c), Entry::Promise(p)) if p.minimum == Minimum::Waived => Some(Key::Waiver(c.clone())), _ => None }).collect();
            for w in waived { if entries.iter().all(|(k, _)| *k != w) { entries.push((w, Entry::Relaxation(h(1)))) } }
        }
        let mut shown = vec![];
        for (k, e) in &entries {
            let (Key::Promise(c), Entry::Promise(p)) = (k, e) else { continue };
            if let Minimum::Need { cover, bases, assumes } = &p.minimum && let Some(base) = bases.first() && !d.one_in(12) {
                // As a rule without an assumption, as an engine does that runs again.
                let assumes = if d.one_in(3) { assumes.clone() } else { set(&[]) };
                shown.push((c.clone(), Purpose::Show, Evidence::Held { cover: cover.clone(), base: *base, assumes }));
            }
            if d.one_in(4) { shown.push((c.clone(), d.of(&[Purpose::Show, Purpose::Show, Purpose::FreshDraw]), d.evidence())) }
        }
        if d.one_in(8) { shown.push((claim(3), Purpose::Show, d.evidence())) }
        let n = self.offers.len() as u64 + 1;
        // Now and then an id that another run has, which the world should not do.
        let own = (if d.one_in(10) { 1 + d.below(n) } else { n }, 1 + d.below(2) as u8);
        let header = match d.below(20) { 0 => (own.0 + 1, own.1), 1 => (own.0, 3 - own.1), _ => own };
        let files_of = if d.one_in(25) { 3 - header.1 } else { header.1 };
        self.offers.push(Offer::new(header, own, files_of, &entries, &shown));
        self.entries.push(entries);
    }
}
enum Act { Read(usize, u64), Merge(usize), Store }
/// A history: its offers, and what is done with them in which order.
fn history(seed: u64, keys: &[Key]) -> (Vec<Offer>, Vec<Act>) {
    let mut d = Draw(seed);
    let (mut made, mut acts) = (Made { offers: vec![], entries: vec![] }, vec![]);
    for _ in 0..2 + d.below(5) {
        made.offer(&mut d, keys);
        let i = if d.one_in(5) { d.below(made.offers.len() as u64) as usize } else { made.offers.len() - 1 };
        // One in four of the reads leaves something out: a bit for each loss.
        if !d.one_in(3) { acts.push(Act::Read(i, if d.one_in(4) { d.below(u64::MAX) } else { u64::MAX })) }
        let j = if d.one_in(4) { d.below(made.offers.len() as u64) as usize } else { i };
        acts.push(Act::Merge(j));
        if d.one_in(8) { acts.push(Act::Store) }
    }
    (made.offers, acts)
}
/// Work in six threads at most, as the machine is shared.
fn spread(n: u64, work: impl Fn(u64) + Sync) {
    let next = AtomicU64::new(0);
    thread::scope(|s| { for _ in 0..6 { s.spawn(|| loop { let i = next.fetch_add(1, Ordering::Relaxed); if i >= n { break } work(i) }); } });
}

#[test]
fn every_entry_is_held_or_its_loss_was_read_on_generated_histories() {
    let (came, keys) = (Came::default(), keys());
    spread(HISTORIES, |i| {
        let (offers, acts) = history(SEED + i, &keys);
        let mut play = Play::<Baseline>::new();
        assert!(play.it.holds() == policy(), "the first baseline is not the built-in policy");
        for act in acts {
            match act { Act::Read(i, bits) => play.read(&offers[i], |n| bits >> (n % 64) & 1 == 1), Act::Merge(i) => play.merge_exactly(&offers[i], &came), Act::Store => play.it.stored() }
        }
    });
    println!("{HISTORIES} histories from the seed {SEED}");
    for (what, n) in came.all() {
        println!("  {what}: {n}");
        assert!(n >= HISTORIES / 100, "hardly ever: {what}");
    }
}

// Every history of a small world.

/// Up to how many events, and how many histories that is. A search that visits another number is red.
const LONGEST: u32 = 5;
const EVENTS: u64 = 14;

/// Six runs: a law that is shown; the same commit under an assumption, under another one, and under the first again; the law taken out; and
/// a policy that is looser in three entries.
fn small_world() -> Vec<Offer> {
    let need = Minimum::Need { cover: draws(2), bases: vec![Base::Sampler], assumes: set(&[1, 2]) };
    let law = [built_in(), vec![(Key::Promise(claim(1)), Entry::Promise(promise(need))), (Key::Pin(h(1)), Entry::Fixed(h(1)))]].concat();
    let without = [built_in(), vec![(Key::Pin(h(1)), Entry::Fixed(h(2)))]].concat();
    let mut loose = law.clone();
    for (k, e) in &mut loose {
        match k {
            Key::Floor(ClaimKind::Law, Tier::D) => *e = Entry::Floor(Floor::Waived),
            Key::Admits(Strength::Proved) => *e = Entry::Admits(vec![Base::Sampler, Base::Kernel]),
            Key::Seconds(Tier::D) => *e = Entry::Seconds(1_000_000),
            _ => {}
        }
    }
    let under = |a: &[u8]| vec![(claim(1), Purpose::Show, held(draws(2), Base::Sampler, a))];
    let offer = |n: u64, tree: u8, entries: &[(Key, Entry)], shown: &[_]| Offer::new((n, tree), (n, tree), tree, entries, shown);
    vec![offer(1, 1, &law, &under(&[])), offer(2, 2, &law, &under(&[1])), offer(3, 2, &law, &under(&[2])), offer(4, 2, &law, &under(&[1])), offer(5, 3, &without, &[]), offer(6, 4, &loose, &under(&[]))]
}
/// Six merges, six reads of everything that is counted, one of its first entry alone, and one way to the store and back.
fn event(e: u64, play: &mut Play<Baseline>, world: &[Offer], came: &Came) {
    match e { 0..6 => play.merge_exactly(&world[e as usize], came), 6..12 => play.read(&world[e as usize - 6], |_| true), 12 => play.read(&world[5], |n| n == 0), _ => play.it.stored() }
}
#[test]
fn every_entry_is_held_or_its_loss_was_read_on_every_short_history() {
    let (world, came, visited) = (small_world(), Came::default(), AtomicU64::new(0));
    let all: u64 = (1..=LONGEST).map(|n| EVENTS.pow(n)).sum();
    // A history is a number, and its events are the digits. One of fewer events is the beginning of longer ones, and is checked event by
    // event when those are played.
    spread(EVENTS.pow(LONGEST), |n| {
        let mut play = Play::<Baseline>::new();
        let mut digits = n;
        for _ in 0..LONGEST {
            event(digits % EVENTS, &mut play, &world, &came);
            digits /= EVENTS;
            // The history that ends here is counted once: with the one of those that begin with it whose other digits are 0.
            if digits == 0 { visited.fetch_add(1, Ordering::Relaxed); }
        }
    });
    let visited = visited.into_inner();
    println!("{visited} histories of up to {LONGEST} events, of {all}");
    assert_eq!(visited, all, "the enumeration was cut short");
    for (what, n) in came.all() { println!("  {what}: {n}") }
    assert!(came.merged_with_a_read.into_inner() > 0 && came.read_for_another.into_inner() > 0 && came.partly_read.into_inner() > 0);
}

// The control of the checker: ratchets that are wrong in one thing.

#[derive(Clone, Copy, PartialEq)]
enum Fault { ReadByKey, ReadByValue, FirstIsFree, AbsentIsUnseen }
const READ_BY_KEY: u8 = 0;
const READ_BY_VALUE: u8 = 1;
const FIRST_IS_FREE: u8 = 2;
const ABSENT_IS_UNSEEN: u8 = 3;
const fn fault(n: u8) -> Fault { match n { READ_BY_KEY => Fault::ReadByKey, READ_BY_VALUE => Fault::ReadByValue, FIRST_IS_FREE => Fault::FirstIsFree, _ => Fault::AbsentIsUnseen } }
/// It works on the values of the test, and shares nothing with the crate.
struct Wrong<const N: u8> { man: Man, merges: usize, runs: Vec<u64> }
impl<const N: u8> Ratchet for Wrong<N> {
    /// Of which baseline, in which run, and what.
    type Read = (usize, u64, Named);
    fn first() -> Self { Wrong { man: if fault(N) == Fault::FirstIsFree { Man::new() } else { policy() }, merges: 0, runs: vec![] } }
    fn count(&self, o: &Offer, reads: &[Self::Read]) -> Option<Vec<(Named, Self::Read)>> {
        if !o.fits || !o.shows() || self.runs.contains(&o.run) { return None }
        let keys = self.man.keys().chain(o.man.keys().filter(|k| !self.man.contains_key(*k)));
        let all = keys.map(|k| Named { key: *k, before: self.man.get(k).cloned(), after: o.man.get(k).cloned() });
        let loose = all.filter(|n| !tight(n.after.as_ref(), n.before.as_ref()) && !(fault(N) == Fault::AbsentIsUnseen && n.after.is_none()));
        let fits = |n: &Named, (at, run, r): &Self::Read| match fault(N) {
            Fault::ReadByKey => *at == self.merges && r.key == n.key,
            Fault::ReadByValue => r == n,
            _ => *at == self.merges && *run == o.run && r == n,
        };
        Some(loose.filter(|n| !reads.iter().any(|r| fits(n, r))).map(|n| (n.clone(), (self.merges, o.run, n))).collect())
    }
    fn merge(&mut self, o: &Offer, reads: &[Self::Read]) -> bool {
        if self.count(o, reads).is_none_or(|c| !c.is_empty()) { return false }
        (self.man, self.merges) = (o.man.clone(), self.merges + 1);
        self.runs.push(o.run);
        true
    }
    fn holds(&self) -> Man { self.man.clone() }
}
/// In how many of the first histories does the checker report it? And the first report.
fn reported<R: Ratchet>(histories: u64, keys: &[Key]) -> (u64, String) {
    let (mut n, mut first) = (0, String::new());
    for i in 0..histories {
        let (offers, acts) = history(SEED + i, keys);
        let mut play = Play::<R>::new();
        for act in acts {
            match act {
                Act::Read(i, bits) => play.read(&offers[i], |n| bits >> (n % 64) & 1 == 1),
                Act::Merge(i) => if let (_, Some(why)) = play.merge(&offers[i]) {
                    if n == 0 { first = why }
                    n += 1;
                    break;
                },
                Act::Store => play.it.stored(),
            }
        }
    }
    (n, first)
}
#[test]
fn the_checker_reports_a_ratchet_that_is_wrong() {
    let (keys, histories) = (keys(), 5_000);
    assert_eq!(reported::<Baseline>(histories, &keys), (0, String::new()));
    let all = [
        ("a read fits by its key", reported::<Wrong<READ_BY_KEY>>(histories, &keys)),
        ("a read fits by its values", reported::<Wrong<READ_BY_VALUE>>(histories, &keys)),
        ("the first baseline is empty", reported::<Wrong<FIRST_IS_FREE>>(histories, &keys)),
        ("what is gone is not seen", reported::<Wrong<ABSENT_IS_UNSEEN>>(histories, &keys)),
    ];
    for (what, (n, first)) in all {
        println!("{what}: reported in {n} of {histories} histories, first: {}", first.chars().take(120).collect::<String>());
        assert!(n > 0, "not reported: {what}");
    }
}
/// And on the three traces of #569 themselves, a ratchet with the first two faults is reported where the crate is not.
#[test]
fn the_checker_reports_the_traces() {
    let world = small_world();
    fn trace<R: Ratchet>(world: &[Offer], acts: &[Act]) -> Option<String> {
        let mut play = Play::<R>::new();
        acts.iter().find_map(|a| match a { Act::Read(i, _) => { play.read(&world[*i], |_| true); None } Act::Merge(i) => play.merge(&world[*i]).1, Act::Store => None })
    }
    let another_run = [Act::Merge(0), Act::Read(1, 0), Act::Merge(2)];
    assert!(trace::<Wrong<READ_BY_KEY>>(&world, &another_run).is_some_and(|why| why.contains("shown")) && trace::<Baseline>(&world, &another_run).is_none());
    let same_values = [Act::Merge(0), Act::Read(1, 0), Act::Merge(3)];
    assert!(trace::<Wrong<READ_BY_VALUE>>(&world, &same_values).is_some() && trace::<Baseline>(&world, &same_values).is_none());
    let first = [Act::Merge(5)];
    assert!(trace::<Wrong<FIRST_IS_FREE>>(&world, &first).is_some() && trace::<Baseline>(&world, &first).is_none());
}
