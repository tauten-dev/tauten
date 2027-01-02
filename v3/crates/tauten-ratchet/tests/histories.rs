//! The sentence that the crate is held to, on histories of calls: every entry that was ever in the baseline is held at least as tightly
//! now, or the owner read that change. The checker ([`Play`] with its [`Log`]) is written on the values of `model`. It asks a ratchet for
//! nothing but what it counts, whether it merges and what it holds, and it says what is wrong with it. It is tried on the crate, through
//! the stored form of `tauten-records`, and on ratchets that are wrong in one thing each: it has to report every one of them.
mod draw;
mod model;
use draw::*;
use model::{E, Ev, K, Man, held as tight, policy, strongest};
use std::collections::BTreeMap;
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;
use tauten_ratchet::*;
use tauten_records::{read_acknowledgement, read_baseline, write_acknowledgement, write_baseline};
use tauten_verdict::verdict::{Base, ClaimId, Evidence, Green, Header, Minimum, Purpose};

type Showed = (ClaimId, Purpose, Evidence);
/// A run that a caller offers, and what the test knows of it.
struct Offer {
    header: Header,
    green: Green,
    /// Nothing where the crate finds a flaw in the files.
    files: Option<Stated>,
    run: u64,
    tree: u8,
    /// Are the green, and the files, of the run and the tree that the caller writes for?
    green_fits: bool,
    files_fit: bool,
    /// What the files state and the run showed for it, and what it showed for claims that the files do not promise.
    man: Man,
    beside: Man,
    /// What is wrong with the files, and with all of it.
    files_wrong: Option<String>,
    wrong: Option<String>,
    /// Two offers that say the same in other words have two numbers.
    spelling: u64,
}
impl Offer {
    /// `header`: the run and the tree that the caller writes for. The green and the files have their own.
    fn new(header: (u64, u8), run: (u64, u8), files_of: u8, entries: &[(Key, Entry)], shown: &[Showed], spelling: u64) -> Offer {
        let mut man: Man = entries.iter().map(|(k, e)| (model::key(k), model::entry(e))).collect();
        let files_wrong = model::wrong(&man, true);
        let files = Stated::checked(h(files_of), entries.to_vec()).ok();
        assert_eq!(files.is_some(), files_wrong.is_none(), "the files: {files_wrong:?}");
        let mut by_claim: BTreeMap<K, Vec<Ev>> = BTreeMap::new();
        for (c, _, e) in shown.iter().filter(|(_, p, _)| *p == Purpose::Show) { by_claim.entry(("shown", 0, model::id(c))).or_default().push(model::ev(e)) }
        let (with, beside): (Man, Man) = by_claim.into_iter().map(|(k, all)| (k, E::Shown(strongest(&all)))).partition(|(k, _)| man.contains_key(&("promise", 0, k.2)));
        man.extend(with);
        let wrong = model::wrong(&man, false);
        Offer {
            header: long_header(header.0, header.1), green: green(&long_header(run.0, run.1), shown), files, run: header.0, tree: header.1,
            green_fits: header == run, files_fit: files_of == header.1, man, beside, files_wrong, wrong, spelling,
        }
    }
}

/// An entry that is not held, as it is named to the owner.
#[derive(Clone, PartialEq, Debug)]
struct Named { key: K, before: Option<E>, after: Option<E> }

/// A ratchet, the real one or a wrong one. An offer without an answer is refused without a number.
trait Ratchet {
    type Read;
    fn first(fault: &'static str) -> Self;
    /// What is counted after these reads, and for each what the owner gives who reads it.
    fn count(&self, o: &Offer, reads: &[Self::Read]) -> Option<Vec<(Named, Self::Read)>>;
    fn merge(&mut self, o: &Offer, reads: &[Self::Read]) -> bool;
    fn holds(&self) -> Man;
    /// Another one after each merge.
    fn id(&self) -> Vec<u8>;
    /// Written down, and read again.
    fn stored(&mut self);
}
impl Ratchet for Baseline {
    type Read = Read;
    fn first(_: &'static str) -> Baseline { Baseline::first() }
    fn count(&self, o: &Offer, reads: &[Read]) -> Option<Vec<(Named, Read)>> {
        let count = Baseline::count(self, &o.header, &o.green, o.files.as_ref()?, reads).ok()?;
        assert_eq!(count.number(), count.unread().len());
        let named = |l: &Loss| {
            let c = l.change();
            assert!(l.baseline() == Baseline::id(self) && l.run() == o.header.run && l.tree() == o.header.tree, "a loss of something else");
            let n = Named { key: model::key(&c.key), before: c.before.as_ref().map(model::entry), after: c.after.as_ref().map(model::entry) };
            assert_eq!(l.mark() == Mark::Looser, tight(n.before.as_ref(), n.after.as_ref()), "the mark of {n:?}");
            (n, l.acknowledge())
        };
        let mut all: Vec<_> = count.unread().iter().map(named).collect();
        // The last one goes through its file.
        if let Some((_, read)) = all.last_mut() { *read = read_acknowledgement(&write_acknowledgement(read), &count).expect("it is of this count") }
        Some(all)
    }
    fn merge(&mut self, o: &Offer, reads: &[Read]) -> bool { o.files.as_ref().is_some_and(|files| Baseline::merge(self, &o.header, &o.green, files, reads).is_ok()) }
    fn holds(&self) -> Man { self.entries().into_iter().map(|(k, e)| (model::key(k), model::entry(e))).collect() }
    fn id(&self) -> Vec<u8> { Baseline::id(self).0.to_vec() }
    fn stored(&mut self) { *self = read_baseline(&write_baseline(self), Baseline::id(self)).unwrap_or_else(|e| panic!("it is what was stored: {e:?}")) }
}

/// A merge, as the test saw it, or a read.
struct Merge { run: u64, tree: u8 }
struct Seen { at: usize, run: u64, tree: u8, named: Named }
/// What there was. `states` are the baselines, and the first is the policy of the design, whatever the ratchet says.
struct Log { states: Vec<Man>, merges: Vec<Merge>, reads: Vec<Seen> }
fn short(k: &K) -> String { format!("{} {} {:?}", k.0, k.1, k.2.map(|h| (h[0], h[31]))) }
impl Log {
    /// Was it read, of this baseline, in this run, with these two values?
    fn was_read(&self, at: usize, run: u64, tree: u8, named: &Named) -> bool { self.reads.iter().any(|r| r.at == at && r.run == run && r.tree == tree && r.named == *named) }
    /// What the owner has to read before this is merged into the baseline number `at`.
    fn losses(&self, at: usize, next: &Man) -> Vec<Named> {
        let old = &self.states[at];
        let keys = old.keys().chain(next.keys().filter(|k| !old.contains_key(*k)));
        keys.filter(|k| !tight(next.get(*k), old.get(*k))).map(|k| Named { key: *k, before: old.get(k).cloned(), after: next.get(k).cloned() }).collect()
    }
    /// **The sentence**, after a merge: each entry of each baseline that there was, and each absence of something that relaxes, against the
    /// baseline now. Where it is not held, the owner read the loss of that key at one of the merges between.
    fn sentence(&self) -> Result<(), String> {
        let last = self.states.len() - 1;
        let now = &self.states[last];
        // At which merges did the owner read a loss of this key?
        let read_at = |k: &K, from: usize| (from..last).any(|j| {
            let named = Named { key: *k, before: self.states[j].get(k).cloned(), after: self.states[j + 1].get(k).cloned() };
            !tight(named.after.as_ref(), named.before.as_ref()) && self.was_read(j, self.merges[j].run, self.merges[j].tree, &named)
        });
        for (i, then) in self.states[..last].iter().enumerate() {
            for k in then.keys().chain(now.keys().filter(|k| !then.contains_key(*k))) {
                if !tight(now.get(k), then.get(k)) && !read_at(k, i) { return Err(format!("nobody read it: {}", short(k))) }
            }
        }
        Ok(())
    }
}

/// How often each thing came up. A case that never does shows nothing.
#[derive(Default)]
struct Came([AtomicU64; CASES.len()]);
const CASES: [&str; 13] = [
    "merged", "merged after a read", "refused, unread", "refused, and a read of the same key did not fit", "refused, some of it read", "a green of another run or tree", "files of another tree",
    "files with a flaw", "promised, and not shown", "merged before", "read in one spelling and merged in another", "stored and read", "shown for no promise",
];
impl Came {
    fn add(&self, case: &str) { self.0[CASES.iter().position(|c| *c == case).expect("a case")].fetch_add(1, Ordering::Relaxed); }
    fn all(&self) -> Vec<(&'static str, u64)> { CASES.into_iter().zip(&self.0).map(|(c, n)| (c, n.load(Ordering::Relaxed))).collect() }
}

/// **The checker**: one history on one ratchet. Each call says what is wrong with the ratchet, if something is.
struct Play<R: Ratchet> { it: R, reads: Vec<R::Read>, log: Log, spelled: Vec<(u64, u64)> }
impl<R: Ratchet> Play<R> {
    fn new(fault: &'static str) -> Play<R> { Play { it: R::first(fault), reads: vec![], log: Log { states: vec![policy()], merges: vec![], reads: vec![] }, spelled: vec![] } }
    fn holds(&self) -> Result<(), String> {
        let (holds, known) = (self.it.holds(), self.log.states.last().expect("there is a first one"));
        if let Some(why) = model::wrong(&holds, false) { return Err(format!("the baseline breaks the condition of a manifest: {why}")) }
        if holds != *known { return Err("the baseline is not what the last merged run states and showed, or the built-in policy".into()) }
        Ok(())
    }
    /// The owner reads the losses of this offer that `which` picks.
    fn read(&mut self, o: &Offer, mut which: impl FnMut(usize) -> bool) {
        for (i, (named, read)) in self.it.count(o, &self.reads).into_iter().flatten().enumerate() {
            if which(i) {
                self.log.reads.push(Seen { at: self.log.merges.len(), run: o.run, tree: o.tree, named });
                self.reads.push(read);
                self.spelled.push((o.run, o.spelling));
            }
        }
    }
    fn store(&mut self, came: &Came) -> Result<(), String> {
        let id = self.it.id();
        self.it.stored();
        came.add("stored and read");
        if self.it.id() != id { return Err("the stored form is of another baseline".into()) }
        self.holds()
    }
    fn merge(&mut self, o: &Offer, came: &Came) -> Result<(), String> {
        let at = self.log.merges.len();
        let again = self.log.merges.iter().any(|m| m.run == o.run);
        let losses = self.log.losses(at, &o.man);
        let unread: Vec<Named> = losses.iter().filter(|n| !self.log.was_read(at, o.run, o.tree, n)).cloned().collect();
        let counts = o.green_fits && o.files_fit && o.wrong.is_none() && !again;
        let count = self.it.count(o, &self.reads).map(|all| all.into_iter().map(|(n, _)| n).collect::<Vec<_>>());
        let id = self.it.id();

        let merged = self.it.merge(o, &self.reads);
        if merged {
            self.log.merges.push(Merge { run: o.run, tree: o.tree });
            self.log.states.push(self.it.holds());
            self.log.sentence()?;
            if !counts { return Err(format!("a run is merged that is to be refused: green {}, files {}, {:?}, merged before {again}", o.green_fits, o.files_fit, o.wrong)) }
            if !unread.is_empty() { return Err(format!("merged, and this is unread: {}", short(&unread[0].key))) }
            self.log.states[at + 1] = o.man.clone();
            if self.it.id() == id { return Err("a merge, and the id is the one before".into()) }
        } else {
            if counts && unread.is_empty() { return Err("refused, and nothing is against it".into()) }
            if self.it.id() != id { return Err("a refusal changes the id".into()) }
        }
        self.holds()?;
        match &count {
            None if counts => return Err("there is no number".into()),
            Some(_) if !counts => return Err("there is a number for a run that is to be refused".into()),
            Some(all) if all.len() != unread.len() || !unread.iter().all(|n| all.contains(n)) => return Err(format!("{} are counted, and {} are unread", all.len(), unread.len())),
            _ => {}
        }

        came.add(if merged { "merged" } else if !o.green_fits { "a green of another run or tree" } else if !o.files_fit { "files of another tree" } else if o.files_wrong.is_some() { "files with a flaw" }
            else if o.wrong.is_some() { "promised, and not shown" } else if again { "merged before" } else { "refused, unread" });
        if merged && !losses.is_empty() {
            came.add("merged after a read");
            if self.spelled.iter().any(|(run, s)| *run == o.run && *s != o.spelling) && !self.spelled.contains(&(o.run, o.spelling)) { came.add("read in one spelling and merged in another") }
        }
        if merged && !o.beside.is_empty() { came.add("shown for no promise") }
        if counts && !merged {
            if self.log.reads.iter().any(|r| unread.iter().any(|n| n.key == r.named.key)) { came.add("refused, and a read of the same key did not fit") }
            if unread.len() < losses.len() { came.add("refused, some of it read") }
        }
        Ok(())
    }
    fn act(&mut self, offers: &[Offer], act: &Act, came: &Came) -> Result<(), String> {
        match act { Act::Read(i, bits) => { self.read(&offers[*i], |n| bits >> (n % 64) & 1 == 1); Ok(()) } Act::Merge(i) => self.merge(&offers[*i], came), Act::Store => self.store(came) }
    }
}

// Generated histories.

const SEED: u64 = 567_569_600;
const HISTORIES: u64 = 120_000;

/// What an offer is made from, so that the same can be offered again in other words.
#[derive(Clone)]
struct Recipe { header: (u64, u8), run: (u64, u8), files_of: u8, entries: Vec<(Key, Entry)>, shown: Vec<Showed> }
struct Made { offers: Vec<Offer>, recipes: Vec<Recipe> }
impl Made {
    fn add(&mut self, r: Recipe) {
        self.offers.push(Offer::new(r.header, r.run, r.files_of, &r.entries, &r.shown, self.offers.len() as u64));
        self.recipes.push(r);
    }
    /// The last offer in other words: each list in another order, with a member twice, and what was shown comes in another order.
    fn respelled(&mut self, d: &mut Draw) {
        let mut r = self.recipes.last().expect("there is one").clone();
        d.shuffle(&mut r.entries);
        d.shuffle(&mut r.shown);
        let mut other = |all: &[Base]| {
            let mut all = all.to_vec();
            if let Some(b) = all.first().copied() && d.one_in(2) { all.push(b) }
            d.shuffle(&mut all);
            all
        };
        for (_, e) in &mut r.entries {
            match e {
                Entry::Promise(p) => if let Minimum::Need { cover, bases, assumes } = p.minimum.minimum() { p.minimum = Least::of(Minimum::Need { cover: cover.clone(), bases: other(bases), assumes: assumes.clone() }) },
                Entry::Admits(b) | Entry::Floor(Floor::Need { bases: b, .. }) => *b = bases(&other(b.list())),
                _ => {}
            }
        }
        self.add(r);
    }
    /// The next run of a caller: a commit that changes a few entries of an earlier one, or the same again.
    fn offer(&mut self, d: &mut Draw, keys: &[Key]) {
        let mut entries = if self.recipes.is_empty() || d.one_in(12) { built_in() } else { d.of(&self.recipes).entries };
        if !d.one_in(4) {
            for _ in 0..1 + d.below(3) {
                let key = d.of(keys);
                entries.retain(|(k, _)| *k != key);
                if !d.one_in(4) { let e = d.entry(&key); entries.push((key, e)) }
            }
        }
        // As a rule what is for a promise has it, or the files are refused.
        if !d.one_in(15) { mend(&mut entries) }
        let mut shown = vec![];
        for (k, e) in &entries {
            let (Key::Promise(c), Entry::Promise(p)) = (k, e) else { continue };
            if let Minimum::Need { cover, bases, assumes } = p.minimum.minimum() && let Some(base) = bases.first() && !d.one_in(12) {
                // As a rule without an assumption, as an engine does that runs again.
                let assumes = if d.one_in(3) { assumes.clone() } else { set(&[]) };
                shown.push((c.clone(), Purpose::Show, Evidence::Held { cover: cover.clone(), base: *base, assumes }));
            }
            for _ in 0..d.below(5) / 3 { shown.push((c.clone(), d.of(&[Purpose::Show, Purpose::Show, Purpose::FreshDraw]), d.evidence())) }
        }
        if d.one_in(8) { shown.push((d.of(&[claim(2), claim(3)]), Purpose::Show, d.evidence())) }
        let n = self.offers.len() as u64 + 1;
        // Now and then an id that another run has, which the world should not do.
        let run = (if d.one_in(8) { 1 + d.below(n) } else { n }, 1 + d.below(2) as u8);
        let header = match d.below(20) { 0 => (run.0 + 1, run.1), 1 => (run.0, 3 - run.1), _ => run };
        let files_of = if d.one_in(25) { 3 - header.1 } else { header.1 };
        self.add(Recipe { header, run, files_of, entries, shown });
    }
}
/// A waiver for each promise of nothing, and no waiver or relaxation for a promise that is not there, or that has another meaning.
fn mend(entries: &mut Vec<(Key, Entry)>) {
    let promises: Vec<(ClaimId, Promise)> = entries.iter().filter_map(|(k, e)| match (k, e) { (Key::Promise(c), Entry::Promise(p)) => Some((c.clone(), p.clone())), _ => None }).collect();
    let meaning_of = |c: &ClaimId| promises.iter().find(|(d, _)| d == c).map(|(_, p)| p.meaning);
    entries.retain(|(k, e)| match (k, e) { (Key::Waiver(c), _) => meaning_of(c).is_some(), (_, Entry::Relaxation { of: Some(p), .. }) => meaning_of(&p.claim).is_some(), _ => true });
    for (k, e) in entries.iter_mut() {
        match (&*k, e) {
            (Key::Waiver(c), Entry::Waiver { meaning, .. }) => *meaning = meaning_of(c).expect("it is there"),
            (_, Entry::Relaxation { of: Some(p), .. }) => p.meaning = meaning_of(&p.claim).expect("it is there"),
            _ => {}
        }
    }
    for (c, p) in &promises {
        let waiver = Key::Waiver(c.clone());
        if *p.minimum.minimum() == Minimum::Waived && entries.iter().all(|(k, _)| *k != waiver) { entries.push((waiver, Entry::Waiver { meaning: p.meaning, content: h(1) })) }
    }
}
enum Act { Read(usize, u64), Merge(usize), Store }
/// A history: its offers, and what is done with them in which order.
fn history(seed: u64, keys: &[Key]) -> (Vec<Offer>, Vec<Act>) {
    let mut d = Draw(seed);
    let (mut made, mut acts) = (Made { offers: vec![], recipes: vec![] }, vec![]);
    for _ in 0..2 + d.below(5) {
        made.offer(&mut d, keys);
        let i = if d.one_in(5) { d.below(made.offers.len() as u64) as usize } else { made.offers.len() - 1 };
        // One in four of the reads leaves something out: a bit for each loss.
        if !d.one_in(3) { acts.push(Act::Read(i, if d.one_in(4) { d.below(u64::MAX) } else { u64::MAX })) }
        let j = if d.one_in(6) { made.respelled(&mut d); made.offers.len() - 1 } else if d.one_in(4) { d.below(made.offers.len() as u64) as usize } else { i };
        acts.push(Act::Merge(j));
        if d.one_in(6) { acts.push(Act::Store) }
    }
    (made.offers, acts)
}
/// What the checker says of the ratchet on this history.
fn played<R: Ratchet>(fault: &'static str, seed: u64, keys: &[Key], came: &Came) -> Result<(), String> {
    let (offers, acts) = history(seed, keys);
    let mut play = Play::<R>::new(fault);
    play.holds()?;
    acts.iter().try_for_each(|act| play.act(&offers, act, came))
}
/// Work in six threads at most, as the machine is shared.
fn spread(n: u64, work: impl Fn(u64) + Sync) {
    let next = AtomicU64::new(0);
    thread::scope(|s| { for _ in 0..6 { s.spawn(|| loop { let i = next.fetch_add(1, Ordering::Relaxed); if i >= n { break } work(i) }); } });
}

#[test]
fn every_entry_is_held_or_its_loss_was_read_on_generated_histories() {
    let (came, keys) = (Came::default(), keys());
    spread(HISTORIES, |i| if let Err(why) = played::<Baseline>("", SEED + i, &keys, &came) { panic!("the history {i}: {why}") });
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

/// Six runs: a law that is shown; the same commit under an assumption, under another one, and under the first again; the law waived, with
/// another meaning; and a policy that is looser in three entries.
fn small_world() -> Vec<Offer> {
    let need = Minimum::Need { cover: draws(2), bases: vec![Base::Sampler], assumes: set(&[1, 2]) };
    let law = [built_in(), vec![(Key::Promise(claim(1)), Entry::Promise(promise(need))), (Key::Pin(h(1)), Entry::Fixed(h(1)))]].concat();
    let waived = Entry::Promise(Promise { meaning: h(2), ..promise(Minimum::Waived) });
    let without = [built_in(), vec![(Key::Pin(h(1)), Entry::Fixed(h(2))), (Key::Promise(claim(1)), waived), (Key::Waiver(claim(1)), Entry::Waiver { meaning: h(2), content: h(1) })]].concat();
    let mut loose = law.clone();
    for (k, e) in &mut loose {
        match k {
            Key::Floor(ClaimKind::Law, Tier::D) => *e = Entry::Floor(Floor::Waived),
            Key::Admits(Strength::Proved) => *e = Entry::Admits(bases(&[Base::Sampler, Base::Kernel])),
            Key::Seconds(Tier::D) => *e = Entry::Seconds(1_000_000),
            _ => {}
        }
    }
    let under = |a: &[u8]| vec![(claim(1), Purpose::Show, held(draws(2), Base::Sampler, a))];
    let offer = |n: u64, tree: u8, entries: &[(Key, Entry)], shown: &[_]| Offer::new((n, tree), (n, tree), tree, entries, shown, n);
    vec![offer(1, 1, &law, &under(&[])), offer(2, 2, &law, &under(&[1])), offer(3, 2, &law, &under(&[2])), offer(4, 2, &law, &under(&[1])), offer(5, 3, &without, &[]), offer(6, 4, &loose, &under(&[]))]
}
/// Six merges, six reads of everything that is counted, one of its first entry alone, and one way to the store and back.
fn event(e: u64) -> Act { match e { 0..6 => Act::Merge(e as usize), 6..12 => Act::Read(e as usize - 6, u64::MAX), 12 => Act::Read(5, 1), _ => Act::Store } }
#[test]
fn every_entry_is_held_or_its_loss_was_read_on_every_short_history() {
    let (world, came, visited) = (small_world(), Came::default(), AtomicU64::new(0));
    let all: u64 = (1..=LONGEST).map(|n| EVENTS.pow(n)).sum();
    // A history is a number, and its events are the digits. One of fewer events is the beginning of longer ones, and is checked event by
    // event when those are played.
    spread(EVENTS.pow(LONGEST), |n| {
        let mut play = Play::<Baseline>::new("");
        let mut digits = n;
        for _ in 0..LONGEST {
            if let Err(why) = play.act(&world, &event(digits % EVENTS), &came) { panic!("the history {n}: {why}") }
            digits /= EVENTS;
            // The history that ends here is counted once: with the one of those that begin with it whose other digits are 0.
            if digits == 0 { visited.fetch_add(1, Ordering::Relaxed); }
        }
    });
    let visited = visited.into_inner();
    println!("{visited} histories of up to {LONGEST} events, of {all}");
    assert_eq!(visited, all, "the enumeration was cut short");
    for (what, n) in came.all() {
        println!("  {what}: {n}");
        assert!(n > 0 || !["merged after a read", "refused, and a read of the same key did not fit", "refused, some of it read", "stored and read"].contains(&what), "never: {what}");
    }
}

// The checker, tried as a mechanism: ratchets that are wrong in one thing.

const FAULTS: [&str; 26] = [
    "a read fits by its key", "a read fits by its values", "a read fits another tree", "a read fits one spelling only", "a read fits for good",
    "the first baseline is empty", "what is gone is not counted", "a new relaxation is not counted", "what cannot be compared is not counted", "a lower minimum is not counted",
    "what is tighter is counted", "the count names an entry twice", "nothing has to be read", "everything is refused",
    "a green of another run or tree is accepted", "files of another tree are accepted", "files with a flaw are accepted", "what was not shown is accepted", "a run is merged twice",
    "new entries are dropped", "what was shown for no promise is kept", "what was shown before is kept", "keys are told apart by their first byte", "a refusal moves the baseline",
    "the store forgets the runs", "the store forgets what was shown",
];
/// It works on the values of the test, and shares nothing with the crate. Without a fault it is right, by the same checker.
struct Wrong { fault: &'static str, man: Man, merges: usize, runs: Vec<u64> }
impl Wrong {
    fn is(&self, fault: &str) -> bool {
        assert!(FAULTS.contains(&fault), "{fault}");
        self.fault == fault
    }
    fn next(&self, o: &Offer) -> Man {
        let mut man = o.man.clone();
        if self.is("what was shown for no promise is kept") { man.extend(o.beside.clone()) }
        if self.is("what was shown before is kept") {
            for (k, e) in &self.man { if k.0 == "shown" && man.contains_key(&("promise", 0, k.2)) { man.entry(*k).or_insert(e.clone()); } }
        }
        if self.is("new entries are dropped") { man.retain(|k, _| self.man.contains_key(k)) }
        if self.is("keys are told apart by their first byte") {
            let mut seen = vec![];
            man.retain(|k, _| { let begin = (k.0, k.1, k.2.map(|h| h[0])); let new = !seen.contains(&begin); seen.push(begin); new });
        }
        man
    }
}
impl Ratchet for Wrong {
    /// Of which baseline, in which run and tree, in which spelling, and what.
    type Read = (usize, u64, u8, u64, Named);
    fn first(fault: &'static str) -> Wrong {
        let mut it = Wrong { fault, man: policy(), merges: 0, runs: vec![] };
        if it.is("the first baseline is empty") { it.man.clear() }
        it
    }
    fn count(&self, o: &Offer, reads: &[Self::Read]) -> Option<Vec<(Named, Self::Read)>> {
        let refused = [
            (!o.green_fits, "a green of another run or tree is accepted"), (!o.files_fit, "files of another tree are accepted"), (o.files_wrong.is_some(), "files with a flaw are accepted"),
            (o.files_wrong.is_none() && o.wrong.is_some(), "what was not shown is accepted"), (self.runs.contains(&o.run), "a run is merged twice"),
        ];
        if refused.iter().any(|(against, fault)| *against && !self.is(fault)) { return None }
        let next = self.next(o);
        let keys = self.man.keys().chain(next.keys().filter(|k| !self.man.contains_key(*k)));
        let all = keys.map(|k| Named { key: *k, before: self.man.get(k).cloned(), after: next.get(k).cloned() });
        let counted = |n: &Named| {
            let (now, then) = (n.after.as_ref(), n.before.as_ref());
            let unseen = self.is("what is gone is not counted") && now.is_none() || self.is("a new relaxation is not counted") && then.is_none() || self.is("what cannot be compared is not counted") && !tight(then, now)
                || self.is("a lower minimum is not counted") && matches!((now, then), (Some(E::Promise(a, _, b)), Some(E::Promise(c, _, d))) if a == c && b == d);
            !tight(now, then) && !unseen || self.is("what is tighter is counted") && now != then
        };
        let fits = |n: &Named, (at, run, tree, spelling, r): &Self::Read| {
            let (baseline, same_run) = (*at == self.merges, *run == o.run);
            match self.fault {
                "a read fits by its key" => baseline && r.key == n.key,
                "a read fits by its values" => r == n,
                "a read fits for good" => same_run && *tree == o.tree && r == n,
                "a read fits another tree" => baseline && same_run && r == n,
                "a read fits one spelling only" => baseline && same_run && *tree == o.tree && r == n && *spelling == o.spelling,
                _ => baseline && same_run && *tree == o.tree && r == n,
            }
        };
        let mut out: Vec<_> = all.filter(counted).filter(|n| !reads.iter().any(|r| fits(n, r))).map(|n| (n.clone(), (self.merges, o.run, o.tree, o.spelling, n))).collect();
        if let (true, Some(first)) = (self.is("the count names an entry twice"), out.first().cloned()) { out.push(first) }
        Some(out)
    }
    fn merge(&mut self, o: &Offer, reads: &[Self::Read]) -> bool {
        let Some(count) = self.count(o, reads) else { return false };
        if self.is("everything is refused") { return false }
        if !count.is_empty() && !self.is("nothing has to be read") {
            if self.is("a refusal moves the baseline") { self.man = self.next(o) }
            return false;
        }
        (self.man, self.merges) = (self.next(o), self.merges + 1);
        self.runs.push(o.run);
        true
    }
    fn holds(&self) -> Man { self.man.clone() }
    fn id(&self) -> Vec<u8> { vec![self.merges as u8] }
    fn stored(&mut self) {
        if self.is("the store forgets the runs") { self.runs.clear() }
        if self.is("the store forgets what was shown") { self.man.retain(|k, _| k.0 != "shown") }
    }
}
#[test]
fn the_checker_reports_each_ratchet_that_is_wrong() {
    let (keys, came) = (keys(), Came::default());
    // Without a fault it is not reported, so what is reported below is the fault.
    spread(5_000, |i| assert_eq!(played::<Wrong>("", SEED + i, &keys, &came), Ok(())));
    spread(FAULTS.len() as u64, |f| {
        let fault = FAULTS[f as usize];
        let report = (0..HISTORIES).find_map(|i| played::<Wrong>(fault, SEED + i, &keys, &came).err().map(|why| (i + 1, why)));
        let (n, why) = report.unwrap_or_else(|| panic!("not reported in {HISTORIES} histories: {fault}"));
        println!("{fault}: reported in history {n}: {why}");
    });
    println!("{} wrong ratchets, and each is reported", FAULTS.len());
}
/// And on the traces of #569 themselves, by the sentence, where the crate is not.
#[test]
fn the_checker_reports_the_traces() {
    let (world, came) = (small_world(), Came::default());
    let traces: [(&str, &[Act]); 3] = [
        ("a read fits by its key", &[Act::Merge(0), Act::Read(1, u64::MAX), Act::Merge(2)]),
        ("a read fits by its values", &[Act::Merge(0), Act::Read(1, u64::MAX), Act::Merge(3)]),
        ("the first baseline is empty", &[Act::Merge(5)]),
    ];
    for (fault, acts) in traces {
        let (mut wrong, mut right) = (Play::<Wrong>::new(fault), Play::<Baseline>::new(""));
        let said = acts.iter().find_map(|a| wrong.act(&world, a, &came).err()).expect("it is reported");
        assert!(said.starts_with("nobody read it"), "{said}");
        for a in acts { assert_eq!(right.act(&world, a, &came), Ok(())) }
    }
}
