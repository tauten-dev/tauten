//! The stored baseline, what a run loosens against it, and the one entry that moves it.
use crate::bytes::{Text, sha256};
use crate::entry::{Entry, Key, Shown};
use crate::manifest::{Change, Manifest, Stated, built_in, changes};
use crate::order::{at_least, strongest};
use tauten_verdict::hashes::Hash256;
use tauten_verdict::run::RunId;
use tauten_verdict::verdict::{ClaimId, Evidence, Green, Header};

/// One merge: the run that was merged, its tree, and each entry that it changed.
#[derive(PartialEq, Eq)]
pub struct Link {
    pub run: RunId,
    pub tree: Hash256,
    pub steps: Vec<Step>,
}
impl Clone for Link {
    fn clone(&self) -> Link {
        Link { run: self.run, tree: self.tree, steps: self.steps.iter().cloned().collect() }
    }
}
#[derive(Clone, PartialEq, Eq)]
pub struct Step {
    pub key: Key,
    /// Nothing where the entry was taken out.
    pub after: Option<Entry>,
    /// The entry after is not at least as tight as the one before, and the owner read that.
    pub read: bool,
}

/// An entry that a run does not hold as tightly as the baseline does: of which baseline, in which run and tree, under which key, and
/// what it was and would be. Only [`Baseline::count`] and [`Baseline::merge`] make one.
#[derive(Clone, PartialEq, Eq)]
pub struct Loss {
    baseline: Hash256,
    run: RunId,
    tree: Hash256,
    change: Change,
}
/// Incomparable: neither is at least as tight as the other.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Mark { Looser, Incomparable }
impl Loss {
    /// The [`Baseline::id`] that it was counted against.
    pub fn baseline(&self) -> Hash256 { self.baseline }
    pub fn run(&self) -> RunId { self.run }
    pub fn tree(&self) -> Hash256 { self.tree }
    pub fn change(&self) -> &Change { &self.change }
    pub fn mark(&self) -> Mark {
        if at_least(&self.change.before, &self.change.after) { Mark::Looser } else { Mark::Incomparable }
    }
    /// **The owner has read this change.** Whoever calls it says so; that it is the owner is owed there.
    pub fn acknowledge(&self) -> Read { Read(self.clone()) }
}
/// The owner's acknowledgement of one [`Loss`]. It fits that one and no other. Only [`Loss::acknowledge`] makes one.
pub struct Read(Loss);
impl Read {
    pub fn of(&self) -> &Loss { &self.0 }
}

/// What a run loosens and the owner has not read, entry by entry, in the order of the keys.
#[derive(PartialEq, Eq)]
pub struct Count(Vec<Loss>);
impl Count {
    pub fn unread(&self) -> &[Loss] { &self.0 }
    pub fn number(&self) -> usize { self.0.len() }
}

/// Why there is no number, or no merge.
#[derive(PartialEq, Eq)]
pub enum Refused {
    /// The green is of another run than the header.
    AnotherRun,
    /// The green, or what the files state, is of another tree than the header.
    AnotherTree,
    /// A run is merged once.
    MergedBefore,
    /// The run did not show what is promised for this claim.
    NotShown(ClaimId),
    Unread(Count),
}

/// **The stored baseline**: the built-in policy, and after that what the last run that was merged states and showed. It cannot be copied.
/// Only [`Baseline::merge`] moves it.
pub struct Baseline {
    entries: Manifest,
    history: Vec<Link>,
    id: Hash256,
}
impl Baseline {
    /// Before any merge: the built-in policy.
    pub fn first() -> Baseline {
        let (Ok(nothing), Ok(entries)) = (Manifest::of(Vec::new()), Manifest::of(built_in())) else { panic!("the built-in policy has each key once") };
        let id = sha256(Text::empty().choice(0).steps(&written(&changes(&nothing, &entries))));
        Baseline { entries, history: Vec::new(), id }
    }
    /// The hash of the built-in policy and of every merge since. So two baselines that hold the same after other merges are not one.
    pub fn id(&self) -> Hash256 { self.id }
    pub fn at(&self, key: &Key) -> Option<&Entry> { self.entries.at(key) }
    pub fn entries(&self) -> Vec<(&Key, &Entry)> {
        let mut out = Vec::new();
        for item in self.entries.items() {
            out.push((&item.key, &item.entry));
        }
        out
    }
    /// Every merge, the first one first. It is what has to be stored, with the [`id`](Baseline::id) beside it.
    pub fn history(&self) -> &[Link] { &self.history }

    /// **The count**: what this run loosens, without what is in `reads`. It moves nothing.
    pub fn count(&self, header: &Header, green: &Green, stated: &Stated, reads: &[Read]) -> Result<Count, Refused> {
        let next = self.candidate(header, green, stated)?;
        Ok(self.unread(header, &changes(&self.entries, &next), reads))
    }
    /// **The one entry that moves the baseline**, to what this run states and showed. Nothing is moved where the count is not 0.
    pub fn merge(&mut self, header: &Header, green: &Green, stated: &Stated, reads: &[Read]) -> Result<(), Refused> {
        let next = self.candidate(header, green, stated)?;
        let all = changes(&self.entries, &next);
        let count = self.unread(header, &all, reads);
        if count.number() > 0 {
            return Err(Refused::Unread(count));
        }
        self.go(next, Link { run: green.run(), tree: green.tree(), steps: written(&all) });
        Ok(())
    }
    /// A baseline from what was stored of it. Nothing, unless each link of the history is one that [`Baseline::merge`] could have added
    /// for some run, and the whole has this `id`. **The caller owes the `id`**: that it is the one that the baseline had after its last
    /// merge. With another one a history that nobody merged could be read, and the same is so of an `id` taken from the file itself.
    pub fn restored(history: Vec<Link>, id: Hash256) -> Option<Baseline> {
        let mut made = Baseline::first();
        for link in history {
            let next = made.followed(&link)?;
            made.go(next, link);
        }
        if made.id == id { Some(made) } else { None }
    }

    /// The manifest of a run: what its files state, and what it showed for each claim that they promise.
    fn candidate(&self, header: &Header, green: &Green, stated: &Stated) -> Result<Manifest, Refused> {
        if green.run() != header.run {
            return Err(Refused::AnotherRun);
        }
        if green.tree() != header.tree || stated.tree != header.tree {
            return Err(Refused::AnotherTree);
        }
        if self.has(&header.run) {
            return Err(Refused::MergedBefore);
        }
        let mut entries = Vec::new();
        for item in stated.entries.items() {
            if let Key::Promise(claim) = &item.key
                && let Some(shown) = shown_for(green, claim)
            {
                entries.push((Key::Shown(claim.clone()), Entry::Shown(shown)));
            }
            entries.push((item.key.clone(), item.entry.clone()));
        }
        let Ok(next) = Manifest::of(entries) else { panic!("what was stated has no flaw, and has nothing that was shown") };
        match next.unmet() {
            Some(claim) => Err(Refused::NotShown(claim)),
            None => Ok(next),
        }
    }
    /// The whole of a read is compared, so it fits one baseline, one run, one tree and one pair of entries.
    fn unread(&self, header: &Header, all: &[Change], reads: &[Read]) -> Count {
        let mut out = Vec::new();
        for c in all {
            if loosens(c) {
                let loss = Loss { baseline: self.id, run: header.run, tree: header.tree, change: c.clone() };
                if !reads.iter().any(|r| r.0 == loss) {
                    out.push(loss);
                }
            }
        }
        Count(out)
    }
    /// The entries after a stored link, if it is as a merge writes it.
    fn followed(&self, link: &Link) -> Option<Manifest> {
        let mut entries = Vec::new();
        for item in self.entries.items() {
            if !link.steps.iter().any(|s| s.key == item.key) {
                entries.push((item.key.clone(), item.entry.clone()));
            }
        }
        for s in link.steps.iter() {
            if let Some(e) = &s.after {
                entries.push((s.key.clone(), e.clone()));
            }
        }
        let Ok(next) = Manifest::of(entries) else { return None };
        let as_merged = !self.has(&link.run) && next.unmet().is_none() && written(&changes(&self.entries, &next)) == link.steps;
        if as_merged { Some(next) } else { None }
    }
    fn go(&mut self, next: Manifest, link: Link) {
        self.id = sha256(Text::empty().choice(1).hash(&self.id).bytes(&link.run.bytes()).hash(&link.tree).steps(&link.steps));
        self.entries = next;
        self.history.push(link);
    }
    fn has(&self, run: &RunId) -> bool { self.history.iter().any(|link| link.run == *run) }
}

/// What a run showed for a claim: the strongest of it, and nothing if there is none. `Ratchet.Shown.ofRun`.
fn shown_for(green: &Green, claim: &ClaimId) -> Option<Shown> {
    let all: Vec<Evidence> = green.lasting().iter().filter(|l| *l.claim() == *claim).map(|l| l.evidence().clone()).collect();
    Shown::checked(strongest(&all))
}
fn loosens(c: &Change) -> bool { !at_least(&c.after, &c.before) }
/// Each change as it is stored once every loss among them was read.
fn written(all: &[Change]) -> Vec<Step> {
    let mut out = Vec::new();
    for c in all {
        out.push(Step { key: c.key.clone(), after: c.after.clone(), read: loosens(c) });
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use tauten_verdict::verdict::{Base, Minimum};

    /// A history with an id that fits it, which no caller gets for one that was never merged: [`Baseline::restored`] does not rest on
    /// that alone. Each link has to be as a merge writes it.
    #[test]
    fn a_made_up_link_with_its_id_is_refused() {
        let id = |links: &[Link]| links.iter().fold(Baseline::first(), |mut b, l| {
            b.go(Manifest::of(Vec::new()).unwrap_or_else(|_| panic!()), l.clone());
            b
        }).id;
        let link = |run: u8, steps: Vec<Step>| Link { run: RunId::drawn([run; 16]), tree: Hash256([1; 32]), steps };
        let pin = |n: u8, to: Option<u8>, read: bool| Step { key: Key::Pin(Hash256([n; 32])), after: to.map(|t| Entry::Fixed(Hash256([t; 32]))), read };
        let good = vec![link(1, vec![pin(1, Some(1), false), pin(2, Some(1), false)]), link(2, vec![pin(1, Some(2), true), pin(2, None, true)])];
        assert!(Baseline::restored(good.clone(), id(&good)).is_some());

        let claim = ClaimId { kind: Hash256([1; 32]), subject: Hash256([1; 32]), statement: Hash256([1; 32]) };
        let promised = |minimum| {
            let hash = Hash256([1; 32]);
            let bounds = crate::Bounds { names: 0, commands: 0, steps: 0 };
            Step { key: Key::Promise(claim.clone()), after: Some(Entry::Promise(crate::Promise { meaning: hash, domain: hash, generator: hash, minimum, bounds })), read: false }
        };
        let cover = || tauten_verdict::coverage::Coverage::checked(tauten_verdict::coverage::Points::All).unwrap_or_else(|| panic!());
        let none = || tauten_verdict::hashes::Hashes::checked(vec![]).unwrap_or_else(|| panic!());
        for (what, second) in [
            ("a loss that nobody read", link(2, vec![pin(1, Some(2), false)])),
            ("a read of no loss", link(2, vec![pin(3, Some(1), true)])),
            ("a step that changes nothing", link(2, vec![pin(1, Some(1), false)])),
            ("one key twice", link(2, vec![pin(3, Some(1), false), pin(3, Some(1), false)])),
            ("keys in another order", link(2, vec![pin(4, Some(1), false), pin(3, Some(1), false)])),
            ("an entry of another kind", link(2, vec![Step { key: Key::Rest, after: Some(Entry::Seconds(1)), read: false }])),
            ("a run that was merged before", link(1, vec![pin(3, Some(1), false)])),
            ("a waived promise without its waiver", link(2, vec![promised(Minimum::Waived)])),
            ("a promise that was not shown", link(2, vec![promised(Minimum::Need { cover: cover(), bases: vec![Base::Kernel], assumes: none() })])),
        ] {
            let history = vec![good[0].clone(), second];
            assert!(Baseline::restored(history.clone(), id(&history)).is_none(), "{what}");
        }
    }
}
