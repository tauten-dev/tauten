//! The model of one writable directory: a durable state `D`, the pending changes `P` in order, each belonging to one
//! object (the data of a file, or the entries of the directory). A write of n bytes is n changes. A sync of an object
//! moves its changes into `D`. A power loss keeps any down-closed part of `P`; a kill keeps all of it.
//!
//! The requests have their meaning here and in `world/requests.tsv`. The library's interface carries the same ones; this
//! crate does not depend on it, so that the old and the present kernel run against one model that nothing else changes.

use std::collections::BTreeMap;

pub type Ino = u8;
pub type Name = &'static str;
pub const DST: Name = "dst";
pub const TMP: Name = "tmp";

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Request {
    /// The old opening: to the file that has this name, cut to nothing first, or to a new one. One move.
    Write { name: Name, bytes: Vec<u8> },
    /// Makes a new file, exclusively, and writes the bytes. Answered `Exists`, and nothing changed, when the name is
    /// taken. Several moves: the entry, then each byte.
    WriteNew { name: Name, bytes: Vec<u8> },
    /// What is left of `WriteNew` once the file is there. No kernel asks for it.
    Fill { ino: Ino, rest: Vec<u8> },
    SyncData { name: Name },
    Rename { from: Name, to: Name },
    Remove { name: Name },
    SyncEntries,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Answer { Done, Exists, Failed }
/// One move of a request: it is answered, or something of it is left.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Outcome { Answered(Answer), More(Request) }

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub struct Tree { pub entries: BTreeMap<Name, Ino>, pub data: BTreeMap<Ino, Vec<u8>> }

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Change { Link(Name, Ino), Rename(Name, Name), Unlink(Name), Cut(Ino), Byte(Ino, u8) }

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Object { Entries, Data(Ino) }

impl Change {
    pub fn object(&self) -> Object {
        match self { Change::Cut(i) | Change::Byte(i, _) => Object::Data(*i), _ => Object::Entries }
    }
}

impl Tree {
    fn apply(&mut self, change: &Change) {
        match change {
            Change::Link(n, i) => { self.entries.insert(n, *i); }
            Change::Rename(from, to) => if let Some(i) = self.entries.remove(from) { self.entries.insert(to, i); },
            Change::Unlink(n) => { self.entries.remove(n); }
            Change::Cut(i) => { self.data.insert(*i, vec![]); }
            Change::Byte(i, b) => self.data.entry(*i).or_default().push(*b),
        }
    }
    /// What the entry holds; an entry whose data never reached the disk is empty.
    pub fn content(&self, name: Name) -> Option<Vec<u8>> {
        self.entries.get(name).map(|i| self.data.get(i).cloned().unwrap_or_default())
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub struct Dir { pub durable: Tree, pub pending: Vec<Change> }

impl Dir {
    /// What a reader sees: `P` applied to `D`.
    pub fn seen(&self) -> Tree {
        let mut tree = self.durable.clone();
        self.pending.iter().for_each(|c| tree.apply(c));
        tree
    }
    fn with(&self, changes: &[Change]) -> Dir {
        let mut next = self.clone();
        next.pending.extend_from_slice(changes);
        next
    }
    fn synced(&self, object: Object) -> Dir {
        let mut next = self.clone();
        next.pending = vec![];
        for c in &self.pending {
            if c.object() == object { next.durable.apply(c) } else { next.pending.push(c.clone()) }
        }
        next.tidy()
    }
    /// Data that no entry and no pending change can reach is dropped, so that equal worlds are equal values.
    fn tidy(mut self) -> Dir {
        let held: Vec<Ino> = self.durable.entries.values().copied()
            .chain(self.pending.iter().filter_map(|c| if let Change::Link(_, i) = c { Some(*i) } else { None })).collect();
        self.durable.data.retain(|i, _| held.contains(i));
        self
    }
    /// An inode that no entry, no data and no pending change mentions.
    fn fresh(&self) -> Ino {
        let used = |i: &Ino| self.durable.data.contains_key(i) || self.durable.entries.values().any(|j| j == i)
            || self.pending.iter().any(|c| matches!(c, Change::Link(_, j) | Change::Cut(j) | Change::Byte(j, _) if j == i));
        (0..).find(|i| !used(i)).unwrap()
    }
    /// Every content that a power loss can leave as `name`.
    pub fn after(&self, name: Name) -> std::collections::BTreeSet<Option<Vec<u8>>> {
        power(self).iter().map(|w| w.durable.content(name)).collect()
    }
}

/// What one move of a request may do. Never empty; the first outcome is success where there is one.
pub fn sem(w: &Dir, request: &Request) -> Vec<(Dir, Outcome)> {
    use Outcome::{Answered, More};
    let (done, failed) = (Answered(Answer::Done), Answered(Answer::Failed));
    let seen = w.seen();
    match request {
        Request::Write { name, bytes } => {
            let (first, ino) = match seen.entries.get(name) {
                Some(i) => (Change::Cut(*i), *i),
                None => { let i = w.fresh(); (Change::Link(name, i), i) }
            };
            let changes: Vec<Change> = std::iter::once(first).chain(bytes.iter().map(|b| Change::Byte(ino, *b))).collect();
            let parts = (0..changes.len()).map(|n| (w.with(&changes[..n]), failed.clone()));
            std::iter::once((w.with(&changes), done)).chain(parts).collect()
        }
        Request::WriteNew { name, .. } if seen.entries.contains_key(name) => vec![(w.clone(), Answered(Answer::Exists)), (w.clone(), failed)],
        Request::WriteNew { name, bytes } => {
            let ino = w.fresh();
            vec![(w.with(&[Change::Link(name, ino)]), More(Request::Fill { ino, rest: bytes.clone() })), (w.clone(), failed)]
        }
        Request::Fill { ino, rest } => match rest.split_first() {
            Some((b, rest)) => vec![(w.with(&[Change::Byte(*ino, *b)]), More(Request::Fill { ino: *ino, rest: rest.to_vec() })), (w.clone(), failed)],
            None => vec![(w.clone(), done), (w.clone(), failed)],
        },
        Request::SyncData { name } => match seen.entries.get(name) {
            Some(i) => vec![(w.synced(Object::Data(*i)), done), (w.clone(), failed)],
            None => vec![(w.clone(), failed)],
        },
        Request::Rename { from, to } if seen.entries.contains_key(from) => vec![(w.with(&[Change::Rename(from, to)]), done), (w.clone(), failed)],
        Request::Remove { name } if seen.entries.contains_key(name) => vec![(w.with(&[Change::Unlink(name)]), done), (w.clone(), failed)],
        Request::Rename { .. } | Request::Remove { .. } => vec![(w.clone(), failed)],
        Request::SyncEntries => vec![(w.synced(Object::Entries), done), (w.clone(), failed)],
    }
}

/// Every change has one object, so a down-closed part is a prefix per object.
pub fn power(w: &Dir) -> Vec<Dir> {
    let mut kept: Vec<(Vec<Object>, Tree)> = vec![(vec![], w.durable.clone())];
    for c in &w.pending {
        kept = kept.into_iter().flat_map(|(cut, tree)| {
            let mut keep = None;
            if !cut.contains(&c.object()) {
                let mut t = tree.clone();
                t.apply(c);
                keep = Some((cut.clone(), t));
            }
            let mut cut = cut;
            if !cut.contains(&c.object()) { cut.push(c.object()); }
            keep.into_iter().chain([(cut, tree)])
        }).collect();
    }
    let mut all: Vec<Dir> = kept.into_iter().map(|(_, durable)| Dir { durable, pending: vec![] }.tidy()).collect();
    all.sort();
    all.dedup();
    all
}

/// Another program may create, change or remove either entry at any moment; cut to one foreign value.
pub fn others(w: &Dir) -> Vec<Dir> {
    [DST, TMP].iter().flat_map(|n| {
        let write = sem(w, &Request::Write { name: n, bytes: b"zz".to_vec() }).remove(0).0;
        let gone = w.seen().entries.contains_key(n).then(|| w.with(&[Change::Unlink(n)]));
        std::iter::once(write).chain(gone)
    }).collect()
}
