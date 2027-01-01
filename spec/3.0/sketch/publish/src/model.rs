//! The model of one writable directory, as w05:44-66 states it: a durable state `D`, the pending changes `P` in
//! order, each belonging to one object (the data of a file, or the entries of the directory). A write of n bytes is n
//! changes. A sync of an object moves its changes into `D`. A power loss keeps any down-closed part of `P`; a kill
//! keeps all of it.
//!
//! Left open by the page and chosen here: a write to a name that exists cuts that file to nothing first and then adds
//! the bytes, and a failed request may have done any part of its work.

use std::collections::BTreeMap;
use tauten::cap::fs::{Answer, Request};
use tauten::named_only::{Bytes, EntryName, FsError, Names, NonEmpty, Sandbox};

pub type Ino = u8;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub struct Tree { pub entries: BTreeMap<EntryName, Ino>, pub data: BTreeMap<Ino, Vec<u8>> }

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Change { Link(EntryName, Ino), Rename(EntryName, EntryName), Unlink(EntryName), Cut(Ino), Byte(Ino, u8) }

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
            Change::Link(n, i) => { self.entries.insert(n.clone(), *i); }
            Change::Rename(from, to) => if let Some(i) = self.entries.remove(from) { self.entries.insert(to.clone(), i); },
            Change::Unlink(n) => { self.entries.remove(n); }
            Change::Cut(i) => { self.data.insert(*i, vec![]); }
            Change::Byte(i, b) => self.data.entry(*i).or_default().push(*b),
        }
    }
    /// What the entry holds; an entry whose data never reached the disk is empty.
    pub fn content(&self, name: &EntryName) -> Option<Vec<u8>> {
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
    fn fresh(&self) -> Ino {
        let used = |i: &Ino| self.durable.data.contains_key(i) || self.durable.entries.values().any(|j| j == i)
            || self.pending.iter().any(|c| matches!(c, Change::Link(_, j) | Change::Cut(j) | Change::Byte(j, _) if j == i));
        (0..).find(|i| !used(i)).unwrap()
    }
}

pub struct ModelDir;
impl tauten::Capability for ModelDir {
    type Request = Request;
    type Answer = Answer;
    type Model = Dir;
    fn perform(&self, _: Request) -> Answer { todo!("the real side is not part of this sketch") }
    /// The first outcome is success where there is one.
    fn sem(w: &Dir, request: &Request) -> NonEmpty<(Dir, Answer)> {
        let failed = || Answer::Failed(FsError);
        let seen = w.seen();
        let change = |changes: Vec<Change>| {
            let parts = (0..changes.len()).map(|n| (w.with(&changes[..n]), failed())).collect();
            NonEmpty((w.with(&changes), Answer::Done), parts)
        };
        match request {
            Request::Read { name, .. } => match seen.content(name) {
                Some(b) => NonEmpty((w.clone(), Answer::Bytes(Bytes(b))), vec![(w.clone(), failed())]),
                None => NonEmpty((w.clone(), failed()), vec![]),
            },
            Request::List { .. } => NonEmpty((w.clone(), Answer::Names(Names(seen.entries.into_keys().collect()))), vec![(w.clone(), failed())]),
            Request::Write { name, bytes, .. } => {
                let (first, ino) = match seen.entries.get(name) {
                    Some(i) => (Change::Cut(*i), *i),
                    None => { let i = w.fresh(); (Change::Link(name.clone(), i), i) }
                };
                change(std::iter::once(first).chain(bytes.0.iter().map(|b| Change::Byte(ino, *b))).collect())
            }
            Request::SyncData { name, .. } => match seen.entries.get(name) {
                Some(i) => NonEmpty((w.synced(Object::Data(*i)), Answer::Done), vec![(w.clone(), failed())]),
                None => NonEmpty((w.clone(), failed()), vec![]),
            },
            Request::Rename { from, to, .. } if seen.entries.contains_key(from) => change(vec![Change::Rename(from.clone(), to.clone())]),
            Request::Remove { name, .. } if seen.entries.contains_key(name) => change(vec![Change::Unlink(name.clone())]),
            Request::Rename { .. } | Request::Remove { .. } => NonEmpty((w.clone(), failed()), vec![]),
            Request::SyncEntries { .. } => NonEmpty((w.synced(Object::Entries), Answer::Done), vec![(w.clone(), failed())]),
        }
    }
    /// Every change has one object, so a down-closed part is a prefix per object.
    fn power(w: &Dir) -> NonEmpty<Dir> {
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
        NonEmpty(all.remove(0), all)
    }
    /// "another program may create, change or remove any entry at any moment" (w05:42), cut to one foreign value.
    fn others(w: &Dir) -> Vec<Dir> {
        let names = ["dst", "tmp"].map(crate::kernel::name);
        names.iter().flat_map(|n| {
            let write = <ModelDir as tauten::Capability>::sem(w, &Request::Write { dir: tauten::Slot::Store, name: n.clone(), bytes: Bytes(b"zz".to_vec()) }).0.0;
            let gone = w.seen().entries.contains_key(n).then(|| w.with(&[Change::Unlink(n.clone())]));
            std::iter::once(write).chain(gone)
        }).collect()
    }
    fn read(_: &Sandbox) -> Dir { todo!() }
    fn write(_: &Sandbox, _: &Dir) { todo!() }
    const LEAVES_OUT: &'static [&'static str] = &["permissions", "links", "sub-directories", "sizes", "space"];
}
