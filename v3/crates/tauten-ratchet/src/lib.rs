//! The ratchet of tauten 3.0. A product has one stored [`Baseline`]: what its last merged run promised, showed and was allowed. A run is
//! counted against it, entry by entry, and [`Baseline::merge`] moves it.
//!
//! **What holds of it.** For every history of calls that code outside this crate can make through its public interface, every entry that
//! was ever in a baseline (a promise, its tasks, what was shown, a pin, a floor, what a strength admits, a time, a relaxation) is held at
//! least as tightly in the baseline now, or the owner read that change. An acknowledgement ([`Read`]) names the baseline, the run and its
//! tree, the key, the entry before and the entry after, and fits no other. The first baseline is the built-in policy
//! ([`built_in`]) and not the empty manifest. The baseline moves through one entry, which takes a [`Green`](tauten_verdict::verdict::Green)
//! of the judge and checks that its run and tree are those of the header. What is counted is one for each entry that is not held, after the
//! owner's reads are taken out, and the count names each entry.
//!
//! **The condition of a manifest**, which every baseline keeps. One function states it. [`Stated::checked`] holds it for the files,
//! [`Baseline::merge`] for a run, and [`Baseline::restored`] goes through the same step as a merge:
//! - a key has one entry, of the key's kind, and a budget of nothing is not stated;
//! - what was shown, a waiver and a relaxation for a promise are there only with that promise, and the last two name its meaning;
//! - a promise of nothing has its waiver;
//! - what is promised was shown. This alone is not asked of files, which cannot say what was shown.
//!
//! What a merge relies on beside it is no part of a manifest: the green, the files and the header are of one run and one tree, and the run was
//! not merged before.
//!
//! **A value has one form.** Each collection in an entry is a set with one order, whatever order it is given in: [`Bases`], [`Least`],
//! [`Shown`], and the judge's [`Hashes`](tauten_verdict::hashes::Hashes). So `==` is equality of what is said, in the changes, in the fit of
//! a read and in the ids.
//!
//! **It is known by tests only**, and nothing of this crate is proved: `tests/histories.rs` checks the sentence on generated histories and on
//! every history of a small world, with an order and a count of its own. That checker has to report each ratchet that is wrong in one thing.
//!
//! ```
//! # use tauten_ratchet::*;
//! # use tauten_verdict::verdict::{Green, Header};
//! # fn store(_: &[Link], _: [u8; 32]) {}
//! fn accept(baseline: &mut Baseline, header: &Header, green: &Green, files: &Stated, reads: &[Read]) -> bool {
//!     match baseline.merge(header, green, files, reads) {
//!         Ok(()) => { store(baseline.history(), baseline.id().0); true }
//!         Err(_) => false, // `Refused::Unread` has the count: each entry that the owner has to read
//!     }
//! }
//! ```
//!
//! **What the compiler holds.** What lasts of a run is taken from its green, and there is no way in for a list of it:
//!
//! ```compile_fail,E0308
//! # use tauten_ratchet::*;
//! # use tauten_verdict::verdict::{Green, Header};
//! fn merge(b: &mut Baseline, h: &Header, g: &Green, s: &Stated) { let _ = b.merge(h, g.lasting(), s, &[]); }
//! ```
//! Nobody makes a baseline, a loss, a read, a count or a checked manifest by hand, or changes one, or copies a baseline:
//!
//! ```compile_fail,E0451
//! # use tauten_ratchet::*;
//! fn forge(from: Baseline) -> Baseline { Baseline { history: vec![], ..from } }
//! ```
//! ```compile_fail,E0616
//! # use tauten_ratchet::*;
//! fn change(b: &mut Baseline, id: tauten_verdict::hashes::Hash256) { b.id = id; }
//! ```
//! ```compile_fail,E0451
//! # use tauten_ratchet::*;
//! fn of_another_run(read: Loss, run: tauten_verdict::run::RunId) -> Loss { Loss { run, ..read } }
//! ```
//! ```compile_fail,E0423
//! # use tauten_ratchet::*;
//! fn forge(loss: Loss) -> Read { Read(loss) }
//! ```
//! ```compile_fail,E0423
//! # use tauten_ratchet::*;
//! fn forge() -> Count { Count(vec![]) }
//! ```
//! ```compile_fail,E0616
//! # use tauten_ratchet::*;
//! fn of_another_tree(s: &mut Stated, tree: tauten_verdict::hashes::Hash256) { s.tree = tree; }
//! ```
//! ```compile_fail,E0308
//! # use tauten_ratchet::*;
//! fn copy(b: &Baseline) -> Baseline { b.clone() }
//! ```
//!
//! **What is left to the world**, and no code here can see:
//! - that who calls [`Loss::acknowledge`] is the owner, and has read it;
//! - that the `id` given to [`Baseline::restored`] is the one that the last merge left, and that there is one line: who keeps an older `id`
//!   has the older baseline, and [`Baseline::first`] begins another line;
//! - that the entries given to [`Stated::checked`] are those of that tree, a promise below the floor of its kind with its
//!   [`Waiver`](Key::Waiver) among them: the crate asks for the waiver only where nothing is owed at all. And that a relaxation which is for
//!   a promise says so;
//! - what the judge leaves to the world: that a run has an id of its own, and that the plan, the obligations and the records are those of it.
//!
//! **Known limits.** There is one baseline on one line, and nothing here knows a commit or its parents: a loss that the owner read for one
//! commit is not counted for a later one (the test `limit_lost_for_good`, and
//! [#569](https://github.com/tauten-dev/tauten/issues/569)). Another built-in policy gives another first baseline, so a stored history is
//! read only by a tool with the built-in policy that it began with.
#![forbid(unsafe_code)]
mod baseline;
mod bytes;
mod entry;
mod manifest;
mod order;
pub use baseline::{Baseline, Count, Link, Loss, Mark, Read, Refused, Step};
pub use entry::{Amount, Bases, Bounds, ClaimKind, Entry, Floor, Key, Least, Promise, Promised, Shown, Strength, Tier};
pub use manifest::{Change, Flaw, Stated, built_in};
