---
rfc: "2027-01-01-pool-bound-handles"
title: "A handle is accepted only by the pool that issued it"
status: draft
implementation: in-progress
authors:
  - planner
created: 2027-01-01
updated: 2027-01-01
issue: "https://github.com/tauten-dev/tauten/issues/339"
milestone: "1 · Bedrock: a green result means something"
supersedes: []
superseded_by: []
blocked_on:
  - "Owner acceptance of draft RFC"
---

# RFC: A handle is accepted only by the pool that issued it

## Summary

A `Pool` compared the slot and the generation of a handle only, so it accepted handles of
other pools. A pool now has an identity, a handle records it, and the new proved kernel
function `handle_verify` accepts a handle only if the identities match and the slot is
live. A pool can no longer be cloned, which worked before; the owner has
[accepted that](#decision-log). This does for pools what
[the RFC for cells](2027-01-01-cell-bound-stamps.md) does for stamps.

## Motivation

The first handle of every pool is slot 0, generation 0. So on `main` at `f182028`,
`b.get(handle_of_a)` returned the value of `b`, `b.remove(handle_of_a)` removed it, and a
clone accepted handles that the original issued after the clone, for another value.

## Proof obligations

- **Kernel:** in `crates/tauten-pool-kernel`,
  `handle_verify(slots: &[SlotMeta], pool: u64, handle_pool: u64, handle: RawHandle) -> bool`.
- **Theorems** (`proofs/V2Proofs/Handle.lean`), over the extracted function:
  - `handle_verify_iff`: `true` iff the pools are equal and the slot is occupied at the
    generation of the handle.
  - `handle_other_pool_refused`: different pools give `false`, for any slots and handle.
  - `handle_only_issuer`: for any assignment of identities to pools in which no two pools
    share an identity other than 0, a handle whose issuer's identity is not 0 is accepted
    exactly by that issuer, while the slot is occupied at its generation.
- **Calibration:** one claim in `proofs/Audit.lean` with all three theorems.
- **Assumed, not proved.** `Pool` is not extracted, so these are assumptions:
  1. No two pools share an identity other than 0 (the hypothesis `distinct`), and a pool
     that has issued a handle does not have 0 (the hypothesis `issued`).
  2. A pool keeps its identity from its first handle on.
  3. Every method passes the pool's own identity and slots, and the identity in the
     handle.

  Tests stand in for each; `proofs/TRUST.md` ("What the library assumes") names them.

## Behaviour

| Case | Handle |
|---|---|
| Same pool, entry still there, also after a move, `mem::swap` or `mem::take` | accepted |
| Same pool, entry removed | refused, as before |
| Another pool | refused (before: accepted if the slot and generation were live there) |
| `pool.clone()` | compile error (before: a copy in which the old handles worked; [decision log](#decision-log)) |
| Two uses of one `const` pool | two pools |

A refused handle gives `None` or `false`, as a stale one does. An existing project notices
also that handles of different pools are not `==`, even with the same slot and generation;
that a handle has 24 bytes and not 16; and that the `Debug` output ends in `..`. Handles of different pools can still have the same
`index()` and `generation()`.

The adopters that were read use `Pool` in two places, one of them a test. Neither clones a
pool or a structure that holds one.

## Design

**Identity at the first insert.** `new` is a `const fn`, which cannot read a counter, and a
`const` pool must become another pool at each use. So a pool starts with 0 and takes the
next value of a process-wide counter when it issues its first handle. `insert` has
`&mut self`, so the field is a plain `u64`, where a cell needs an atomic. So all pools
before their first insert share 0. They have issued no handle and accept none, and no handle
has 0.

**One way in.** Each method gets the slot of a handle from one private function, which calls
`handle_verify`.

**The identity stays.** A cell takes a new identity with each change. A pool must not: a
handle is meant to survive changes of other entries, and the generation covers its own.

## Compatibility and reversibility

Identities are never written out, so there is no format. Reverting restores the defect and
`Clone`, and nothing else.

## Alternatives

- **Identity per entry.** Each slot records which pool filled it, and a clone keeps those
  records and takes a new identity for later entries. Handles issued before a clone would
  then work in both, and later ones only in their own pool. It needs 8 bytes per slot and
  a change to the proved slot functions. It stays possible later ([#383](https://github.com/tauten-dev/tauten/issues/383)).
- **Put the identity into the generation.** It saves the 8 bytes and weakens the proof that
  generations never repeat.
- **A lifetime brand.** Checked at compile time, but a branded handle cannot leave its scope.

## Evidence and tests

`crates/tauten/tests/issuers.rs`, the unit tests in `crates/tauten/src/pool.rs`, and the
kernel's unit test.

### Limits

The counter would repeat after 2^64 pools. Other types that hand something out are listed in
`proofs/TRUST.md` ("Who checks the issuer"). One of them, `brand::Id`, is bound to a scope
and not to a container ([#367](https://github.com/tauten-dev/tauten/issues/367)).

## Rollout

One change to `tauten` and `tauten-pool-kernel`, in the next release, which is a major version
([#349](https://github.com/tauten-dev/tauten/issues/349)).

## Unresolved questions

1. Can a pool be cloned? Answered by the owner on 1 January 2027: no. The question and the answer
   are in the [decision log](#decision-log).
2. **Owner question: should the library tell a foreign handle from a stale one?**
   *Recommendation (not a decision; the owner decides):* not in 2.x. All methods return
   `Option` or `bool`, and a new error type would break every caller.
   *Strongest point against:* a foreign handle is always a bug in the program, and `None`
   looks like an entry that was removed.

## Decision log

- **2027-01-01:** drafted with the implementation.
- **2027-01-01: the owner accepted that `Pool` is no longer `Clone`** (question 1). In session, the
  owner was asked about "Pool: Clone removal (#360) and the closed form of #[refined] (#342). I
  recommend accepting both.", and answered:

  > yes for both

  This answers question 1 only. Question 2 is open, and this RFC stays a draft. A sound snapshot
  for undo is a possible later addition ([#383](https://github.com/tauten-dev/tauten/issues/383)).

### Question 1, as it was put

**Owner question: can a pool be cloned?** In v2.11.1 it can, and that works and is useful.
A state that holds a pool and its handles can derive `Clone`, and putting an old copy back
undoes an edit: every handle issued before the copy finds its entry in both. The defect is
only in what comes later: a handle that one of them issues after the copy can find another
entry in the other one.
This change takes the useful part away too. A clone with an identity of its own, as cells
have it and as the first version of this change did it, would refuse the old handles,
and nothing else reaches its entries.
*Recommendation (not a decision; the owner decides):* no `Clone`, and the implementation
shows that. A program that needs a copy then gets a compile error and not a pool that
answers `None` to everything. Adding `Clone` later breaks nobody, and no adopter that was
read clones a pool.
*Strongest point against:* it removes something that worked, for a defect that undo by
snapshot does not meet. What replaces it is worse. Inserting clones of the values into a
new pool gives new handles, so the program has to find and rewrite every handle it has
stored, and the handles from before the copy are of no use in it.
The other ways: a method that returns the clone together with a map from old handles to
new ones, which leaves the same rewriting to the caller; or "identity per entry" above,
which is sound and keeps undo by snapshot as it was, at 8 bytes per slot and a change
to the proved slot functions. If undo matters, that is the one to take.
