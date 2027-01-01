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
live. No signature changes. This does for pools what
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
  - `handle_only_issuer`: for any assignment of identities to pools in which distinct
    pools have distinct identities, a handle is accepted exactly by the pool that issued
    it, while the slot is occupied at its generation.
- **Calibration:** one claim in `proofs/Audit.lean` with all three theorems.
- **Assumed, not proved.** `Pool` is not extracted, so these are assumptions:
  1. Distinct pools have distinct identities (the hypothesis `distinct`).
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
| A clone of the pool, and the pool for handles of its clone | refused, also for handles issued before the clone |
| Two uses of one `const` pool | two pools |

A refused handle gives `None` or `false`, as a stale one does. An existing project notices
also that handles of different pools are not `==`, that a handle is 8 bytes larger, and that
the `Debug` output ends in `..`. Handles of different pools can still have the same
`index()` and `generation()`.

The adopters that were read use `Pool` in two places, one of them a test. Neither clones a
pool.

## Design

**Identity at the first insert.** `new` is a `const fn`, which cannot read a counter, and a
`const` pool must become another pool at each use. So a pool starts with 0 and takes the
next value of a process-wide counter when it issues its first handle. `insert` has
`&mut self`, so the field is a plain `u64`, where a cell needs an atomic. A pool
without an identity has issued no handle and accepts none.

**One way in.** Each method gets the slot of a handle from one private function, which calls
`handle_verify`.

**The identity stays.** A cell takes a new identity with each change. A pool must not: a
handle is meant to survive changes of other entries, and the generation covers its own.

## Compatibility and reversibility

Identities are never written out, so there is no format. Reverting restores the defect and
nothing else.

## Alternatives

- **Identity per entry.** Each slot records which pool filled it, and a clone keeps those
  records and takes a new identity for later entries. Handles issued before a clone would
  then work in both, and later ones only in their own pool. It needs 8 bytes per slot and
  a change to the proved slot functions. See question 1.
- **Put the identity into the generation.** It saves the 8 bytes and weakens the proof that
  generations never repeat.
- **A lifetime brand.** Checked at compile time, but a branded handle cannot leave its scope.

## Evidence and tests

`crates/tauten/tests/issuers.rs`, the unit tests in `crates/tauten/src/pool.rs`, and the
kernel's unit test.

### Limits

The counter would repeat after 2^64 pools. Other types that hand something out are listed in
`proofs/TRUST.md` ("Who checks the issuer"). One of them, `brand::Id`, is bound to a scope
and not to a container.

## Rollout

One change to `tauten` and `tauten-pool-kernel`, in the next release.

## Unresolved questions

1. **Owner question: does a clone refuse handles that were issued before it?**
   *Recommendation (not a decision; the owner decides):* yes. It is the rule that the owner
   accepted for cells on 1 January 2027, and the acceptance text of #339.
   *Strongest point against:* a structure that holds a pool and handles into it can no
   longer be cloned usefully, for example for an undo history. "Identity per entry" would
   allow it, and is sound.
2. **Owner question: should the library tell a foreign handle from a stale one?**
   *Recommendation (not a decision; the owner decides):* not in 2.x. All methods return
   `Option` or `bool`, and a new error type would break every caller.
   *Strongest point against:* a foreign handle is always a bug in the program, and `None`
   looks like an entry that was removed.

## Decision log

- **2027-01-01:** drafted with the implementation.
