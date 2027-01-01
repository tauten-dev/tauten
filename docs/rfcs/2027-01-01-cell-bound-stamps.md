---
rfc: "2027-01-01-cell-bound-stamps"
title: "A stamp is accepted only by the cell that issued it"
status: draft
implementation: in-progress
authors:
  - planner
created: 2027-01-01
updated: 2027-01-01
issue: "https://github.com/tauten-dev/tauten/issues/273"
milestone: "1 · Bedrock: a green result means something"
supersedes: []
superseded_by: []
blocked_on:
  - "Owner acceptance of draft RFC"
---

# RFC: A stamp is accepted only by the cell that issued it

## Summary

`StateCell::commit` compared revisions only, so a stamp from one cell was accepted
by another cell at the same revision. A cell now has an identity, a stamp records
it, and the new proved kernel function `stamp_verify` accepts a stamp only if both
the identity and the revision match. No signature changes.

This is the first item of the draft
[v2.12 RFC](2026-12-31-v2-12-soundness-capabilities-and-ergonomics.md), on its own
so that it can be decided on its own.

## Motivation

Two accounts at revision 0: the balance read from the first can be committed to the
second. Three tests in `crates/tauten/tests/library_primitives.rs` fail on `main`
at `7dc1825` because the second cell accepts the stamp:
`a_stamp_is_refused_by_another_cell_at_the_same_revision`,
`a_clone_of_a_cell_is_another_cell` and
`each_use_of_a_constant_cell_is_another_cell`.

Version 0.4.0 fixed this
([RFC](2026-11-30-subject-bound-stamps.md),
[#96](https://github.com/tauten-dev/tauten/issues/96)). The 2.0 rewrite lost the
fix, because its regression test was not carried over.

## Proof obligations

- **Kernel:** in `crates/tauten-pool-kernel`,
  `stamp_verify(expected_cell: u64, expected_rev: u64, stamp_cell: u64, stamp_rev: u64) -> bool`.
- **Theorems** (`proofs/V2Proofs/Stamp.lean`), over the extracted function:
  - `stamp_verify_iff`: `true` iff the cells are equal and the revisions are equal.
  - `stamp_other_cell_refused`: different cells give `false`, at any revisions.
  - `stamp_stale_rev_refused`: different revisions give `false`.
  - `stamp_only_issuer`: for any assignment of identities to cells in which distinct
    cells have distinct identities, a stamp is accepted exactly by the cell that
    issued it, at the revision it was issued at.
- **Calibration:** one claim in `proofs/Audit.lean` with all four theorems. Dropping
  either comparison, inverting the first, or replacing "and" by "or" must break the
  proofs.
- **Assumed, not proved:** that distinct cells have distinct identities. Identities
  come from a process-wide atomic counter, and the extraction has no model of
  atomics or global state. This is the hypothesis `distinct` of `stamp_only_issuer`.
- **Tested and unproved:** the counter, also with threads that stamp a new cell at
  the same moment; what a clone and a `const` cell do; that `commit` passes the right
  values.

## Behaviour

```rust
let stamp = alice.stamp(|a| a.balance);
bob.commit(stamp, |b, seen| b.balance = seen) // Err: "stamp of another cell: both cells are at rev 0"
```

| Case | Stamp |
|---|---|
| Same cell, unchanged, also after a move | accepted |
| Same cell, changed since | refused, as before |
| Another cell | refused (before: accepted at an equal revision) |
| A clone of the cell, and the cell for stamps of its clone | refused, also for stamps issued before the clone |
| Two uses of one `const` cell | two cells |

An existing project notices only this:

- Code that used a stamp across cells or clones gets `Err(StaleStamp)`.
- Two `Stamped` values of different cells are no longer `==`.
- A constant reference, `const C: &StateCell<_> = &StateCell::new(..)`, does not
  compile, because the cell now contains an atomic. Make the cell itself a `static`.

## Design

**A clone is another cell.** Two copies can change independently. If they shared an
identity, one observation could be committed once to each, which is the defect again.

**Identity on first use.** `new` is a `const fn`, which cannot read a counter. The
cell starts without an identity (0) and takes the next value of the counter when it
issues its first stamp. This is also the only correct time for a `const` cell: an
identity fixed in `new` would be copied to every use of the constant. A cell that has
issued no stamp has none to accept, so nothing is lost by waiting.

**Threads.** `stamp` takes `&self`, so two threads can ask at once. A
compare-and-exchange lets one value win, and both use it.

**The counter** starts at 1 and would repeat after 2^64 cells have issued stamps. At
one per nanosecond that takes 584 years, so it is not checked.

## Compatibility and reversibility

Identities are never written out, so there is no format. Reverting restores the
defect and nothing else.

## Alternatives

- **Make `new` a normal function and count there.** Simpler, but it breaks `const`
  and `static` cells, and `Clone` would still need its own rule.
- **Remove `Clone`.** It breaks callers that clone cells without using stamps across
  them.
- **The mark of 0.4.0** (subject, incarnation, revision, all given by the project).
  It puts the identity in the hands of each `Marked` implementation, as a contract in
  prose. The cell owns its state, so it can supply the identity itself.
- **A lifetime brand.** Checked at compile time, but a branded stamp cannot leave its
  scope, and stamps exist to cross `.await` points and queues.

## Evidence and tests

The tests named above, `threads_that_stamp_a_new_cell_agree_on_its_identity`, and the
kernel's unit test. Each of these changes makes at least one of them fail: the two
comparisons dropped or inverted in turn, "and" replaced by "or", a clone that keeps
the identity, a counter that does not advance, a stamp without the cell's identity, a
`commit` that compares the stamp with itself, and a plain store in place of the
exchange.

### Limits

Within one cell a stamp is as good as its revision. `mutate` lends out the whole
state, so writing back an older copy restores its revision, and a stamp issued since
may be accepted again. At `u64::MAX` the revision stays, and stamps no longer become
stale. Version 0.4.0 covered both with an incarnation and a checked `advance`. The
documentation states this, and
`gap_restoring_an_older_state_in_place_reuses_revisions` pins the first.

## Rollout

One change to `tauten` and `tauten-pool-kernel`, in the next release.

## Unresolved questions

1. **Owner question: is a clone another cell?**
   *Recommendation (not a decision; the owner decides):* yes. Copies that can diverge
   must not share stamps, and the error is visible where a wrong commit is not.
   *Strongest point against:* a program that keeps `cell.clone()` as a backup and puts
   it back finds its earlier stamps refused, although nothing changed.
2. **Owner question: should the error say which of the two reasons applies?**
   `StaleStamp` has two public fields, and a caller can tell a foreign stamp only if
   the revisions are equal.
   *Recommendation (not a decision; the owner decides):* leave it until 3.0. A new
   field or an enum breaks code that builds or matches the struct, as one adopter's
   test does.
   *Strongest point against:* a foreign stamp at another revision is reported as
   stale, which sends the reader to the wrong bug.
3. **Owner question: should the limits above be closed now?**
   *Recommendation (not a decision; the owner decides):* in a separate issue, by
   giving the cell a new identity whenever a mutation leaves its revision not larger
   than before. It is another behaviour change and needs its own test and statement.
   *Strongest point against:* it is a known wrong pass in the same function, and the
   fix is a few lines.

## Decision log

- **2027-01-01:** drafted with the implementation.
