---
rfc: "2027-01-01-cell-bound-stamps"
title: "A stamp is accepted only by the cell that issued it"
status: accepted
implementation: complete
authors:
  - planner
created: 2027-01-01
updated: 2027-01-01
issue: "https://github.com/tauten-dev/tauten/issues/273"
milestone: "1 · Bedrock: a green result means something"
supersedes: []
superseded_by: []
blocked_on: []
---

# RFC: A stamp is accepted only by the cell that issued it

## Summary

`StateCell::commit` compared revisions only, so a stamp from one cell was accepted
by another cell at the same revision, and by the same cell if a change brought an
older revision back ([#335](https://github.com/tauten-dev/tauten/issues/335)). A cell
now has an identity of its own from one change to the next, a stamp records it, and
the new proved kernel function `stamp_verify` accepts a stamp only if both the
identity and the revision match. No signature changes.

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

The revision is part of the state, and `mutate` and `commit` lend out the whole state.
So five more stamps were accepted on `main`: one of a state that was replaced by an
older copy, rebuilt from `Rev::INITIAL`, or swapped with that of another cell; one
issued before a `mutate` that unwound half way; and one whose `commit` unwound, which
could be replayed. At revision `u64::MAX` stamps stopped becoming stale.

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
  - `stamp_refused_after_change`: if cells also have another identity after each of
    their changes, a stamp issued before a change is refused after it, at any two
    revisions.
- **Calibration:** one claim in `proofs/Audit.lean` with all five theorems. It tries
  one change, the body replaced by a panic, so it shows that the theorems depend on
  the function, not how strong they are
  ([#301](https://github.com/tauten-dev/tauten/issues/301)). By hand, and not
  repeated by any gate: dropping either comparison, inverting the first, and replacing
  "and" by "or" each break the proofs.
- **Assumed, not proved.** The identities are an input of the proved function. The
  extraction has no model of atomics or global state, so `StateCell` is not extracted,
  and these are assumptions:
  1. Distinct cells have distinct identities (the hypothesis `distinct`).
  2. A cell keeps its identity, once assigned, until its next change.
  3. It gives the identity up before each change.
  4. `commit` passes the cell's own identity and revision, and those of the stamp.

  Tests stand in for each; `proofs/TRUST.md` ("What the library assumes") names them.

## Behaviour

```rust
let stamp = alice.stamp(|a| a.balance);
bob.commit(stamp, |b, seen| b.balance = seen) // Err: "stamp of another cell: both cells are at rev 0"
```

| Case | Stamp |
|---|---|
| Same cell, unchanged, also after a move | accepted |
| Same cell, changed since | refused, as before |
| Same cell, changed since, and the change put an older or rebuilt state back, swapped in another cell's, unwound, or happened at the last revision | refused (before: accepted) |
| Same cell, another stamp refused since | accepted |
| Another cell | refused (before: accepted at an equal revision) |
| A clone of the cell, and the cell for stamps of its clone | refused, also for stamps issued before the clone |
| Two uses of one `const` cell | two cells |

An existing project notices only this:

- Code that used a stamp across cells or clones gets `Err(StaleStamp)`.
- Two `Stamped` values of different cells are no longer `==`.
- A `const` or `static` of type `&StateCell<_>` cannot be initialized with
  `&StateCell::new(..)`, because the cell now contains an atomic. Make the cell itself
  a `static`, and refer to it.
- `Debug` output of a cell or stamp ends in `..`. The identity is left out: it depends
  on what else the process did, which would break snapshot tests.

## Design

**A clone is another cell.** Two copies can change independently. If they shared an
identity, one observation could be committed once to each, which is the defect again.

**Identity on first use.** `new` is a `const fn`, which cannot read a counter. The
cell starts without an identity (0) and takes the next value of the counter when it
issues its first stamp. This is also the only correct time for a `const` cell: an
identity fixed in `new` would be copied to every use of the constant. A cell that has
issued no stamp has none to accept, so nothing is lost by waiting.

**A change ends the identity.** `mutate` and `commit` reset it to 0 before they lend
the state out, and the next stamp takes a new one. So no stamp survives a change,
whatever the closure leaves behind, and also if it never returns. No stamp that was
rightly accepted is now refused: each of these calls already promised to make earlier
stamps stale. The revision is no longer needed for the decision; it stays in the
comparison and in the error. This also covers the last revision, so `Rev::next` can
keep saturating, and needs no checked advance as in 0.4.0.

**Threads.** `stamp` takes `&self`, so two threads can ask at once. A
compare-and-exchange lets one value win, and both use it.

**The counter** starts at 1 and would repeat after 2^64 identities. At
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

- **A new identity only if the revision did not grow.** It misses a closure that
  unwinds, because nothing after the closure runs.

## Evidence and tests

The tests named above and in `proofs/TRUST.md`, and the kernel's unit test. Each of
these changes makes at least one of them fail:

- in the kernel: either comparison dropped, the first inverted, "and" replaced by "or";
- in the counter: read and written separately, one per thread, 8 bits wide, started
  at 0;
- in the cell: a clone that keeps the identity, a plain store in place of the
  exchange, a thread that loses the exchange and uses its own number, an identity
  never given up, given up after the closure, only if the revision did not grow, or by
  a refused `commit`; `commit` not giving it up; the revision not advanced;
- in the output: the identity printed, the fields of the error swapped.

### Limits

A change through a shared reference is not noticed: if the state contains a `Cell`, a
lock or an atomic, `read` and `stamp` allow changing it without `mutate`. The
documentation states this.

## Rollout

One change to `tauten` and `tauten-pool-kernel`, in the next release.

## Unresolved questions

None. The owner answered them on 1 January 2027; the questions and answers are in the
[decision log](#decision-log).

## Decision log

- **2027-01-01:** drafted with the implementation.
- **2027-01-01: accepted by the owner**, who was given the questions below with their
  recommendations and answered in two messages:

> love all the tauten recommendations

> everything else as recommended, you are unblocked from my side, well done <3

  `main` already does all three (#324), so nothing is left to implement.

### The questions and the owner's answers

1. **Owner question: is a clone another cell?**
   *Recommendation, as put to the owner:* yes. Copies that can diverge
   must not share stamps, and the error is visible where a wrong commit is not.
   *Strongest point against:* a program that keeps `cell.clone()` as a backup and puts
   it back finds its earlier stamps refused, although nothing changed.
   **Answer (owner, 2027-01-01):** as recommended. A clone is another cell.
2. **Owner question: should the error say which of the two reasons applies?**
   `StaleStamp` has two public fields, and a caller can tell a foreign stamp only if
   the revisions are equal.
   *Recommendation, as put to the owner:* leave it until 3.0. A new
   field or an enum breaks code that builds or matches the struct, as one adopter's
   test does.
   *Strongest point against:* a foreign stamp at another revision is reported as
   stale, which sends the reader to the wrong bug.
   **Answer (owner, 2027-01-01):** as recommended. The error does not say which reason applies, until a
   later major version. The next release is a major version too
   ([#349](https://github.com/tauten-dev/tauten/issues/349)); this change is not
   one of its conditions.
3. **Owner question: should every change end the identity
   ([#335](https://github.com/tauten-dev/tauten/issues/335))?** The implementation does.
   It covers a state that is put back, rebuilt or swapped, a `mutate` or `commit` that
   unwinds, and the last revision.
   *Recommendation, as put to the owner:* yes. It is a wrong pass in
   the same function, the fix is one line in one place, and it refuses only stamps that
   the documentation already called stale.
   *Strongest point against:* the revision no longer decides anything that the identity
   does not, so the cell carries two mechanisms where one would do.
   **Answer (owner, 2027-01-01):** as recommended. Every change ends the identity.
