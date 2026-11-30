---
rfc: "2026-11-30-subject-bound-stamps"
title: "A stamp is bound to its subject, its incarnation and its revision"
status: accepted
implementation: complete
authors:
  - fable
created: 2026-11-30
updated: 2026-11-30
issue: https://github.com/tauten-dev/tauten/issues/96
milestone: "0.4.0"
supersedes: []
superseded_by: []
blocked_on: []
---

# RFC: A stamp is bound to its subject, its incarnation and its revision

Covers [#96](https://github.com/tauten-dev/tauten/issues/96) in milestone
0.4.0.

## Summary

`tauten::origin::Stamped<P>` records a fact with a `u64` version of its
subject and accepts any subject of the right type at that version. Two
instances that are both at version 0 are indistinguishable to it, so a stamp
minted for one is accepted by the other.

After this RFC a stamp records a **mark**: which subject, which incarnation
of it, and its revision. `Stamped::verify` accepts a subject only when all
three are equal. The comparison is a new proved kernel function,
`stamp::verify`; the carrier calls it. The trait `Versioned` is replaced by
`Marked`, which is a breaking change to a published API and the reason this
is an RFC.

What does not change: `Evidence`, `Permit` and `#[derive(Bindings)]`; the
rule that only the declaring module can mint a fact; the label of the
carrier, which stays runtime-checked and only as good as the subject's
implementation of the trait.

## Motivation

The defect is in a shipped carrier and its regression test is four lines
(from the issue):

```rust
let first = Queue { jobs: vec![4], version: 0 };
let other = Queue { jobs: vec![], version: 0 };
let stamp = first.check_later(0).expect("present in first");
assert!(stamp.verify(&other).is_err());   // fails today
```

Two consumers wait on it. A proposed downstream consumer carries captures
and check reports between calls and uses explicit owner, snapshot and
candidate bindings in place of a bare revision. The Strop boundary trial
([#110](https://github.com/tauten-dev/tauten/issues/110)) has two laws,
"a stale prepared edit refuses" and "a request bound to another buffer is
refused although its revision matches", that this carrier turns from
something each boundary tests into something the type refuses.

## Proof obligations

- **Kernel:** a new module `crates/tauten-check-kernel/src/stamp.rs`. A
  stamp is an instance of the Binding primitive with three fixed inputs.

  ```rust
  /// What a stamp is bound to.
  pub struct Mark {
      /// Which subject.
      pub subject: u64,
      /// Which incarnation of it (it changes when the subject is recreated
      /// or restored).
      pub incarnation: u64,
      /// Its revision within that incarnation.
      pub revision: u64,
  }

  pub enum Verdict { Current, OtherSubject, OtherIncarnation, Stale }

  /// Whether a stamp minted at `minted` may be used on a subject that is
  /// now at `now`. The first difference, in field order, is named.
  pub const fn verify(minted: Mark, now: Mark) -> Verdict;

  /// The next revision; `None` when the counter is exhausted.
  pub const fn advance(revision: u64) -> Option<u64>;
  ```

- **Theorems** (`proofs/Tauten/Stamp.lean`):
  - `verify_spec`: the full case table, in field order. Never fails.
  - `current_iff`: `verify m n = Current` exactly when the three fields are
    equal.
  - `other_subject_refused`: `m.subject ≠ n.subject → verify m n ≠ Current`,
    whatever the incarnations and revisions. This is #96 as a theorem.
  - `other_incarnation_refused`: equal subjects and different incarnations
    are never `Current`, also when the revisions are equal. A recreated or
    restored subject does not accept an old stamp by reusing a revision.
  - `stale_refused`: a different revision is never `Current`.
  - `verify_refl`: `verify m m = Current` (non-vacuity: an unchanged
    subject is accepted).
  - `advance_strict`: `advance r = some r' → r < r'`. A revision produced
    by `advance` has not been used before in the incarnation.
  - `advance_none_iff`: `advance r = none ↔ r = u64::MAX`. Exhaustion is a
    value the caller must handle; it never wraps.
  - `advanced_is_stale`: if `advance n.revision = some r'` then
    `verify n { n with revision := r' } = Stale`. The stamp a change
    leaves behind is refused.
- **Mutants** (`proofs/mutants.py`), with the theorems each must break. The
  sets are predictions; the measured sets are recorded in the decision log.
  - `stamp-ignores-subject` (today's behaviour): `verify_spec`,
    `current_iff`, `other_subject_refused`.
  - `stamp-ignores-incarnation`: `verify_spec`, `current_iff`,
    `other_incarnation_refused`.
  - `stamp-ignores-revision`: `verify_spec`, `current_iff`, `stale_refused`,
    `advanced_is_stale`.
  - `stamp-never-current`: `verify_spec`, `current_iff`, `verify_refl`.
  - `advance-wraps` (`wrapping_add`): `advance_strict`, `advance_none_iff`.
  - `advance-stays` (returns the same revision): `advance_strict`,
    `advanced_is_stale`.
- **Proved for a listed instance** (`crates/tauten-proof-instances`,
  `proofs/Tauten/Stamped.lean`). The example `Counter` gains an identity
  and an incarnation, and `bump` uses `advance`. Its claims become:
  `stale_refused` and `fresh_accepted` (restated over the mark),
  `other_subject_refused` and `other_incarnation_refused` (the counter is
  left unchanged), and `exhausted_unchanged` (at `u64::MAX` the action
  returns an error and changes nothing). The macro-source mutants
  `stamp-ignored` and `stale-accepted` keep their roles; `subject-not-minted`
  (the generated `mint_stamped` records a constant subject) is added and
  must break `other_subject_refused`.
- **What the two kinds of claim say.** The kernel claim says the comparison
  is right for any marks. The instance claims say one example subject
  produces and checks its mark correctly. Neither says an adopter's
  implementation of `Marked` is right: that is the producer contract below,
  and it is the reason the carrier's label stays runtime-checked.
- **Tested and unproved:** the generated `mint_stamped` for types other
  than the listed instance; the trybuild cases; the behaviour tests.

## Behaviour

```rust
use tauten::origin::{Mark, Marked, Refused, Stamped};

impl Marked for Queue {
    fn mark(&self) -> Mark {
        Mark { subject: self.id, incarnation: self.epoch, revision: self.revision }
    }
}

let stamp: Stamped<Queued> = queue.check_later(0)?;
// ... later, possibly elsewhere ...
match stamp.verify(&queue) {
    Ok(evidence) => act(evidence.redeem()),
    Err(Refused::Stale) => recheck(),
    Err(Refused::OtherSubject | Refused::OtherIncarnation) => discard(),
}
```

- `Marked` replaces `Versioned`. `Refused` replaces the unit struct `Stale`.
  `Stamped::mark()` replaces `Stamped::version()`.
- `tauten::origin` re-exports `Mark` and `advance` from the kernel crate,
  on which `tauten` already depends.
- A subject that implements only the old trait does not compile; a
  `compile_fail` doctest pins that, and the changelog has a Breaking
  section with the three-line migration.

**The producer contract**, stated on `Marked`:

1. Two subjects that the same stamp could be presented to have different
   `subject` values. Where the identity comes from is the project's choice:
   a key the subject already has, a number handed out by whatever owns the
   subjects, or a constant for a singleton.
2. A subject that is recreated, restored from a snapshot, or cloned into a
   copy that can change on its own, takes a new `incarnation` (or a new
   `subject`). A `Clone` that keeps the mark is correct only while the two
   copies cannot diverge.
3. `revision` changes with every change to state a fact may depend on, and
   never returns to an earlier value within one incarnation. Use `advance`;
   when it returns `None`, begin a new incarnation.

No clause prescribes pointer identity, a global identifier service or a
lifetime brand, as the issue asks. Moving a subject does not change its
mark. Nothing here says anything about concurrent access from outside the
process: a mark compares values the program holds.

What an existing project can notice: code that implements `Versioned` or
matches on `Stale` must change; nothing else.

## Design

- `Stamped<P>` stores the fact and a `Mark`. `verify` is
  `match stamp::verify(self.mark, subject.mark())`, mapping `Current` to
  `Evidence` and the other three to `Refused`.
- `#[evidence(.., stamped)]` generates `mint_stamped` with
  `<Subject as Marked>::mark(subject)`.
- The translated instance now reaches `tauten_check_kernel::stamp::verify`,
  so the extraction of `tauten-proof-instances` includes it; the instance
  proofs use the kernel theorems.
- Documentation: the carrier table in `origin.rs`, the three rows of
  `docs/MAPPING.md`, the sentence in the README and the known gap in
  docs/STATUS.md all drop "not bound to a subject" and state the producer
  contract.

## Compatibility and reversibility

A breaking change to `tauten::origin`, in a 0.x minor release, with no
on-disk format involved. There is no compatibility shim: keeping
`Versioned` usable would keep the defect usable. Reverting is restoring the
old trait, which no one should want.

## Alternatives

- **Keep `Versioned` and add an optional identity.** The default would be
  "no identity", which is today's defect behind a new name.
- **A generic identity** (`type Id: Eq`). It allows a wide key without
  interning, but the comparison then rests on each project's `Eq`, and the
  proof of the carrier would be about a trait method. See question 1.
- **A list of bindings compared with `binding::fresh`.** More general than
  three fields and already proved. Rejected because the three fields have
  different meanings for the caller (discard, or re-check), which a bare
  "not fresh" loses, and because a stamp should not allocate.
- **Pointer identity, generative lifetime brands, a global identifier
  service.** Excluded by the issue; brands are also dropped in
  [#30](https://github.com/tauten-dev/tauten/issues/30).
- **A `#[marked]` attribute that generates the fields and refuses
  `derive(Clone)`.** See question 2.

## Evidence and tests

- The issue's regression test, and its positive control (the same subject,
  unchanged, verifies).
- A negative control in the proofs: `stamp-ignores-subject` and
  `subject-not-minted` must each be caught by `other_subject_refused`.
- Behaviour tests: a restored subject with a reused revision is refused;
  exhaustion returns an error and leaves the subject unchanged.
- trybuild: the old trait no longer satisfies `Stamped::verify`.
- Quality, unit and the full proofs gate.

## Rollout

All in 0.4.0.

1. Kernel `stamp` module, theorems and mutants through the proofs gate.
2. `tauten::origin` and `tauten-macros`: `Marked`, `Refused`, the generated
   mint; the example instance and its claims.
3. Documentation, the Breaking changelog section, the `compile_fail`
   doctest.
4. Comment on [#110](https://github.com/tauten-dev/tauten/issues/110) that
   its "after #96" condition is met.

## Unresolved questions

1. **Owner:** the width of an identity. Default: three `u64` fields. A
   project whose natural key is wider keeps a table from that key to a
   `u64` in whatever owns the subjects; it does not hash the key, because
   equality would then depend on a collision-freeness assumption that this
   RFC does not name. Reopen for a wider or generic identity when a
   consumer shows a key that cannot be interned.
2. **Owner:** should tauten generate the mark fields and refuse a derived
   `Clone` on a marked subject? Default: no, not in 0.4.0. The contract is
   documentation plus the proved comparison. A helper is worth its syntax
   when two adopters have written the same producer by hand.
3. **Owner:** keep the names `Mark`, `Marked` and `Refused`? Default: yes.
   `Sealed` was avoided because Rust uses it for a trait that cannot be
   implemented outside its crate. A rename during implementation is
   recorded in this log.

## Decision log

- 2026-11-30: drafted from #96.
- 2026-11-30: accepted by the owner, who delegated the open questions to the defaults stated below: (1) three `u64` fields, wide keys interned by the owner of the subjects; (2) no generated helper in 0.4.0; (3) the names stand.
- 2026-11-30: implemented (#96). Measured against the predictions:
  - Kernel mutants: `stamp-ignores-subject`, `-incarnation`, `-revision` and
    `stamp-never-current` break exactly the predicted sets (the theorems
    `other_subject_refused`, `other_incarnation_refused` and `stale_refused`
    and `verify_refl` are each proved from the definition, not through
    `verify_spec`, so a mutant breaks only its own). `advance-wraps` breaks
    `advance_strict`, `advance_none_iff` and also `advanced_is_stale`, which
    is proved through `advance_strict`'s case lemma (predicted: the first
    two). `advance-stays` breaks the three predicted.
  - Instance claims. The instance file states the properties over `check` (the
    generated `mint_stamped`) for the two other-subject claims, so the
    macro mutant `subject-not-minted` breaks `check_mark`,
    `other_subject_refused` and `other_incarnation_refused` (the last also
    uses `check_mark`). The runtime mutants are `stamp-ignored` (a stale
    stamp accepted: `stale_refused`), `stale-accepted` (a current stamp
    refused: `fresh_accepted`, `exhausted_unchanged`), and the new
    `subject-ignored` and `incarnation-ignored` (`other_subject_refused`,
    `other_incarnation_refused`).
  - The translation of the instance crate contains its own copy of the
    kernel's `stamp` items (`tauten_proof_instances.tauten_check_kernel.stamp`),
    so the instance proofs unfold that copy; the kernel theorems are about
    the kernel's own translation. Both come from the same source and the
    drift check keeps them current. The same enum in two Lean files clashes
    on the root-level `Discriminant` instance Aeneas declares, so
    `proofs/extract.sh` drops the `discriminant` attribute from an enum that
    another translated crate owns.
  - `#[derive(Bindings)]`'s `revalidate` returned `Stale`; with `Stale`
    replaced, it returns `Refused::Stale` (the other two variants are never
    returned there).
  - `tauten` depends on `tauten-check-kernel` unconditionally (it was
    optional behind `fs`).
  - The `compile_fail` doctest the RFC lists would pass trivially on an
    unresolved import; the old trait not satisfying `Stamped::verify` is
    pinned by the trybuild case `tests/ui/stamped_unmarked.rs` instead.
  - The example `bump` returns `BumpError` (`Refused(Refused)` or
    `Exhausted`).
