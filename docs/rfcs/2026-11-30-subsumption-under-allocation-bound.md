---
rfc: "2026-11-30-subsumption-under-allocation-bound"
title: "Subsumption for a function that is total under the allocation bound"
status: accepted
implementation: complete
authors:
  - fable
created: 2026-11-30
updated: 2026-11-30
issue: https://github.com/tauten-dev/tauten/issues/89
milestone: "0.4.0"
supersedes: []
superseded_by: []
blocked_on: []
---

# RFC: Subsumption for a function that is total under the allocation bound

Covers [#89](https://github.com/tauten-dev/tauten/issues/89), the first
pickup of milestone 0.4.0.

## Summary

A kernel function that grows a `Vec` can never have a theorem of the shape
`∀ args, f args ⦃ _ ⦄`, because the Aeneas model of `Vec::push` fails at
`usize::MAX` elements. Its arithmetic and indexing findings therefore stay
open however completely the function is proved.

This RFC lets such a function be credited when its `total` theorem has, as
its **only** hypotheses, instances of one named assumption that tauten
ships: `ALLOC.object-size`, "no slice or `Vec` occupies more than
`isize::MAX` bytes", applied to the function's own input collections. The
finding is then reported as **subsumed under** that assumption, counted apart
from unconditional subsumption, and never called proved.

What does not change: a theorem with any other hypothesis (sortedness, a
caller bound, a project's own named assumption) grants no credit; an
unconditional total theorem is credited exactly as today; a project that
uses no assumption sees the same output.

## Motivation

- **Writfold:** 7 kernel findings remain in `plan::splice`, whose theorems
  need `nodes.len() + count ≤ usize::MAX`
  ([adoption record](https://github.com/writfold-dev/writfold/blob/010420beb1174a610754a555429fa1da8adc143b/docs/writfold/tauten-adoption.md));
  docs/STATUS.md lists them under known gaps. They close under this RFC
  only if `count` is the length of an input collection. If it is an
  integer argument, the hypothesis is a caller bound, and the findings stay
  open, correctly.
- **Strop:** all five public `intervals` functions push to an output vector
  and each headline theorem carries a room hypothesis, for example
  [`cover_spec`: `2 * coverage.val.length + 2 < Usize.max`](https://github.com/stropdev/strop/blob/a143c297c57aa23a2ea3ec7bd0f7a423b676ee34/proofs/Kernel/Intervals.lean#L602).
  An advisory kernel-tier run reports 20 obligations in `intervals.rs`; none
  can be subsumed.
- **Gripsack** names this issue as one of the two things that would make a
  required kernel check say more than its own audit
  ([gripsack#419](https://github.com/gripsack-dev/gripsack/issues/419)).

Adopters read the residue as missing proof work. It is not: no further proof
can remove it.

## Proof obligations

- **Kernel, the claim's `total` fact:** new in `outcome`. Today the shell
  computes `Facts.total` as "the audit printed `TOTAL` for the declared
  theorem". That becomes a kernel decision over what the audit found:

  ```rust
  /// What the audit found about the theorem a claim names as `total`.
  pub enum Shape {
      /// `∀ args, f args ⦃ _ ⦄`, no hypothesis.
      Total,
      /// The same, where every hypothesis is an instance of a named
      /// assumption over one of the function's own input collections.
      TotalUnder,
      /// Anything else: absent, another hypothesis, not a triple about `f`
      /// applied to exactly its arguments.
      Other,
  }
  /// Whether a claim's `total` is accepted. `declared`: the claim names a
  /// `total` theorem. `assumes`: it declares at least one named assumption.
  /// `admitted`: every assumption it declares is one tauten admits for
  /// subsumption, in tauten's own definition.
  pub const fn total_ok(declared: bool, shape: Shape, assumes: bool, admitted: bool) -> bool;
  ```

  `total_ok` is `true` when `declared` is `false`; otherwise `true` for
  `Total`, `assumes && admitted` for `TotalUnder`, and `false` for `Other`.
- **Kernel, what a recorded claim may ground:** new in `subsume`:

  ```rust
  pub enum Ground { Unconditional, Assumed, None }
  pub const fn ground(badge: Badge, total: bool, admitted: bool) -> Ground;

  pub enum Credit { Subsumed, SubsumedUnder, Owed, Open }
  pub const fn credit(tier: Tier, finding: Finding, listed: bool,
                      ground: Ground, fresh: bool) -> Credit;
  ```

  `ground` is `Unconditional` for `(Proved, total)`, `Assumed` for
  `(ProvedUnder, total, admitted)` and `None` otherwise. `credit` calls the
  existing `standing` with `proved = (ground ≠ None)` and splits `Subsumed`
  by the ground; `Owed` and `Open` are `standing`'s.
- **Theorems** (`proofs/Tauten/Outcome.lean` and
  `proofs/Tauten/Subsume.lean`):
  - `total_ok_spec`: the full case table. Never fails.
  - `unnamed_hypothesis_never_total`: `total_ok true Other a m = false`. A
    theorem with a hypothesis that is not an admitted assumption instance
    never satisfies a declared `total`.
  - `under_needs_admitted`: `total_ok true TotalUnder a m = true ↔ a ∧ m`.
  - `ground_spec`: the full case table.
  - `unconditional_iff`: `ground b t m = Unconditional ↔ b = Proved ∧ t`.
    The existing rule, unchanged.
  - `assumed_iff`: `ground b t m = Assumed ↔ b = ProvedUnder ∧ t ∧ m`.
  - `unadmitted_never_grounds`: with `m = false`, `ground` is
    `Unconditional` or `None`.
  - `credit_spec`: the full case table.
  - `credit_agrees_with_standing`: for `ground ≠ Assumed`, `credit` equals
    `standing` with `proved = (ground = Unconditional)` (today's verdicts are
    unchanged for every claim without an admitted assumption).
  - `assumed_never_plain`: `ground = Assumed → credit … ≠ Subsumed`. The
    weaker label is never dropped.
  - `none_never_credits`: `ground = None → credit … = Open`.
- **Mutants** (`proofs/mutants.py`), with the theorems each must break. The
  sets are predictions; the measured sets from `proofs try` are recorded in
  the decision log, and a difference is explained there, not edited away.
  - `other-shape-is-total` (`Other` treated as `TotalUnder`):
    `total_ok_spec`, `unnamed_hypothesis_never_total`.
  - `under-without-admitted` (`TotalUnder` accepted on `assumes` alone):
    `total_ok_spec`, `under_needs_admitted`.
  - `under-without-assumes`: `total_ok_spec`, `under_needs_admitted`.
  - `unadmitted-grounds` (`ground` ignores `admitted`): `ground_spec`,
    `assumed_iff`, `unadmitted_never_grounds`.
  - `assumed-is-unconditional` (the `ProvedUnder` arm returns
    `Unconditional`): `ground_spec`, `unconditional_iff`, `assumed_iff`.
  - `model-proved-grounds` (`ModelProved` accepted like `Proved`):
    `ground_spec`, `unconditional_iff`.
  - `under-reported-plain` (`credit` returns `Subsumed` for `Assumed`):
    `credit_spec`, `assumed_never_plain`.
  - `none-credited` (`credit` treats `None` as proved): `credit_spec`,
    `none_never_credits`, `credit_agrees_with_standing`.
  - The existing mutants of `subsumes` and `standing` must also break
    `credit_spec`, since `credit` calls `standing`; their expected sets are
    extended.
- **Reused, already proved:** "every assumption the claim declares is on the
  admitted list" is `registry::conserves(declared, admitted_list, &[])`
  (`conserves_iff`). "The vendored module is tauten's" is
  `binding::same_bytes` (`same_bytes_spec`), as for the agent profile.
  `assumption::assumptions_ok` still requires the declared list to equal the
  derived one and a witness to establish it.
- **Tested and unproved:**
  - The audit that derives `Shape` (Lean meta code, in the vendorable
    `TautenTotal.lean`): tested by one theorem per shape in the
    `proofs-subsume` fixture, including each way of being `Other`.
  - The shell that reads the audit lines and compares the vendored module.
  - The assumption itself. It is a statement about the Rust language and
    its allocator, named in `proofs/TRUST.md` as trusted. It is never a
    Lean axiom.

## The assumption

One module, `TautenAlloc.lean`, vendorable like `Tauten.Total` and
`Tauten.Machine` (imports `Aeneas` and `TautenAssumption` only):

```lean
namespace Tauten.Alloc

/-- A slice of elements that each occupy at least `elemBytes` bytes
occupies at most `isize::MAX` bytes. -/
@[tauten_assumption "ALLOC.object-size"]
def SliceFits {α : Type} (elemBytes : Nat) (s : Slice α) : Prop :=
  0 < elemBytes ∧ elemBytes * s.length ≤ Isize.max

@[tauten_assumption "ALLOC.object-size"]
def VecFits {α : Type} (elemBytes : Nat) (v : alloc.vec.Vec α) : Prop :=
  0 < elemBytes ∧ elemBytes * v.length ≤ Isize.max

/-- Witness: the assumptions can hold (the empty slice and vector). -/
theorem satisfiable : ∃ (s : Slice Unit) (v : alloc.vec.Vec Unit),
    SliceFits 1 s ∧ VecFits 1 v := …
```

`proofs/assumptions.toml` gains the entry, with its statement and scope:
"Rust guarantees that no allocated object, and so no slice or `Vec` of a
type whose size is at least 1, is larger than `isize::MAX` bytes. Not true
of zero-sized element types, which is why `elemBytes` must be positive."

**The shape `TotalUnder`.** The audit accepts a theorem
`∀ x₁ … xₙ, H₁ → … → Hₖ → f x₁ … xₙ ⦃ _ ⦄` (k ≥ 1) only when each `Hᵢ`:

1. has `Tauten.Alloc.SliceFits` or `Tauten.Alloc.VecFits` as its head;
2. has a numeral literal as `elemBytes`;
3. has, as its collection, one of the bound variables `xⱼ` or a chain of
   structure projections of one.

Rule 3 is what stops the assumption from laundering an arithmetic
precondition: `SliceFits 1 xs` is about an input that exists; there is no
way to write "`a + b` fits". Any other hypothesis makes the shape `Other`.
The audit prints `TOTAL-UNDER <theorem> <f> [ALLOC.object-size]`; the gate
passes it on as the existing `total` event with one more key, `under`.

**What the element size rests on.** The literal must be at most
`size_of::<T>()` for the Rust element type on every target the project
builds for. tauten does not check that in 0.4.0: it is reviewed text. The
guide shows the compiler-decided form, to keep next to the function:

```rust
const _: () = assert!(core::mem::size_of::<Interval>() >= 16);
```

**What the credit means.** For inputs whose lengths obey the bound, which
Rust guarantees for every slice and `Vec` it can hand to the function, the
translated function never fails. The model and the real execution agree
step by step until a `push` that the real allocator refuses. So no
arithmetic or indexing site in the function panics. A `push` may still
panic with a capacity overflow or abort on allocation failure: the Aeneas
model does not include either, for this claim or for any other, and neither
is a TAU-N001 or TAU-P003 finding.

## Behaviour

Illustrative output (the counts and names are examples):

```console
$ cargo tauten check
warning[TAU-N001] (subsumed under ALLOC.object-size by Proofs.Intervals.cover_total): crates/kernel/src/intervals.rs:214
...
$ cargo tauten obligations
kernel   proved 142   proved under named assumptions 20   open, baselined 0   open 7
```

- JSON: a site subsumed under an assumption carries `subsumed_by` (the
  theorem) and a new key `subsumed_under` (the assumption IDs). A site
  subsumed unconditionally carries no `subsumed_under`, as today.
- `obligations` prints the new count and the human summary of `check`
  counts the two kinds apart.
- A claim opts in exactly as it does for any assumption:
  `assumes = ["ALLOC.object-size"]`, `witness = "Tauten.Alloc.satisfiable"`,
  and `total` naming the theorem. Its badge is `proved-under`.
- A claim whose `total` theorem has another hypothesis is `audit-failed`,
  as today, with a reason that now says which hypothesis is not an admitted
  assumption instance.
- A claim that declares `ALLOC.object-size` together with any other
  assumption gets no credit (`admitted` is `false`) and says so.
- When the vendored `TautenAlloc.lean` is not byte-identical to the running
  CLI's, no claim is credited under it and one line says how to refresh it.

What an existing project can notice: nothing, until it declares the
assumption. Then: fewer open obligations, one new JSON key, one new count.

## Design

- The CLI holds the closed list of assumptions admitted for subsumption.
  In 0.4.0 it has one entry. A project cannot add to it; a new entry is an
  RFC in tauten, with the argument that it holds for every call whatever the
  caller does.
- At `proofs` time: `Shape` comes from the audit event; `admitted` is the
  conjunction of the `conserves` check on the declared IDs and the
  `same_bytes` check on the module; `total_ok` feeds `outcome::Facts.total`.
- At `check` time: `ground` is computed from the recorded badge (judged as
  if fresh, as today), `claim.total.is_some()`, and `admitted` recomputed
  from the recorded claim and the working tree's module. No field is added
  to `claims.json`: a recorded `proved` outcome already implies the audit
  accepted the shape under the same rule.
- `init --proofs` writes `TautenAlloc.lean`; a refresh rewrites it, as for
  the agent profile.

## Compatibility and reversibility

- No record format change and no recalibration. An older binary reading a
  record with such a claim sees a `proved-under` claim and gives it no
  credit, which is today's behaviour.
- A claim recorded before 0.4.0 with `total` and a non-admitted assumption
  (a filesystem law) still gets no credit.
- Reverting removes one arm of `ground` and `total_ok`; the sites return to
  open.

## Alternatives

- **Do nothing and label the residue** (the issue's no-fit exit): print
  "open: allocation bound only" in `obligations`. It is the fallback if
  step 1 fails. It leaves two adopters with findings that can only be
  baselined.
- **A theorem that the function fails only with the model's size error**
  (`f args` is `ok` or `fail maximumSizeExceeded`). It needs no assumption
  at all. Rejected for now: the Aeneas tactics prove success triples, so
  every adopter would re-prove each function in a second style. Reopen if
  Aeneas gains a postcondition over the failure kind.
- **Let a project mark its own assumption as subsumption-grade.** Rejected:
  any caller precondition could then be named an assumption about the world
  and credited. It is recorded in [#30](https://github.com/tauten-dev/tauten/issues/30)
  beside "credit through callers", with the same trigger.
- **State the bound without the element size** (`len ≤ isize::MAX`). It
  needs no reviewed literal, but it does not imply Strop's
  `2 * len + 2 < usize::MAX`, so it would not close the case that motivated
  the issue.
- **Block on sites subsumed under an assumption.** See question 1.

## Evidence and tests

- `fixtures/proofs-subsume`: a pushing function with a `TotalUnder` theorem
  is reported subsumed-under; the same theorem with one extra ordinary
  hypothesis is `audit-failed`; a `SliceFits` over a non-variable term is
  `Other`; removing the witness fails the audit (A8, existing); an edited
  `TautenAlloc.lean` withdraws the credit.
- A stale record: the sites are `Owed`, not subsumed-under.
- On a disposable copy of Strop's kernel at a pinned commit: the five
  `intervals` theorems restated over `SliceFits`, with the count of
  obligations that move recorded in docs/STATUS.md, or the reason one does
  not fit.
- Quality, unit and the full proofs gate.

## Rollout

All in 0.4.0, each step safe on its own.

1. **No CLI change:** `TautenAlloc.lean`, its witness, and one pushing
   function proved total under it in `fixtures/proofs-subsume`. **No-fit
   exit:** if the bound cannot be stated once for every element type in the
   translation, stop here, keep the current rule, and print the residue as
   "open: allocation bound only" in `obligations`.
2. Kernel `total_ok`, `ground`, `credit`, theorems and mutants through the
   proofs gate.
3. The audit shape and the `under` key in the template and in tauten's own
   `Audit.lean`.
4. Shell wiring, `subsumed_under`, the `obligations` count, TRUST.md,
   RULES.md and the guide.

## Unresolved questions

1. **Owner:** is a site subsumed under `ALLOC.object-size` non-blocking,
   like an unconditionally subsumed one? Default: yes, a warning. The
   assumption is a documented language guarantee over the function's own
   inputs, and the label and the separate count keep it visible. A project
   that wants the stricter gate fails its own step on `subsumed_under`.
2. **Owner:** should tauten check the `elemBytes` literal against the Rust
   type? Default: not in 0.4.0. It is reviewed text, and the guide shows the
   `const` assertion that makes the compiler decide it per target. Reopen
   when a literal is found misstated in an adopter.
3. **Owner:** may a claim combine `ALLOC.object-size` with another named
   assumption and still be credited? Default: no. Credit needs every
   declared assumption to be on the admitted list, and the list has one
   entry.
4. **Owner:** does the admitted list ever grow? Default: only by an RFC in
   tauten that shows the assumption holds for every call whatever the
   caller does. No project-side switch.

## Decision log

- 2026-11-30: drafted from #89 and the three adopters' residue.
- 2026-11-30: accepted by the owner, who delegated the open questions to the defaults stated below: (1) non-blocking, counted apart; (2) the literal is reviewed text in 0.4.0; (3) no credit when another assumption is declared; (4) the admitted list grows only by RFC.
- 2026-11-30 (implementation, step 1 experiment): the premises hold. In the pinned image (Aeneas c5eb4a2), `Vec.push` is `if List.length v.val + 1 ≤ U32.max || ≤ Usize.max then ok else fail maximumSizeExceeded`, and `Vec.push_spec` needs `v.val.length < Usize.max`. `Isize.max` is `2^(numBits-1) - 1`, `Usize.max` is `2^numBits - 1`; `Isize.max < Usize.max` is provable on every target (`Tauten.Alloc.isize_max_lt_usize_max`, by cases on `System.Platform.numBits_eq`). A pushing function proved total under `VecFits 4 v` (`append`) and a pushing loop under `SliceFits 4 values` (`copy_all`, invariant `out.length = i`) both check with `step*` / `loop.spec_decr_nat`. The bound is stated once, polymorphic in the element type, so the no-fit exit does not apply. Added `SliceFits.length_lt` and `VecFits.length_lt` (the room a `push` needs) to the module.
- 2026-11-30 (implementation, deviations): (a) `TautenAlloc.lean` imports `Proofs.TautenAssumption`, not a library-neutral name (the attribute lives there), so the byte-identical vendored file implies a library named `Proofs`, as the template has; documented in ADOPTING. (b) The module is canonical in `crates/tauten-check/lean/TautenAlloc.lean` (embedded with `include_str!` for the byte comparison and written by `init --proofs`), not under `cargo-tauten/templates`, so the published `tauten-check` crate is self-contained. (c) The audit also requires the hypothesis head to be declared in a module named `TautenAlloc` (a project cannot define its own `Tauten.Alloc.SliceFits`), and the shell requires exactly one `TautenAlloc.lean` under `proofs/`. (d) `Facts` in `outcome` is unchanged: `total_ok` feeds `Facts.total`. (e) The draft command does not propose `total` for a `TOTAL-UNDER` theorem. (f) tauten's own `proofs/Audit.lean` has no `TOTAL` machinery (none of its claims names `total`), so the shape is in the template only. (g) A claim with an unconditional total theorem that also declares `ALLOC.object-size` is credited as subsumed under it (the weaker label). (h) Not done: the disposable copy of Strop's kernel (needs network and the adopter's repository); the count of obligations that move is not recorded in docs/STATUS.md.
- 2026-11-30 (measured broken sets, `cargo tauten proofs try`): every mutant above broke exactly the predicted theorems, except these additions. `under-reported-plain` also breaks `credit_examples`. New mutants: `total-shape-refused` and `declared-undeclared-refused` (`total_ok_spec`, `total_ok_undeclared_and_total`), and `assumed-never-credited` (`credit_spec`, `credit_examples`), so every new theorem is broken by some mutant. `none-credited` breaks `credit_spec`, `none_never_credits`, `credit_agrees_with_standing`. The existing mutants of `subsumes` and `standing` also break `credit_spec`, as predicted, and in addition: `stale-proof-subsumes`, `owed-when-fresh`, `owed-is-subsumed` break `credit_examples` (the `Owed` example), and `owed-without-proved` breaks `none_never_credits`.
- 2026-11-30 (implementation, gate state): everything but the tauten-wide record is done and gated piecewise: the 11 new mutants and the 4 touched standing mutants calibrate with the measured sets above (`proofs try`); `fixtures/proofs-subsume` has a real recorded gate run (4 of 7 claims proved, 2 under named assumptions); workspace tests pass; the commit gate passes fmt, build, tests and rustdoc and stops only at its self-check, TAU-R003 (the recorded `proofs/claims.json` is the 0.3.0 one). The full `cargo tauten proofs` on this branch was started and not completed (host load about 150: 14 of 129 mutants in an hour). It, the export of shipped claims and the commit gate must be run on the integrated 0.4.0 tree. `implementation` stays `in-progress` until that record is on main.
- 2026-11-30: integrated into 0.4.0 on main (253d21b); tauten's record at 17deb3e is 71 of 71 claims with 138 mutants, and CI passed. Implementation complete. The trial on a copy of Strop's kernel stays open as evidence; it does not hold the release.
