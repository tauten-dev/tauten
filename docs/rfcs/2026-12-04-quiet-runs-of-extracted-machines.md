---
rfc: "2026-12-04-quiet-runs-of-extracted-machines"
title: "Runs of an extracted machine, and termination of a quiet run under a measure"
status: accepted
implementation: partial
authors:
  - fable
created: 2026-12-04
updated: 2026-12-05
issue: https://github.com/tauten-dev/tauten/issues/117
milestone: "0.8.0"
supersedes: []
superseded_by: []
blocked_on:
  - "owner: questions 1 and 2 below"
  - "https://github.com/tauten-dev/tauten/issues/69"
---

# RFC: Runs of an extracted machine, and termination of a quiet run under a measure

Covers [#117](https://github.com/tauten-dev/tauten/issues/117) in milestone
0.8.0.

## Summary

Additions to the Lean library `Tauten.Machine`
(`proofs/Tauten/Machine.lean`, shipped identically in the proofs template),
and nothing else: no Rust, no kernel function, no gate change.

1. `rrun`, the trace of an `RMachine`, with the lemmas `run` already has
   for `Machine`.
2. `World.quiet` (the same world with no adversary step) and
   `QuietReachable`, defined **from the existing** `RSysReachable`, so that
   every invariant result already shipped applies to quiet runs unchanged.
3. Two theorems about quiet runs under a natural-number measure:
   `rsys_quiet_bounded` (no quiet run from `x` is longer than `μ x`) and
   `rsys_quiet_converges` (a quiet run that can go no further ended in a
   terminal state where the postcondition holds), with the weaker
   existence form the issue asked for as a corollary,
   `rsys_quiet_can_finish`.

No existing declaration changes its statement. The file stays one module
that imports only `Aeneas`.

## Motivation

Gripsack 0.7 moves its deployment "converge" sequence into the kernel as an
extracted step machine and states its theorems T1 to T7 over that machine
and a world with user edits and crashes
([gripsack#496](https://github.com/gripsack-dev/gripsack/pull/496)
`docs/spec/deploy.md`, decision D-0009). T1 and T3 are invariants and fit
`rsys_inv_of_step`. Two are not invariants of the adversarial system:

- **T2**: from any reachable configuration, if nothing else interferes, the
  machine reaches a terminal state where a postcondition holds.
- **T7**: applying the current manifest again changes nothing.

`Tauten.Machine` has no statement about where a run **ends**: `run`,
`run_reachable` and `inv_run` exist for `Machine` only
(`proofs/Tauten/Machine.lean:56-88`), and every theorem about `RMachine` is
an invariant. Each project that proves a reconcile loop would write the
same well-founded induction.

Gripsack plans these proofs for its 0.7.4, not 0.7.0 (its coverage map
lists T2 and T7 under "Later"). Nothing here gates an adopter release.

**Part of this needs no new library code.** "Changes nothing" (T7) is an
invariant of quiet runs from one configuration, and a quiet run is a run
against the world `{ w with adversary := fun _ _ => False }`. It can be
proved today, on the 0.6.0 pin, with `rsys_inv_of_step` and `init := (· =
x)`. What is new is only the termination result.

## Proof obligations

None in `crates/tauten-check-kernel`: no decision logic changes. As for
[`rsys_inv_of_step`](2026-11-21-result-world-induction.md), these are
generic library lemmas, not claims about Rust, so they earn no badge and no
mutant is manufactured for them. What stands in for calibration:

- **Audit.** Every new theorem joins the list in `proofs/Audit.lean` and
  is checked against Lean's three axioms. `rsys_quiet_converges` uses
  classical case analysis on `terminal`; that is `Classical.choice`, which
  is allowed.
- **Non-vacuity and necessity**, in a miniature beside
  `proofs/Tauten/MachineWorld.lean`:
  - `countdown`: the step fails on a refused event, otherwise emits a
    decrement; the world holds the counter; the adversary resets it. The
    two theorems give: no quiet run from `n` exceeds `n` steps, and a
    stuck quiet configuration has counter zero.
  - a quiet run of positive length exists (the premises are not empty);
  - with the adversary allowed, a run longer than `μ x` exists (quietness
    is needed);
  - `retrying`: the same machine with a delivered event that changes
    nothing. The existence form still holds; the bound does not. This is
    what separates the two forms.
- **Template parity.** `proofs/Tauten/Machine.lean` and
  `crates/cargo-tauten/templates/proofs/Proofs/TautenMachine.lean` stay
  byte-identical (`the_machine_library_is_one_file`,
  `crates/cargo-tauten/tests/proofs.rs:538`).

## Behaviour

Statements, up to binder names. `S E C W` as in the file.

```lean
/-- Run a trace through an extracted step; fails where the step fails. -/
def rrun (m : RMachine S E C) : S → List E → Result (S × List C)

theorem rrun_nil  : rrun m s [] = ok (s, [])
theorem rrun_cons : rrun m s (e :: es) = (do
    let (s', c) ← m.step s e; let (s'', cs) ← rrun m s' es; ok (s'', c :: cs))
theorem rrun_length    : rrun m s es = ok (s', cs) → cs.length = es.length
theorem rrun_reachable : RReachable m init s → rrun m s es = ok (s', cs) →
    RReachable m init s'
theorem rinv_run (Inv : S → Prop)
    (hstep : ∀ s e s' c, Inv s → m.step s e = ok (s', c) → Inv s') :
    Inv s → rrun m s es = ok (s', cs) → Inv s'
/-- A step that never fails and agrees with a total model runs as the model does. -/
theorem rrun_of_model (p : Machine S E C)
    (hmodel : ∀ s e, m.step s e = ok (p.step s e)) : rrun m s es = ok (run p s es)

/-- The same world with no adversary step. -/
def World.quiet (w : World E C W) : World E C W :=
  { w with adversary := fun _ _ => False }

/-- One delivered, successful step with its command interpreted. -/
def QuietStep (m : RMachine S E C) (w : World E C W) (x y : S × W) : Prop :=
  ∃ e c, w.deliver x.2 e ∧ m.step x.1 e = ok (y.1, c) ∧ w.interpret x.2 c y.2

/-- `y` is reached from `x` by exactly `n` quiet steps. -/
inductive QuietSteps (m : RMachine S E C) (w : World E C W) : Nat → S × W → S × W → Prop
  | refl (x) : QuietSteps m w 0 x x
  | step (n x y z) : QuietSteps m w n x y → QuietStep m w y z → QuietSteps m w (n + 1) x z

/-- Reached from `x` without the adversary. Not a new relation. -/
def QuietReachable (m : RMachine S E C) (w : World E C W) (x y : S × W) : Prop :=
  RSysReachable m w.quiet (· = x) y

theorem quiet_reachable_iff : QuietReachable m w x y ↔ ∃ n, QuietSteps m w n x y

/-- Every quiet step keeps `Inv` and lowers `μ`: no quiet run from `x` is
longer than `μ x`. -/
theorem rsys_quiet_bounded (Inv : S × W → Prop) (μ : S × W → Nat)
    (hkeep : ∀ x y, Inv x → QuietStep m w x y → Inv y)
    (hdec  : ∀ x y, Inv x → QuietStep m w x y → μ y < μ x) :
    ∀ x, Inv x → ∀ n y, QuietSteps m w n x y → n ≤ μ x

/-- If, in addition, a state that is not terminal can always take a quiet
step, then wherever a quiet run stops it is terminal and `Post` holds. -/
theorem rsys_quiet_converges (Inv Post : S × W → Prop) (terminal : S → Prop)
    (hkeep : ∀ x y, Inv x → QuietStep m w x y → Inv y)
    (hlive : ∀ x, Inv x → ¬ terminal x.1 → ∃ y, QuietStep m w x y)
    (hpost : ∀ x, Inv x → terminal x.1 → Post x) :
    ∀ x, Inv x → ∀ y, QuietReachable m w x y → (¬ ∃ z, QuietStep m w y z) →
      terminal y.1 ∧ Post y

/-- The existence form: if from every non-terminal state SOME quiet step
lowers `μ`, then SOME quiet run reaches a terminal state where `Post` holds. -/
theorem rsys_quiet_can_finish (Inv Post : S × W → Prop) (terminal : S → Prop)
    (μ : S × W → Nat)
    (hkeep : ∀ x y, Inv x → QuietStep m w x y → Inv y)
    (hsome : ∀ x, Inv x → ¬ terminal x.1 → ∃ y, QuietStep m w x y ∧ μ y < μ x)
    (hpost : ∀ x, Inv x → terminal x.1 → Post x) :
    ∀ x, Inv x → ∃ y, QuietReachable m w x y ∧ terminal y.1 ∧ Post y
```

**What the two forms say.** `deliver` and `interpret` are relations, so a
world may answer a command in more than one way.

- `rsys_quiet_bounded` with `rsys_quiet_converges` is about **every** quiet
  run: whichever events the world delivers, the run stops within `μ x`
  steps, and where it stops the machine is terminal and `Post` holds. This
  is the reading of "the machine reaches a terminal state".
- `rsys_quiet_can_finish` (the shape in #117) is about **some** run: it
  holds even if another choice of the world loops for ever. It is the
  honest statement when a delivered event may fail to make progress (a
  retried error) and the project does not want to model that as an
  adversary step.

**What neither says.** Nothing about a run in which the adversary moves;
nothing about fairness or eventual delivery; nothing about a host. A step
that returns `fail` is not a transition, so a non-terminal state whose only
delivered events fail is stuck, and `hlive` is the premise that rules it
out. Effects a host performs before failing belong in the world, as for
`rsys_inv_of_step`.

**What an existing setup can notice (CHANGELOG).** The checksum of
`Tauten/Machine.lean` changes; a project that vendors it by checksum moves
its pin and the checksum together when it wants the new lemmas
([ADOPTING.md](../archive/ADOPTING.md), "Lean module only"). An old pin stays
valid.

## Design

- All in `Tauten.Machine`, after `rsys_of_model`. `QuietReachable` is a
  definition over `RSysReachable`, so `rsys_inv_of_step` applied to
  `w.quiet` is the invariant principle for quiet runs and no second
  induction is shipped for it.
- `rsys_quiet_bounded` is an induction on `n` generalising `x`, taking the
  first step off the run (a `QuietSteps` cons lemma on the left).
  `rsys_quiet_converges` keeps `Inv` along the run (`quiet_reachable_iff`
  and `hkeep`), then splits on `terminal y.1`. `rsys_quiet_can_finish` is
  a strong induction on `μ x`.
- The docstrings carry the three "does not say" sentences above.

## Compatibility and reversibility

Additive. No statement of an existing declaration changes, so a proof
written against the 0.2.0 or 0.6.0 module builds against the new one.
Removing a lemma later would break an adopter that used it; that is the
cost, and the reason for question 2.

## Alternatives

- **Do nothing; each project writes the induction.** It is about twenty
  lines per project. The risk is not the length but the shape: the first
  version of this request states the existence form, which a project could
  cite as "the deployment converges" when it shows only that it can.
- **Only the existence form, as filed.** Shorter, and enough for a
  deterministic world. Rejected as the only form because the name and the
  docstring would promise more than the statement.
- **Only `QuietReachable` and the two `rrun` lemmas.** Leaves out the one
  new result.
- **A well-founded relation in place of `μ : _ → Nat`.** More general and
  loses the step bound. A lexicographic measure can be encoded into `Nat`
  for finite machines; reopen with a protocol that cannot.
- **Fold into [#18](https://github.com/tauten-dev/tauten/issues/18)
  (recovery induction).** #18 is the safety half ("a completed recovery
  satisfies the postcondition, after any crash schedule") and waits for two
  mapped protocols. This is the other half for an undisturbed run and does
  not need a crash model. They meet later; neither blocks the other.

## Evidence and tests

- The miniature above, built and audited in tauten's gate.
- The template gate builds the consumer example against the new module
  (the existing template test).
- [ADOPTING.md](../archive/ADOPTING.md) gets the new checksum for
  `Proofs/TautenMachine.lean` and the release commit that carries it.
- Adopter evidence, not a gate: Gripsack's T2 over `converge::step`
  ([gripsack#490](https://github.com/gripsack-dev/gripsack/issues/490)).

## Rollout

1. The `rrun` lemmas, `World.quiet`, `QuietSteps`, `QuietReachable` and
   `quiet_reachable_iff`, audited, with the template copy. Safe alone.
2. The three theorems and the miniature.
3. The ADOPTING checksum at the release.

All in 0.8.0. The milestone does not wait for an adopter proof.

## Unresolved questions

1. **Owner:** [#30](https://github.com/tauten-dev/tauten/issues/30) records
   "Liveness and fairness" as dropped, out of scope. Is termination of a
   quiet run under an explicit measure inside that? The case that it is
   not: there is no fairness assumption, no scheduler and no temporal
   operator; the statement is a bound on the length of a run (`n ≤ μ x`)
   and a fact about where it stops, both proved by induction over the
   existing relation. If the owner reads it as liveness, this RFC is
   rejected and recorded in #30 with the project-side induction as what to
   do instead.
2. **Owner:** ship before the first lemma for this adopter has been used?
   [#69](https://github.com/tauten-dev/tauten/issues/69) is still open and
   the [result/world RFC](2026-11-21-result-world-induction.md) is
   `partial`. Proposed: implement after Gripsack reports T1 or T3 proved
   over `converge::step` with `rsys_inv_of_step` (which closes #69), so
   that the world model these lemmas must fit exists. Gripsack needs them
   for 0.7.4.
3. **Gripsack:** in the converge world, is a failed host operation (an
   `EIO`, a refused rename) a delivered event or an adversary step? If it
   is delivered and the machine retries, `rsys_quiet_bounded` is false for
   that machine and T2 can only be the existence form. The answer decides
   which theorem T2 cites.

## Decision log

- 2026-12-04: drafted from the grooming of #117.
- 2026-12-04: **accepted** by the owner. A bound on quiet runs under a
  measure is not the liveness and fairness work #30 drops. Implementation
  waits on #69 (Gripsack proves T1 or T3 with `rsys_inv_of_step`).
  Question 3 stays with Gripsack.
- 2026-12-05: implemented for 0.9.0 without waiting on #69. Gripsack asked that 0.9.0 not wait on its Lean proofs. It now checks T1 and T3 in Rust with an exhaustive crash explorer (gripsack#560). Its Lean statements over `RMachine` are gripsack#490, in its 1.4 milestone. Its world model (the converge world, and the crash shape of [#122](2026-12-05-crash-restart-reachability.md)) is stated, which was the reason for waiting. Deviations from the text: `rrun` is written with Aeneas's `bind` rather than `do`, with the same meaning; Aeneas's `Result` is not an inductive type, so the explicit `bind` lets `bind_ok` rewrite. `rrun_cons_ok` (the inversion of a successful run) and `quiet_steps_cons` (a step before a run) were added as the lemmas the others use. The miniature's measure is named `remaining`, and the adversary example shows a second delivered step after a reset, from a configuration whose measure is 1. `implementation: partial` until Gripsack's T2 cites it (gripsack#490).
