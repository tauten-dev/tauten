---
rfc: "2026-12-05-crash-restart-reachability"
title: "Crashes that restart the machine, as additive reachability relations"
status: accepted
implementation: not-started
authors:
  - opus
created: 2026-12-05
updated: 2026-12-05
issue: https://github.com/tauten-dev/tauten/issues/122
milestone: "0.9.0"
supersedes: []
superseded_by: []
blocked_on: []
---

# RFC: Crashes that restart the machine, as additive reachability relations

## Motivation

`Tauten.Machine` has two reachability relations over a machine state and a
world, `SysReachable` (a total step) and `RSysReachable` (an extracted step
that returns a `Result`). Each has exactly two moves after `init`: a
delivered step, or `World.adversary : W → W → Prop`. The adversary changes
the world and leaves the machine state alone. A process crash does not fit
either move. When a process crashes, its memory is lost, and it restarts in
a state rebuilt from whatever survived in the world. So a property that
must hold across a crash cannot be stated with these relations.

Gripsack hit this with its OldOrNew (T1) and NothingLost (T3) properties
([#69 report](https://github.com/tauten-dev/tauten/issues/69), gripsack
PR #555). Its converge machine restarts like this
([comment on #122](https://github.com/tauten-dev/tauten/issues/122)):

- After a crash, the machine state is `start(from, to)`. `from` is the
  generation `current` names, and `to` is the one `pending` names, or
  `from` again when nothing is pending.
- Records and temporaries that were made durable survive the crash and are
  observed again.
- The machine state never survives. Writes that were not yet synced may or
  may not survive, in any combination: after a power loss, any subset of them
  may remain. A rename between directories can even survive under both
  names. Gripsack's `deploy_crash.rs` explores both cases.

The restart is therefore a move from a world `v` to a pair `(s', v')`. Here
`v'` is any of the worlds that may survive `v`, which makes the crash a
relation and not a function. `s'` is computed from `v'` alone. The state the
machine had before the crash plays no part. For Gripsack:

```lean
crash v s' v' := v' ∈ survivors v ∧ s' = start (current v') (pending v')
```

## Proof obligations first

There is no change to Rust, `tauten-check-kernel`, the gate, or anything the
gate admits. Every existing definition and statement in `Tauten.Machine`
keeps its exact text, so a pinned `TautenMachine.lean` checksum stays
valid for every proof built on it. This RFC proposes additions only.

**A crash relation.** The adopter supplies it, beside the `World`:

```lean
/-- What a crash may do: from world `v`, the machine restarts in `s'` with
world `v'` (what survived). The state lost in the crash is not an argument,
so a restart cannot depend on it. -/
abbrev Crash (S W : Type) := W → S → W → Prop
```

**Two relations.** Each is the existing relation plus one constructor:

```lean
inductive SysCrashReachable (m : Machine S E C) (w : World E C W)
    (crash : Crash S W) (init : S × W → Prop) : S × W → Prop
  | init (x : S × W) : init x → SysCrashReachable m w crash init x
  | step (s : S) (v v' : W) (e : E) :
      SysCrashReachable m w crash init (s, v) → w.deliver v e →
      w.interpret v (m.step s e).2 v' →
      SysCrashReachable m w crash init ((m.step s e).1, v')
  | adversary (s : S) (v v' : W) :
      SysCrashReachable m w crash init (s, v) → w.adversary v v' →
      SysCrashReachable m w crash init (s, v')
  | restart (s s' : S) (v v' : W) :
      SysCrashReachable m w crash init (s, v) → crash v s' v' →
      SysCrashReachable m w crash init (s', v')

inductive RSysCrashReachable (m : RMachine S E C) (w : World E C W)
    (crash : Crash S W) (init : S × W → Prop) : S × W → Prop
  | init (x : S × W) : init x → RSysCrashReachable m w crash init x
  | step (s s' : S) (c : C) (v v' : W) (e : E) :
      RSysCrashReachable m w crash init (s, v) → w.deliver v e →
      m.step s e = ok (s', c) → w.interpret v c v' →
      RSysCrashReachable m w crash init (s', v')
  | adversary (s : S) (v v' : W) :
      RSysCrashReachable m w crash init (s, v) → w.adversary v v' →
      RSysCrashReachable m w crash init (s, v')
  | restart (s s' : S) (v v' : W) :
      RSysCrashReachable m w crash init (s, v) → crash v s' v' →
      RSysCrashReachable m w crash init (s', v')
```

**Theorems.** The new relations get the same induction principles as the
existing ones, plus transfers both ways:

- Induction. `sys_crash_inv_of_step`, `rsys_crash_inv_of_step` and
  `rsys_crash_inv_of_spec` each take one premise more than their
  counterparts `sys_inv_of_step`, `rsys_inv_of_step` and
  `rsys_inv_of_spec`:

  ```lean
  (hcrash : ∀ s s' v v', Inv (s, v) → crash v s' v' → Inv (s', v'))
  ```

- Without crashes, nothing is lost. `sys_crash_of_sys` and
  `rsys_crash_of_rsys` show that every configuration reachable without
  crashes is reachable with them, so existing results carry over.
- No crashes, no difference. `sys_of_sys_crash_empty` and
  `rsys_of_rsys_crash_empty` show that with `crash := fun _ _ _ => False`
  the new relation implies the old one. Together with the previous pair,
  the two relations are then equal.
- The model bridge. `rsys_crash_of_model` lifts `rsys_of_model` (total
  model agreement) to the crash relations, with the same crash relation on
  both sides.

**What this does not claim:**

- The crash relation is an assumption the adopter writes. Tauten does not
  check that it describes the real filesystem or process. Whether a write
  survives a crash depends on the adopter's world, not on this library.
- A restart may happen at any point in a run, as many times as `crash`
  allows. No liveness or progress claim follows: a run that crashes
  forever is still reachable.
- A restart move never changes the machine state using the state that was
  lost. The adversary still cannot edit machine memory. That restriction
  is why options A and C were preferred over option B.

## Behaviour and evidence

- **Before and after.** Before, a property across a crash cannot be stated.
  After, an adopter states it over `RSysCrashReachable` and proves it with
  `rsys_crash_inv_of_spec`. All existing statements keep their names and
  their text.
- **A small world in `proofs/Tauten/MachineWorld.lean`.**
  - The world has a volatile part and a durable part, and a `sync` command
    copies the volatile part into the durable part.
  - A crash keeps the durable part and any subset of the unsynced writes,
    so it is a relation. The machine restarts in a state computed from what
    survived.
  - The example proves an invariant of the form "every surviving record
    is old or new" over `RSysCrashReachable`.
  - To show the restart move is not vacuous, it also exhibits a crash run
    that breaks an invariant which holds without crashes ("machine state
    equals the volatile value").
  - Witnesses (crash relations that must break the proof):
    - a crash that may leave a torn, half-written record
    - a restart state rebuilt from the unsynced part
- **The audit and the template.** Every new theorem joins `Audit.lean`, and
  `proofs/Tauten/Machine.lean` stays byte-identical to the shipped
  `Proofs/TautenMachine.lean` template (the existing parity test). This is
  a generic library addition and not a proved Rust claim, so there are no
  new mutants on extracted code.
- **Quiet runs ([#117](https://github.com/tauten-dev/tauten/issues/117)).**
  A quiet run takes no adversary moves and **no restarts**. A restart is a
  fault, and #117's progress statements are about runs without faults. If
  #117 lands first, its quiet relations stay over the existing relations,
  and this RFC adds nothing to them.

## Alternatives

- **A. A restart move in the existing relations.** This means a new
  constructor in `SysReachable` and `RSysReachable`, and a new field in
  `World`. It gives one API, but it breaks every adopter that builds a
  `World` or calls the induction theorems, and every pinned checksum.
  Gripsack is one of those adopters.
- **B. An adversary over the pair**, `adversary : S × W → S × W → Prop`.
  This is the most general option and it is breaking. It also loses the
  guarantee that the world never edits machine memory except by restarting
  it.
- **C, chosen here.** There are two parallel relations, but the cost is
  small: the old relations embed into the new ones, and with no crashes
  the new ones are equal to the old. If a later major version wants one
  API, A can replace both, and the transfer lemmas become its migration
  path.

## Rollout

- The work ships in 0.9.0 (milestone 15) as an addition to
  `Tauten.Machine` and its template, with entries in the CHANGELOG and in
  ADOPTING's "Lean module only" pin.
- The checksum changes because the file grows, but the old checksum still
  names a valid older module.
- Gripsack needs no migration. It adopts the new relations when it states
  T1 and T3 across a crash (gripsack#490).

## Decision log

- 2026-12-05: drafted for
  [#122](https://github.com/tauten-dev/tauten/issues/122). Gripsack (the
  only adopter that needs it) chose option C and described its restart
  shape on the issue. The open question for #117 is answered: quiet runs
  exclude restarts. Owner decision pending: an agent does not accept its
  own RFC.
- 2026-12-05: at Gripsack's request, the worked example now treats the
  crash as a relation. Any subset of the unsynced writes may survive, and a
  cross-directory rename may survive under both names. The API is
  unchanged, since `Crash` was already a relation. The miniature's
  witnesses were tightened at the same time.
- 2026-12-05: **accepted** by the owner as drafted, with the crash as a relation over surviving worlds, so that Gripsack can state T1 and T3 across a crash.
