---
name: world-first-modeling
description: >-
  Describe a project's world, its adversaries and its falsifiable properties before designing
  features or writing RFCs. Use before writing specs or code whenever defining or revising what a
  tool should do.
---

# World-First Mathematical Modeling

An agent does not mark an RFC accepted, close an issue as not planned, or schedule a feature's
removal.

Never start a design or rewrite by listing CLI subcommands, copying an existing AST,
or enumerating a feature matrix. Model the physical world first, name the adversary,
and state falsifiable properties before writing code.

## Step 1: Partition the Physical Substrates & Name the Adversary

Identify the irreducible physical boundaries of the world your system inhabits—before
inventing any tool or command names:

- **Find physical isolation boundaries:** Where do OS address spaces, file descriptors,
  trust boundaries, or persistence lifetimes physically partition what can observe what?
  *(Examples: Collet's Linux FD 3-plane split—Inside `/bin/bash`, Below on `/dev/tty`,
  Above owning the PTY master—proved `|Tier 1| = 4` by physics; Gripsack's four
  substrates: immutable content DAG $\mathcal{O}$, ephemeral process context $\mathcal{E}$
  over host ABI $\mathcal{A}$, co-inhabited persistent tree $\mathcal{W}$, and adversarial
  temporal upstream $\mathcal{U}_t$.)*
- **Name every adversary explicitly:** List concrete failure modes the model must defeat:
  PID reuse (`(pid, start_ticks)`), power-loss writeback reordering, concurrent user/app
  edits on the same file, untrusted archive/binary bytes, terminal escape/bidi injection,
  `ssh` OSC spoofing, or rounding that turns an overlap into `ok`.
- **State host assumptions as named conditions, never silent axioms:** Anything the world
  provides outside your control (atomic `renameat2`, `flock` inheritance across `exec`,
  `fsync` durability) is an explicit assumption (`A1..A6`) carried on every claim that
  relies on it.

## Step 2: State Falsifiable Properties

Pick them from the menu in [the method](../project-flow/references/objectives.md).

### The Degenerate-Tool Stress Test (Mandatory)

For **every** axiom you write, try to break it with a degenerate or broken implementation:
- *What if `apply --take-over` overwrites the pre-existing baseline $k_0$ on a second drift?*
  (Must violate constant-complement `without` invariance.)
- *What if a picker rewrites or reorders records, or emits an array envelope needing `jq`?*
  (Must violate order-preserving membership or $k \le 3$.)
- *What if a theorem merely says `f_impl == copy_of_f`?* (Tautological mirror—delete it
  and state a conservation, monotonicity, round-trip, or non-injection law instead.)

If a broken tool still satisfies your axiom, the axiom is vacuous. Tighten it.

## Step 3.5: Alloy

Superseded. Measure any Alloy file with `tools/alloy-referee/referee.py` through `alloy-capped`;
follow [the method](../project-flow/references/objectives.md).

## Step 4: Apply the Ownership Ladder

When a surface or workflow fails an invariant, choose the cheapest rung that closes it:

| Rung | Meaning | Rule |
|---|---|---|
| **4. Own** | First-party tool/subsystem | Only if it occupies an empty physical position or closes a bridge nothing else can, and its core is bounded. |
| **3. Present** | Render upstream machine output | Consume only documented machine formats (JSON/JSONL/NUL). Never parse human prose. |
| **2. Bridge** | Generate upstream config | Theme, keybindings, pager/editor handoff, verified by a `doctor` command. |
| **1. Borrow** | Use as shipped | Record remaining gaps honestly; never wrap or shadow a borrowed tool's binary name. |

## Step 5: Adversarial Critic Pass

Before proposing an RFC to the owner, run an adversarial audit against these **red flags**:
- **Circular yardstick:** Does your task catalogue only describe what today's AST already does?
- **Scope-exclusion excuses:** Are you inventing "principles" to excuse a genuine missing mode
  (e.g., `seed`, `patch`, `absent`, `release`) instead of fixing the algebra?
- **Orphaned memories:** Is there any state root, displaced copy, or cache that has a writer
  but no CLI reader, restorer, or deleter (or tells users to edit internal state by hand)?
- **Smuggled irreversibility:** Do hooks or triggers hide one-way side effects inside an
  operation that promises exact rollback?
- **Dual-track drift:** Does the plan leave an old way and a new way coexisting?

## References

- [alloy6-adversary-guide.md](./references/alloy6-adversary-guide.md): Alloy 6 idioms.
- [algebraic-patterns.md](./references/algebraic-patterns.md): review questions.
