---
name: world-first-modeling
description: >-
  Distill a domain's physical substrates, adversaries, falsifiable algebraic axioms,
  executable completeness basis, Alloy 6 executable adversary models, and
  zero-leftover decommissioning map before designing features, authoring RFCs,
  auditing an existing system, or starting a major rewrite. Use before writing specs
  or code whenever defining or revising what a tool should do.
---

# World-First Mathematical Modeling

> **Warning: the Alloy calibration instructions in this skill are superseded.** That covers
> "Step 3.5: Executable Adversary Modeling with Alloy 6" with its three "soundness laws", and
> in `references/alloy6-adversary-guide.md` section 2, "The Two Non-Negotiable Alloy Soundness
> Laws", with the mutant template "Calibrating Single-Line Mutant".
> Models that passed these steps were found to restate their premises, and a probe that
> strips the facts is passed by a fact and an assert with the same body.
> Instead, measure every Alloy file with `tools/alloy-referee/referee.py` through its
> `alloy-capped` runner, report its flags as measured, and follow
> `docs/method/world-model-objectives.md` (draft). Both paths are in the tauten repository.
> An agent does not mark an RFC accepted, close an issue as not planned, or schedule a
> feature's removal.

Never start a design or rewrite by listing CLI subcommands, copying an existing AST,
or enumerating a feature matrix. Model the physical world first, name the adversary,
derive falsifiable algebraic laws, ground completeness in an external executable task
catalogue, and map every superseded path for deletion before writing code.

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

## Step 2: Derive Meta-Axioms & Falsifiable Domain Axioms

Every sound domain model obeys three **meta-axioms**:

1. **Completeness:** Every real daily workflow in an explicit external task catalogue
   factors cleanly within a fixed composition bound (e.g., $k \le 3$ tool stages).
2. **Closure:** Every non-rebuildable state/memory has full CRUD (Construct, Observe,
   Update/Restore, Drop/Delete); every surface obeys its operational closures (e.g.,
   Zero-Scraping, Zero-Retyping, Reified Effects).
3. **Faithfulness:** The formal model matches the shipped system honestly—including
   consent/refusal paths, permission quotients, and prefix-tree structure. Never prove a
   clean theorem over an idealized model that contradicts the real spec.

Next, state **5–8 minimal, orthogonal domain axioms** over real algebraic structures
(see [algebraic-patterns.md](./references/algebraic-patterns.md)):
- Composition monoids with identity and tombstones (`Patch<T> ::= Put | Modify | Mask`)
- Constant-complement lenses with immutable original baseline ($k_0$)
- Content- or spec-addressed pinning and monotone CALM semilattices
- Chunk-split homomorphisms (stream parsers invariant to OS `read(2)` boundaries)
- Outward-rounding interval geometry (ink rounded up, room rounded down)

### The Degenerate-Tool Stress Test (Mandatory)

For **every** axiom you write, try to break it with a degenerate or broken implementation:
- *What if `apply --take-over` overwrites the pre-existing baseline $k_0$ on a second drift?*
  (Must violate constant-complement `without` invariance.)
- *What if a picker rewrites or reorders records, or emits an array envelope needing `jq`?*
  (Must violate order-preserving membership or $k \le 3$.)
- *What if a theorem merely says `f_impl == copy_of_f`?* (Tautological mirror—delete it
  and state a conservation, monotonicity, round-trip, or non-injection law instead.)

If a broken tool still satisfies your axiom, the axiom is vacuous. Tighten it.

## Step 3: Build an External Executable Completeness Basis

Matrix occupancy ("every domain has a tool") does **not** prove composition. Ground
completeness mechanically using two declarative files plus a pure compile-time test
(templates in [executable-basis-template.md](./references/executable-basis-template.md)):

1. **`docs/basis/tools.toml`:** Declares every owned and borrowed tool plus typed
   `[[operator]]` morphisms `(input_carrier -> output_carrier)` with explicit closure
   flags (`scrapes_structured_prose`, `requires_retype`, `violates_c4`). Forbid untyped
   carriers (`"None"`, `"Any"`, `"SchemaJSON"`).
2. **`docs/basis/tasks.toml`:** Concrete catalogue of real tasks specifying
   `(start_carrier, goal_carrier, max_k)` and milestone pass expectations. Count every
   domain process invocation as `1` stage (including reshaping glue like `jq`/`cut`/`awk`);
   zero-fork shell glue (`xargs -r`, argument handoff) adds `0`.
3. **`tests/basis.rs`:** Embeds both TOML files via `include_str!` (keeping the test
   crate at `effects = []`), runs real typed-morphism BFS reachability under all closure
   filters, and runs an **irredundancy check** proving every owned Tier 1 instrument is
   necessary (removing it causes at least one catalogue task to fail).

## Step 3.5: Executable Adversary Modeling with Alloy 6 (BEFORE Writing RFCs)

Prose RFCs routinely miss subtle multi-step security and state-machine holes that look
plausible on paper—2-PR trust-root takeovers, stale signature leaks after rotation,
rewind between paired nodes, or tree-context sibling/ancestor escapes. Before locking an
RFC or starting implementation, encode the trust boundaries, state transitions, and
adversary moves in **Alloy 6** (`models/relational/<name>.als`) and let its exhaustive
bounded SAT solver hunt for minimal counterexamples in `< 2 seconds`:

```sh
alloy exec -f -o /tmp/alloy-out models/relational/<name>.als
# Inspect a specific counterexample trace on stdout (or use -s minisat for larger scopes):
alloy exec -f -o - -t text -c <CommandName> models/relational/<name>.als
```

Follow **three non-negotiable Alloy soundness laws** (full idioms, calibration recipe, and
anti-patterns in [alloy6-adversary-guide.md](./references/alloy6-adversary-guide.md)):

1. **Automated Non-Tautology Probe (`TAU-A105a`):** Never copy a transition guard or `fact`
   into an `assert` so it becomes a premise-restating tautology (`(P && Q) => Q`), and never
   bake protocol guards into static universe `fact`s or exclude adversary transitions by
   construction. Mechanically verify that **deleting `fact Traces` / transition axioms makes
   100% of `check <Inv>` commands flip from `UNSAT` to `SAT`**— paired with `run HappyPath_*`
   witnesses (`expect 1`, `SAT`) covering every honest transition.
2. **True Single-Line Perturbation Mutants (`models/relational/mutants/*.als`, `TAU-A105b`):**
   **Never** write inline `assert Mutant_*` checks with custom weakened predicates (which stay
   `SAT` even when the target bug is removed and fail to calibrate the real `assert <Inv>`).
   Instead, calibrate every `check <Inv>` via $\ge 1$ external single-mechanism perturbation
   in `models/relational/mutants/*.als` (`//* calibrates: <Inv>`) that drops or weakens **one**
   guard/rule and executes the **exact byte-identical `assert <Inv>`** (`UNSAT` on base $\to$
   `SAT` with `expect 1` on the mutant).
3. **Zero surviving counterexamples & honest scope before locking RFCs:** Every real safety
   assertion must pass `expect 0` (`UNSAT`, `alloy exec` exits `0`) **before** locking the RFC,
   and every RFC/Wiki/header comment must claim strictly the bounded relational/temporal
   properties that the `.als` model actually proves (never conflating bounded SAT checks with
   unbounded Lean 4 functional or fixpoint proofs).

## Step 4: Apply the Ownership Ladder

When a surface or workflow fails an invariant, choose the cheapest rung that closes it:

| Rung | Meaning | Rule |
|---|---|---|
| **4. Own** | First-party tool/subsystem | Only if it occupies an empty physical position or closes a bridge nothing else can, and its core is bounded. Must name the `tasks.toml` items it moves from FAIL to PASS. |
| **3. Present** | Render upstream machine output | Consume only documented machine formats (JSON/JSONL/NUL). Never parse human prose. |
| **2. Bridge** | Generate upstream config | Theme, keybindings, pager/editor handoff, verified by a `doctor` command. |
| **1. Borrow** | Use as shipped | Record remaining gaps honestly; never wrap or shadow a borrowed tool's binary name. |

## Step 5: Adversarial Critic Pass & Decommissioning Map

Before marking an RFC accepted, run an adversarial audit against these **red flags**:
- **Circular yardstick:** Does your task catalogue only describe what today's AST already does?
- **Scope-exclusion excuses:** Are you inventing "principles" to excuse a genuine missing mode
  (e.g., `seed`, `patch`, `absent`, `release`) instead of fixing the algebra?
- **Orphaned memories:** Is there any state root, displaced copy, or cache that has a writer
  but no CLI reader, restorer, or deleter (or tells users to edit internal state by hand)?
- **Smuggled irreversibility:** Do hooks or triggers hide one-way side effects inside an
  operation that promises exact rollback?
- **Dual-track drift:** Does the plan leave an old way and a new way coexisting?

Finish every master RFC with a **Decommissioning & Coherence Map** listing every legacy
module, diagnostic code, spec sentence, and mutant to delete in the **same PR** that lands
its replacement, plus a closing full-repository coherence sweep issue.

## References

- [executable-basis-template.md](./references/executable-basis-template.md) — `docs/basis/{tools,tasks}.toml` starters, carrier discipline, and `tests/basis.rs` BFS + irredundancy checks.
- [alloy6-adversary-guide.md](./references/alloy6-adversary-guide.md) — Alloy 6 (`alloy exec`) temporal adversary idioms, Non-Tautology Probes, `mutants/*.als` single-line perturbation calibration, and headless CLI recipe.
- [algebraic-patterns.md](./references/algebraic-patterns.md) — Battle-tested domain algebras and adversarial audit checklist synthesized from Collet, Gripsack, Tympan, Strop, and Writfold.
