# Alloy 6 Executable Adversary Modeling & Calibration Guide

Alloy 6 (`alloy` v6.2.0, whose command-line release has a bundled JRE and
native `minisat`/`glucose`/`sat4j` solvers) adds Electrum linear temporal logic (`var`,
`always`, `after`, `eventually`, `once`, `historically`) directly to relational first-order
logic. Use it **before locking RFCs** to exhaustively search bounded multi-step attack
traces in seconds.

## 1. Headless CLI Recipe

`alloy exec` runs without X11 or `DISPLAY` and executes every `run`/`check` command in the
file by default. Always direct output to `/tmp/...` or `-` and clean up `/tmp/alloy-*`
afterward so Alloy never leaves generated directories in the repository:

```sh
# 1. Base model: all real assertions must be UNSAT (expect 0), HappyPath_* runs SAT (expect 1):
env -u DISPLAY -u WAYLAND_DISPLAY alloy exec -f -o /tmp/alloy-out models/relational/trust.als && rm -rf /tmp/alloy-out

# 2. Single-line perturbation mutants: each runs the EXACT same assert <Inv> with expect 1 (SAT):
for m in models/relational/mutants/*.als; do
  env -u DISPLAY -u WAYLAND_DISPLAY alloy exec -f -o /tmp/alloy-mut "$m" && rm -rf /tmp/alloy-mut
done

# Print the minimal counterexample trace for one failing check directly to stdout:
env -u DISPLAY -u WAYLAND_DISPLAY alloy exec -f -o - -t text -c NoRootTakeover models/relational/trust.als

# Inspect native Alloy 6.2.0 receipt.json programmatically:
jq '.commands | map_values({type, expects, found: ((.solution // []) | length)})' /tmp/alloy-out/receipt.json
```

**Exit-code contract:** In the base `.als` file, annotate every real safety assertion with
`expect 0` (`UNSAT`, zero counterexamples) and every `run HappyPath_*` reachability witness
with `expect 1` (`SAT`, valid trace found). In `models/relational/mutants/*.als`, run the
**exact byte-identical `assert <Inv>`** against a single dropped/weakened guard with
`expect 1` (`SAT`, counterexample found). `alloy exec` exits `0` iff every command matches
its `expect`.

## 2. The Two Non-Negotiable Alloy Soundness Laws (`TAU-A105`)

Adversarial audits across eight repositories uncovered recurring failure modes that silently
turn Alloy models into verification theater. Every `.als` model **must** satisfy both laws:

### Law 1: The Non-Tautology Law (`TAU-A105a`)

- **Never copy a transition guard or `fact` into an `assert`** (`(P && Q) => Q`), and never
  wrap assertions as `assert Inv { GatePred => ConsequenceThatRepeatsGate }` without checking
  that the world without `fact`s can actually violate `<Inv>`.
- **Never bake protocol invariants into static universe `fact`s** (e.g., constraining every
  `ToolBatch` or `Receipt` atom globally by construction instead of enforcing checks in step
  transition guards) so that assertions hold even when `fact Traces` is deleted.
- **Mechanical Non-Tautology Probe (Mandatory):** Stripping `fact Traces` / operational
  domain axioms from the base `.als` file **must flip 100% of `check <Inv>` commands from
  `UNSAT` to `SAT`**. Any `check` (or conjunct inside a `check`) that remains `UNSAT` with
  transitions removed is a logical tautology and must be rewritten or deleted.

### Law 2: True Single-Line Perturbation Mutant Law (`TAU-A105b`)

- **BAN inline `assert Mutant_*` checks with custom weakened predicates:** Writing a separate
  `pred buggyStep` + `assert Mutant_Foo { buggyStep => ... } expect 1` inside the base `.als`
  file does **not** calibrate your real `assert <Inv>`! Audited inline `Mutant_*` checks
  repeatedly stayed `SAT` even when the target bug was removed (confounded multi-edit
  predicates) while the real `assert <Inv>` remained completely insensitive to dropping the
  actual guard.
- **Calibrate via single-mechanism perturbations (`models/relational/mutants/*.als`):**
  For every `check <Inv>` (and every load-bearing guard in the protocol), create a mutant
  `models/relational/mutants/M01_<what>.als` headed by `//* calibrates: <Inv>` that:
  1. Drops or weakens **exactly one** guard or rule in the model's `pred`/`fact`,
  2. Keeps `assert <Inv> { ... }` **byte-for-byte identical** to the base `.als` file, and
  3. Runs `check <Inv> ... expect 1`, proving `<Inv>` flips from `UNSAT` (base) to `SAT`
     (single-line mutant).

## 3. Forbidden Anti-Patterns Checklist

1. **Premise-restating asserts:** Asserting `validSelection[s] => (no s.chosen => no s.out)`
   when `validSelection[s]` literally contains `(no s.chosen => no s.out)`, or asserting
    cardinality only when order preservation was claimed. State an independent semantic
   consequence (e.g., rank/order equality, active-epoch key provenance, physical reachability).
2. **Excluded adversary moves:** Omitting mid-stream `Cancel`, key rotation before unsigned
   curation, edits *below* an anchored ancestor, or unverified self-declared receipts from
   the transition disjunction. Give the adversary full freedom over untrusted inputs and
   interleavings; only cryptographic hardness (`H4`) or kernel physics restricts them.
3. **Confounded multi-edit mutants:** Dropping three guards at once in a mutant so one enforced
   guard masks two uncalibrated guards. Perturb **one** mechanism per mutant.
4. **Prose over-claiming (`TA8`):** Claiming in RFCs, Wiki pages, or `.als` headers that a
   bounded Alloy check (`for 5 but 6 steps`) proves an unbounded Kleene fixpoint, byte-splice
   offset arithmetic, or multi-process fair liveness. State honestly what Alloy proves
   (`bounded-model`) vs. what Lean 4 (`proved`) or TLA+/TLC (`liveness/deep-concurrency`) owns.

## 4. Core Alloy 6 Idioms & Minimal Runnable Template

1. **Static universe vs. mutable state (`var`):** Keep immutable identities (`Key`, `Node`,
   `Commit`) as plain `sig`s; mark evolving relations (`var trusted: set Key`) with `var`.
2. **Explicit honest + adversary moves + `stutter` in `fact Traces`:** Every event predicate
   must constrain `r'` for **every** `var` relation, and `fact Traces` must include `stutter`
   so finite traces close cleanly into lasso loops.
3. **Positive `HappyPath_*` reachability runs (`expect 1`):** Prove `fact Traces` is consistent
   and exercises every honest transition without vacuity.

### Base Model (`models/relational/trust_root.als`)

```alloy
module trust_root

sig Key {}
one sig State {
  var currentTrusted: set Key,
  var historicalTrusted: set Key,
  var revoked: set Key,
  var compromised: set Key,
  var admittedOpsSignedBy: set Key
}

pred init {
  some State.currentTrusted
  State.historicalTrusted = State.currentTrusted
  no State.revoked
  no State.compromised
  no State.admittedOpsSignedBy
}

// Honest rotation retains unrevoked historical epoch keys while adding a fresh active key
pred rotate[authorizer, fresh: Key] {
  authorizer in State.currentTrusted - State.compromised
  fresh not in State.historicalTrusted + State.revoked
  State.currentTrusted' = (State.currentTrusted - authorizer) + fresh
  State.historicalTrusted' = State.historicalTrusted + fresh
  State.revoked' = State.revoked
  State.compromised' = State.compromised
  State.admittedOpsSignedBy' = State.admittedOpsSignedBy
}

// Honest revocation permanently invalidates a key across current and historical epochs
pred revoke[k: Key] {
  k in State.historicalTrusted
  some (State.currentTrusted - k)
  State.currentTrusted' = State.currentTrusted - k
  State.historicalTrusted' = State.historicalTrusted
  State.revoked' = State.revoked + k
  State.compromised' = State.compromised
  State.admittedOpsSignedBy' = State.admittedOpsSignedBy
}

pred stealKey[k: Key] {
  k not in State.compromised + State.revoked
  State.compromised' = State.compromised + k
  State.currentTrusted' = State.currentTrusted
  State.historicalTrusted' = State.historicalTrusted
  State.revoked' = State.revoked
  State.admittedOpsSignedBy' = State.admittedOpsSignedBy
}

// Adversary or operator submits an operation signed by k; gate requires active unrevoked key
pred submitSignedOp[k: Key] {
  k in State.currentTrusted - State.revoked
  State.admittedOpsSignedBy' = State.admittedOpsSignedBy + k
  State.currentTrusted' = State.currentTrusted
  State.historicalTrusted' = State.historicalTrusted
  State.revoked' = State.revoked
  State.compromised' = State.compromised
}

pred stutter {
  State.currentTrusted' = State.currentTrusted
  State.historicalTrusted' = State.historicalTrusted
  State.revoked' = State.revoked
  State.compromised' = State.compromised
  State.admittedOpsSignedBy' = State.admittedOpsSignedBy
}

fact Traces {
  init
  always (
    (some a, f: Key | rotate[a, f])
    or (some k: Key | revoke[k])
    or (some k: Key | stealKey[k])
    or (some k: Key | submitSignedOp[k])
    or stutter
  )
}

// Real safety invariants (MUST be UNSAT -> expect 0; MUST flip to SAT if `fact Traces` is deleted!)
assert RevokedNeverActive {
  always no (State.currentTrusted & State.revoked)
}

assert AdmittedOpWasActiveAtSubmission {
  always (all k: State.admittedOpsSignedBy | once (k in State.currentTrusted - State.revoked))
}

check RevokedNeverActive for 4 but 6 steps expect 0
check AdmittedOpWasActiveAtSubmission for 4 but 6 steps expect 0

run HappyPath_RotateAndRevoke {
  eventually (some State.revoked and some State.admittedOpsSignedBy)
} for 4 but 6 steps expect 1
```

### Calibrating Single-Line Mutant (`models/relational/mutants/M01_rotate_retrusts_revoked.als`)

```alloy
//* calibrates: RevokedNeverActive
//* perturbation: drop `+ State.revoked` exclusion from `rotate`
// Exact copy of trust_root.als with ONE guard weakened:
//   fresh not in State.historicalTrusted   // (dropped `+ State.revoked`)
// and running the EXACT byte-identical `assert RevokedNeverActive`:
check RevokedNeverActive for 4 but 6 steps expect 1
```
