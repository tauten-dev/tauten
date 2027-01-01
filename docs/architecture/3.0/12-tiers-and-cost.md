# 12 Tiers and cost

Map: [3.0](../3.0.md). Exact definitions, the full table of operations and the figures: [wiki page 12](../../wiki/3.0/3.0-12-Tiers-and-cost.md).

**Defined as.** Four tiers with a minimum per claim that never falls from one tier to the next. The set of claims is the same at every tier. Each tier has a budget in seconds; over budget is red. Only tier d, on the build server, qualifies a release. Every result prints its tier and, per claim, what was shown.

This part was not in the draft spine as a part; the spine had "run-time budget per part".

## What 2.x has, and what failed

2.x has one gate per kind of check and no stated budget. 0.x's mutation run was 99% of 3 h 47 min ([#183](https://github.com/tauten-dev/tauten/issues/183)) and was replaced, not bounded. The largest adopter's proofs gate is about 606 s, of which 475 s is building proofs that mostly did not change. Nothing in a result says how much was run.

## The tiers

| Tier | When | Strength reached | Budget (proposed for signature) |
|---|---|---|---|
| a | every `cargo check` and `cargo build` | facts; every rule; closure; Rule B; what is owed is derived, and a missing law, case, invariant, witness or capability is red | 10 s after an edit to one crate; 90 s from nothing |
| b | every test run and commit | every law and case sampled; the verifier for kernels that changed; witnesses replayed; explorer at the required shape (three commands, two crashes); adequacy grade of changed functions | 60 s |
| c | before a merge | kernel-checked proofs for what changed and what depends on it; explorer at the stated bound; replay smoke set; for tauten, stages B1 to B4 | 10 min |
| d | the build server, for a release or on demand | everything from nothing; replay of the full set; all adequacy; ties with their partings; both ratchet counts; for tauten, B5 and the metamorphic set | 60 min |

Tiers do not weaken anything: an obligation exists from tier a. What a tier decides is how strongly it must have been shown **by then**.

## Interface

```text
cargo check / cargo build          tier a, through the wrapper
cargo tauten test                  tier b
cargo tauten merge                 tier c
tauten qualify                     tier d; refuses to run outside the build server's job
cargo tauten find                  the search; no tier
```

```text
verdict: green   tier: b (test)   NOT a qualification   budget 60 s, used 41 s
claims: 214 owed; at this tier 214 satisfied; at tier d 131 would still be owed stronger evidence
```

The cache is a directory of records named by key (wiki 12.3). Tier d reads only the server's own cache.

## Tested against itself

- Q1: a corpus green at d must be green at a, b and c.
- A claim whose engine is made to sleep past the budget: red, "over budget", naming the claim.
- Cache soundness: change one token in a function at the bottom of a call graph; every record above it must be recomputed. Change a comment; none may be.
- A tier-b result offered to the release step: refused.
- An engine that answers differently on two runs with one key: the error "unstable evidence".

## Cost of adequacy

0.x paid 87.7 s per mutant. 3.0 pays: nothing for a function whose laws are shown, for all inputs, to determine it (480 of 649 existing decisions in a trial, with no change to any product); one call of the law per mutant for a replayed witness; an engine run only for a mutant with no witness. The search that finds witnesses is outside every tier.

## What is not measured

One unmeasured figure decides whether the budgets hold: how far exhaustive exploration reaches on the **full** default world (a reduced world of one adopter's protocol was explored to depth 8, 1.48 million states, in 7.4 s). The verifier's 9 s is one trial on one kernel. Replay is measured: 0.2 to 0.6 s per sequence, so a smoke set before a merge and the full set at qualification. [Open measurements](15-open-measurements.md) gives the method for each and what the design does if it fails.

## Limits

Budgets are for a product of the largest current adopter's size; wall-clock time on a shared machine is not exact; caching assumes deterministic engines. Wiki page, 12.7.
