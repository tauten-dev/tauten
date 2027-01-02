<!-- converted -->
# 12 Tiers and cost

Map: [3.0](../3.0.md). Exact definitions, the statements and the table of costs: [wiki page 12](../../wiki/3.0/3.0-12-Tiers-and-cost.md).

**In short.** Four tiers with the same claims, a minimum for each claim that never falls from one tier to the next, and jobs that add up. Each tier has a budget of time; over it there is no verdict. Only tier d, on the build server, qualifies a release, and it reads no cache. A record is used again when its key is the same, and the key is the hash of everything the engine's answer may depend on.

## What 2.x has, and what failed

2.x has one gate for each kind of check and no stated budget. 0.x's mutation run was 99% of 3 h 47 min ([#183](https://github.com/tauten-dev/tauten/issues/183)) and was replaced, not bounded. The largest adopter's proofs gate is about 606 s, of which 475 s is building proofs that mostly did not change. Nothing in a result says how much was run.

## How it will be built

**The table of tiers** is one function of the policy: kind of claim and tier in, minimum out. Its default is `defaultMin` in `spec/3.0/lean/Spec3/P12Cache.lean`, quoted on wiki 12.2. The jobs of a tier are its own tasks and those of every earlier tier, each with the limits of the tier that adds it. A policy is refused when its minimums do not rise, when a shape does not lie within the next bound, or when the small set of replayed runs is not part of the full one. The claim about every answer that a law accepts has a minimum for all answers, and a policy that puts a bound in its place is refused. These are conditions of the statements on wiki 12.2, so the tool checks them at the start and does not assume them.

**Two kinds of finding.** A structural finding (an effect outside the budget, a type that is not closed, a missing statement, a law that does not look at its result) is a compiler error, at tier a. An evidential finding (a missing or stale case, witness or record) is in the verdict and is never a compiler error. So the search always has a tree that compiles.

**The ledger** is read at tiers c and d only. A tier on the machine of an author gives it nothing and gets nothing from it.

**The commands.**

```text
cargo check / cargo build          tier a, through the wrapper
cargo tauten test                  tier b
cargo tauten merge                 tier c
tauten qualify                     tier d; refuses to run outside the build server's job
cargo tauten find                  the search; no tier
```

**How a run ends.**

```text
status 0   green
status 1   red: the reasons, each with its claim
status 2   no verdict: over budget, with the claims that took the time; or the tool could not start
```

```text
verdict: green   tier: b (test)   NOT a qualification   budget 60 s, used 41 s
claims: 214 owed, 0 waived; 83 structural only at this tier; 131 would be owed stronger evidence at tier d
functions that owe nothing, 2: parse_header, skip_line
```

**The cache** is a directory of records. A file's name is the hash of the job (claim, issuer, draw, configuration, purpose) and the key. Tiers a to c read and write the one of the working copy. Tier d has none: the run is given no path to one.

**The key** is computed from a value with the fields of `Input` in the same Lean file. Three rules for the code:

- The value is built first and hashed second. There is no function that hashes as it walks, so that the value can be printed and two of them compared. "Why was this done again?" is then a question with an exact answer.
- The adapter of an engine is given this value and nothing else. It writes a directory from it and runs the engine there. What is not in the value is then missing in the run, and not silently read.
- The cone is the query of wiki page 1. No second walk over references exists.

**The seed** of a sampler is the hash of the claim: its kind, its arguments, and the statement, the types and the generator with everything that they refer to, and the number of the draw. It leaves out the function, the number of samples, the engine, the toolchain and the unit. So an ordinary change of a function keeps its draws.

## Tested against itself

What is checked now, in Lean and in the sketch:

| Check | Where |
|---|---|
| the default table rises; tier a requires no job; Q0, Q1, the clean checkout | `Spec3/P12Cache.lean`, part `Judge.Tiers` |
| 16 wrong keys, each with an engine and two inputs | the same file, part `Judge.Key` |
| the first form of the table on five situations, such as a clean checkout and an edit | `spec/3.0/sketch/expected/tiers.txt` |

What is checked on the skeleton of the tool, by `spec/3.0/trace/check.sh`: the trees that are green at d are green at a to c; a run past its budget ends with status 2; a comment changes no key; a planted record changes nothing at tier d; a record of one run is refused in another.

What will be checked on the built tool:

- A set of trees that are green at d is green at a, b and c with the same records, and at a with none.
- An engine is made to sleep past the budget: status 2, naming the claim.
- One token changes in a function at the bottom of a call graph: every record above it is made again. A comment changes: none is.
- One program for each kind of reference in Rust, in two versions: the key differs.
- The result of a tier b run is offered to the release step: refused.
- A cache with a planted record is put where tier d could find it: nothing changes.
- An engine that answers differently on two runs with one key: red, with both answers.

## What is open

- **The cost of the ledger** (row price.replays of [wiki page 7](../../wiki/3.0/3.0-07-Ratchet.md)): one job at tiers c and d for each counterexample that nobody acknowledged.
- **Claims about adequacy** have a kind and a minimum (wiki 12.2), and the skeleton does not derive them yet.
- **That an engine reads only its input.** The directory made from the input is the plan. What a sandbox does not stop, such as the clock, needs a row in the [trusted base](09-trusted-base.md).
- **The list of the kinds of reference**, which belongs to [facts](01-facts.md).
- **The budgets.** One figure decides whether they hold: how far exhaustive exploration reaches on the full default world. A reduced world of one adopter's protocol was explored to depth 8, 1.48 million states, in 7.4 s. The verifier's 9 s is one trial on one kernel. [Open measurements](15-open-measurements.md) gives the method for each, and what the design does if it fails.
- **Tier d without a cache** repeats every proof for every release. Its time is not measured. If it does not fit, the first thing to give back is the cache of engines that ran in a directory made from their input, and nothing else.

## Cost of adequacy

0.x paid 87.7 s for each changed copy of a function. 3.0 pays nothing for a function whose laws are shown, for all inputs, to determine it (480 of 649 existing decisions in a trial, with no change to any product); one call of the law for a copy with a witness; and an engine run only for a copy without one. The search that finds witnesses is outside every tier.

## Limits

Budgets are for a product of the size of the largest adopter of today. Time on a shared machine is not exact. Reuse assumes engines that are steady and read only their input. Wiki page, 12.9.
