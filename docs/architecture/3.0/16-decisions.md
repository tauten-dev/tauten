# 16 The owner's decisions

Map: [3.0](../3.0.md).

Five. Everything else in this design is a position the design takes and defends; these five are the owner's because they trade one of the owner's goods against another, or commit the owner's time.

## 1. The engine for `proved`

The question: which prover stands behind the strength `proved` for new kernels, and what happens to the proofs that exist.

**Recommendation (not a decision; the owner decides).** For new kernels, Verus: an SMT-based prover that reads Rust with annotations in Rust. Keep the existing kernel proofs (propagation, pool, stamp) in Lean over the Charon and Aeneas translation until each is rewritten, behind the same `Engine` trait. Make this final only when the open rows of the tool comparison are filled ([#378](https://github.com/tauten-dev/tauten/issues/378)).

Grounds: in the comparison it proved the safety property of one adopter's kernel for runs of any length, world included, in 8 to 9.5 s, with its statements in Rust; the present route took 197 to 318 s for that kernel and about 606 s for the whole adopter, and needs a translation step and a 30 GB image. It keeps "one source of truth": the annotations are in the Rust. The other route is not closed by this: in the world trial the Rust world passed through the Charon and Aeneas translation unchanged, in under 30 s and with no axioms.

**The strongest point against.** Its proofs are accepted by a solver and not checked by a small proof kernel, so T6 grows by a large program. The owner dropped this tool once, on 2026-12-18. And in the comparison, removing the one attribute that tied a function to its specification left a changed function green; in 3.0 that case is closed by derivation (the function still owes its laws), but it shows how much this engine rests on annotations being present. A second toolchain beside the first is also a second thing to pin and rebuild.

## 2. The default minimums

The question: how strongly must each kind of claim be shown at qualification for a release to be green.

**Recommendation (not a decision; the owner decides).** Laws of decisions and of step functions: `bounded` or `proved`. Other laws: `sampled` with a stated number. World invariants: `bounded` at a stated depth. Adequacy: grade `mutants` or above. "Returns": `bounded`. A product may raise any of these; lowering one is a looser entry.

**The strongest point against.** `bounded` at a small bound is weaker than a large sample (part 4), so a minimum of "bounded" can be met by a check that covers less than the sampler already did. The alternative, `proved` for every decision, is honest and would stop every adopter for weeks. The recommendation buys movement with a weaker floor, and the printed coverage is what keeps it honest.

## 3. The tier budgets

The question: the four numbers of [part 12](12-tiers-and-cost.md), as the charter's fourth objective.

**Recommendation (not a decision; the owner decides).** 10 s after an edit and 90 s from nothing at every build; 60 s at every test run; 10 min before a merge; 60 min at qualification. Over budget is red.

**The strongest point against.** Two of the figures behind these numbers are estimates, and the one for exhaustive exploration has no measurement at all. Signing now means that the first adopter may be red for cost on its first day, and the remedy then is a weaker bound, which is a loosening. Signing after the world trial would avoid that; it would also leave the agent's loop without a stated limit while 3.0 is being built, which is how 0.x reached 3 h 47 min.

## 4. What a count above zero does at a release

The question: the ratchet counts looser and incomparable entries. Does a non-zero count against the last release block it?

**Recommendation (not a decision; the owner decides).** It does not block. The release is held until the owner has acknowledged the list: one act, recorded on the build server with the list's hash. A count of zero needs nothing.

**The strongest point against.** An acknowledgement is a click, and a long list trains clicking. A hard block with an explicit per-entry approval is stricter. It also makes every reworded law an owner's task, and the owner has said the goal is a number to read and not a diff.

## 5. The adopters while 2.x is frozen

The question: nine products pin tauten 2.x or earlier; 2.x receives no work; 3.0 cannot be adopted in part, because nothing in it is opt-in.

**Recommendation (not a decision; the owner decides).** Products with no code (tally, kerf, haft) start on 3.0 at build step 2 and are its first users. Products on 2.x stay on their pin, with its known faults listed in their own results, until build step 6, and then move one at a time, each starting with a first manifest the owner reads once. Moving includes rewriting each shell's sequencing of effects as kernel states ([part 5](05-world.md)); that is the largest single piece of work in a move. No compatibility layer.

**The strongest point against.** For months the adopters run on a checker whose faults are known and documented, and some of those faults are "green with nothing checked". A minimal 2.x maintenance line for exactly those would cost little compute and would contradict the decision to stop 2.x; the alternative is to accept that an adopter's green means less than it says until it moves.
