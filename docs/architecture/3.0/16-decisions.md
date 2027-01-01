# 16 The owner's decisions

Map: [3.0](../3.0.md).

Five. Everything else in this design is a position the design takes and defends; these five are the owner's because they trade one of the owner's goods against another, or commit the owner's time.

## 1. The engines for claims about all inputs

The question: which engines stand behind evidence that covers every input, and what each is called.

**Recommendation (not a decision; the owner decides).** Accept the position of [wiki 4.2](../../wiki/3.0/3.0-04-Laws.md): Verus gives the strength `verified` and is the default for laws of kernel functions and for the lemmas of an invariant; the route through Charon, Aeneas and Lean gives `proved`, a word reserved for evidence checked by a proof kernel, and is owed only for tauten's own kernels, the bootstrap's stage 0, and any claim the owner marks; a bounded model checker is not a required engine. Ranking `proved` above `verified` is a policy, since neither trusted base contains the other.

Grounds, from a bake-off of 1 January 2027 on one kernel: Verus showed the invariant for runs of any length, start and merge included, in 8 to 9.5 s, with about 500 lines of specification and proof and 190 attribute lines, and for functions without loops or early returns the Rust body was its own specification. The Lean route's proof of the same theorem reaches 8,660 hand-written lines and builds in 459 s in a 30.5 GB image. The bounded model checker did not finish (2 of 35 harnesses out of memory). At 9 s the verifier runs in the tier of every test run.

**The strongest point against.** It is one trial, by one builder, on one protocol whose Lean proof already existed to lean on. The verifier's result is accepted by an SMT solver, not a small kernel; it reads the source through its own compiler version, so join 1 is wider; its attributes sit in kernel code; and it is a second pinned toolchain. The owner dropped this tool on 2026-12-18, and at least one adopter's own rules say its innermost code is proved in Lean only. Keeping both engines means two toolchains for good. The design answers each in wiki 4.2 and names four measurements, any of which would overturn the position; none of them has been run.

## 2. The default minimums

The question: how strongly must each kind of claim be shown at qualification for a release to be green.

**Recommendation (not a decision; the owner decides).** Laws of decisions and of step functions: `verified`. Other laws: `sampled` with a stated number. World invariants: `explored` at the required shape and tied by replay; `verified` where the author has written an inductive invariant. Adequacy: grade `mutants` or above. "Returns": `verified`. For tauten's own kernels: `proved`. A product may raise any of these; lowering one is a looser entry.

**The strongest point against.** `verified` for every decision makes a product's green depend on one verifier measured on one kernel. If it proves unstable, every adopter's gate flickers. The weaker alternative, `sampled` as the floor with `verified` encouraged, keeps products moving whatever the verifier does, and leaves the most important functions of a product shown on samples only. The recommendation takes the stronger floor because 9 s makes it affordable, and the measurements of decision 1 are what would reverse it.

## 3. The tier budgets

The question: the four numbers of [part 12](12-tiers-and-cost.md), as the charter's fourth objective.

**Recommendation (not a decision; the owner decides).** 10 s after an edit and 90 s from nothing at every build; 60 s at every test run; 10 min before a merge; 60 min at qualification. Over budget is red.

**The strongest point against.** Five of the figures behind these numbers are estimates (wiki 12.5), and the one for exhaustive exploration is measured on a reduced world only. Signing now means that the first adopter may be red for cost on its first day, and the remedy then is a weaker bound, which is a loosening. Signing after the trial on the full default world would avoid that; it would also leave the agent's loop without a stated limit while 3.0 is being built, which is how 0.x reached 3 h 47 min.

## 4. What a count above zero does at a release

The question: the ratchet counts looser and incomparable entries. Does a non-zero count against the last release block it?

**Recommendation (not a decision; the owner decides).** It does not block. The release is held until the owner has acknowledged the list: one act, recorded on the build server with the list's hash. A count of zero needs nothing.

**The strongest point against.** An acknowledgement is a click, and a long list trains clicking. A hard block with an explicit per-entry approval is stricter. It also makes every reworded law an owner's task, and the owner has said the goal is a number to read and not a diff.

## 5. The adopters while 2.x is frozen

The question: nine products pin tauten 2.x or earlier; 2.x receives no work; 3.0 cannot be adopted in part, because nothing in it is opt-in.

**Recommendation (not a decision; the owner decides).** Products with no code (tally, kerf, haft) start on 3.0 at build step 2 and are its first users. Products on 2.x stay on their pin, with its known faults listed in their own results, until build step 6, and then move one at a time, each starting with a first manifest the owner reads once. Moving includes rewriting each shell's sequencing of effects as kernel states ([part 5](05-world.md)); that is the largest single piece of work in a move. No compatibility layer.

**The strongest point against.** For months the adopters run on a checker whose faults are known and documented, and some of those faults are "green with nothing checked". A minimal 2.x maintenance line for exactly those would cost little compute and would contradict the decision to stop 2.x; the alternative is to accept that an adopter's green means less than it says until it moves.
