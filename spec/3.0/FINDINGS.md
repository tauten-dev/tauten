# Findings: what is false or too weak in the 3.0 mathematics

Found by writing the definitions of `docs/wiki/3.0/` in Lean as the pages state them and trying to prove each statement. Every countermodel below is a term in `lean/`, accepted by Lean's kernel; [STATUS](STATUS.md) gives the name for each statement. Each **repair is a proposal**: the smallest corrected statement that could be proved. The designer decides.

"Known" says whether the point had been raised in an earlier review of the draft.

## Ranked

### F1. The six verdict laws accept a wrong verdict function (page 6)

*Known.* Page 6.4 says V1 to V6 determine the function, page 11 rests stage 0 and the rejection of a second implementation on that.

- As written, V2 and V3 together have **one** solution: the function that is always red. Nothing owed is red (V3), and any `Ob` contains the empty set, so by V2 no `Ob` can be better than red.
- With V2 repaired, the laws hold of the page's formula with `m ⊑ e` replaced by **any** test that is kept by stronger records and by weaker minimums. So the laws mention the order and cannot tell which order is in use. Four wrong tests pass all six: no comparison, coverage only, engine ignored, assumptions ignored. The first is green when `proved` is owed and only `stated` is shown.
- Adding a seventh law, "all satisfied gives green", does not help: the function that accepts any positive record satisfies it too (this last point is new).

*Repair.* One specification with the comparison inside it; V1 to V6 follow from it, and it has one solution:

```text
verdict(Ob, R, X) = green  ⇔  X = ∅  ∧  Ob ≠ ∅  ∧  ∀ (c, m) ∈ Ob.
    (no refutation of c in R)  ∧  ( m = waived  ∨  ∃ (c, e) ∈ R.  m ≤ e )

stated ≤ stated,   stated ≤ held(…),
held(κ, b, A) ≤ held(κ′, b′, A′)  ⇔  κ ⊑ κ′  ∧  b ≤_Π b′  ∧  A′ ⊆ A
```

A minimum `m` is `waived`, `stated` or `held(κ, b, A)`, never a refutation. `b` is the engine route, `A` the extra assumptions of the claim, `≤_Π` the policy's preorder on routes.

### F2. Under the order as written, `verified` does not meet a minimum of `sampled` (pages 4.2, 6.6, 12.1)

*The question how later evidence meets an earlier minimum had been asked; that the answer is "it does not" is new.*

`held(κ, A) ⊑ held(κ′, A′)` needs `A′ ⊆ A`. A verifier's record carries the verifier's assumptions, which a sampler's minimum does not list. By hand: minimum `held(sampled(1000), ∅)`, record `held(all, {verifier})`; `{verifier} ⊄ ∅`. So

- the second row of the worked example 6.6 is red by the page's own function if the verifier's record is the only one;
- the default table of tiers (`sampled` at b, `verified` at d) does not rise in `⊑_Π`, which is the hypothesis of Q1.

The cause is that the set `A` in a minimum does two jobs: it names the engine, and it is the list of assumptions a claim is allowed to use. *Repair:* the pair (route, extra assumptions), ordered pointwise, as in F1. With the four labels ranked by the policy, the default table rises.

### F3. `⊑_Π` breaks under a shared assumption (page 4.2)

*Known.* `held(all, {V, a})` is not below `held(all, {P, a})`: the only way from V to P is the ranked pair, which has no `a`, and `a` cannot be added on the other side. So a kernel-checked proof under "allocation succeeds" fails a `verified` minimum that allows it. The same repair as F2 removes it, and gives a property worth having: evidence that meets a minimum uses only assumptions that the minimum lists.

### F4. Equal keys do not mean equal results (Q2, page 12.3)

Determinism says that equal **inputs** give equal results. The key does not hold the whole input.

| Left out | Countermodel | Known |
|---|---|---|
| the predicate of a parameter's type | `f(x) = x − 2` on `x ≥ 2`; the type is weakened to all `x`. Same key, the law now fails | yes |
| the generator | always 0, then always 1, law `y = 0` | yes |
| the fresh seed of tier d | two runs at tier d, two seeds, one key | yes |
| **whose body is whose** | `closure(f)` is written as the **set** `{ body(g) }`. Let `f` call `g` or `h` by its argument, and exchange the bodies of `g` and `h`. Same body of `f`, same set, same key; `f` computes something else | that identities belong in the key had been said; the countermodel is new |

*Repair.* Reuse is sound for every deterministic engine **exactly when** equal keys imply that the engine reads equal inputs (both directions are proved). For the closure: a table from function to body instead of a set, proved sufficient.

### F5. Atomic publication: three separate defects (page 5.7)

1. *Known.* "Old or new" fails on the second command. A is durable. Publish B up to the rename, kill. A reader sees B, A is still durable. Begin publishing C. Power loss. A returns: neither B nor C.
2. **New.** **No invariant on configurations can say the promise.** `old` and `new` are not in `(s, w, p, q)`, and after a power loss `s = s₀`. Two histories end in the same configuration: "publish B, power loss before the rename" keeps the promise, the run of item 1 breaks it. So `Inv : S × W × Pend × I* → bool` is the wrong type for this claim.
3. **The rest of the claim accepts a publisher that does nothing.** From a start with nothing pending, a kernel that exits at once leaves `dst` old at every point: invariant and goal hold. So does one that leaves out the last sync and reports success. (That losing the last sync goes unseen was known; the idle publisher is new.) The goal "`dst` is old or new" is also true in every initial configuration, so the worked example fails the page's own row "the goal is not free" (5.4).

*What the durability model must remember.* Nothing more: the pair `(D, P)` is enough. What has to change is the claim. Let `After(w)` be the set of contents a power loss could leave under `dst` in world `w`. Proved for the four requests, from **every** starting state with a fresh temporary file:

- at every point of the call, `After(now) ⊆ After(start) ∪ { new }`;
- after the fourth answer, `After(now) = { new }`: acknowledged means durable. This clause rejects both wrong publishers;
- "old or new" follows when `After(start)` has one element, for example when nothing is pending.

So the claim needs `After(start)` carried from the start of the call (a ghost value of the run), or a kernel that first syncs the directory and a claim that begins after that sync.

### F6. The progress claim of page 5 does not give the promise of page 0

**New.** Page 0 promises quiet progress "from **every** reachable configuration". The formula of 5.4 quantifies over reachable configurations with `p = off` only. By hand: a kernel reads one bit twice; if the answers agree it ends, if they differ it reads for ever. From `off` with nobody else moving, the two answers agree, so `Claim_◇` holds with N = 5. Let another program change the bit between the two reads and then stop: the process never ends, however quiet the world is from then on. That is a check-then-act fault, the kind the six rules were chosen to show, and the progress claim cannot see it.

*Proposal.* State the claim from every reachable configuration, running ones included. Its cost is the same exploration with more starting points.

### F7. "Determined" is awarded without the function being determined (pages 4.4, 4.7, 9.2 item 4, 12.4)

*Known.* The form `out == e(x)` shows that the law accepts one answer per input. It does not mention `f`. If `f` differs from `e` at an input the sampler missed, `Det(f)` is false and `e` is another function that satisfies the law, so item 4 of G is false. And determination explored up to a bound leaves answers above the bound: the law "0 or b + 1" agrees with the function up to `b` and accepts another one.

*Repair.* The form **and** the law held for all inputs give `Det` and `Sat(L) = {f}`. Where `Det` itself was shown for all inputs and answers, item 4 holds with no further hypothesis. A1 must not be used to skip mutants for the explored grade.

### F8. A count of zero lets promises weaken (R1, R2, page 7)

Each is a pair of commits with count 0 and a green candidate.

| Change | Known |
|---|---|
| an assumption's predicate becomes `false`; the entry is "present, with its reason" | yes |
| a catalog entry's effect set is emptied | yes |
| a helper that the law calls changes, the law's text does not | yes |
| the sampler's generator becomes constant | yes |
| the claim is now shown by the other pinned engine, under assumptions the base did not use | yes |
| **the claim was shown for all inputs and is now shown by 1,000 samples, which is the minimum** | new |

The last refutes R1's gloss ("shown at least as strongly") and R2 ("no promise's strength falls"): only the minimum is an entry, and nothing records what the base had shown. A separate known point: the base's tool may be unable to read a candidate with a newer toolchain, and then there is no count.

*Repair.* One entry per claim with the hash of what the statement **means** (its closure, types and domain), the minimum, the bounds and the generator; relaxations compared by content. Then, proved: with count 0 and a green candidate, every promise of the base is **met at the base's own minimum**, so by evidence of at least that coverage, by a route ranked at least as high, under no assumption the base's minimum did not list. If the owner wants "shown at least as strongly", the evidence shown must be an entry as well.

### F9. Agreement is taken for correctness (S, page 11)

*Known.* `T_n` is assumed correct on tauten's own source and concluded correct on two adopters. Let both tools answer "held" for every source; on an adopter the truth is "refuted". All agreements hold. *Repair:* assume correctness on each source separately. Also, B3 compares claims "in both results", so a new tool that knows **no** claim agrees with every tool; agreement has to be over the union of claims.

### F10. Theorem N's list of four is not complete (page 10)

- *Known.* An error disappears: the tier's time budget is raised, or a tool does not crash the second time.
- **New as a case of N.** Evidence is **removed**. Two generators sample one law and one of them refutes it; the author deletes that generator. Case 2 speaks of evidence added. No statement, minimum, relaxation or line of code changed, and by F8 no entry changed either: red to green with count 0.
- Principle N and 4.6 contradict each other: 4.6 owes "each law present", so what is owed depends on a statement. Deleting a law that fails is such an edit (the count does see that one).

*Repair.* The exact list at the level of the verdict, proved: an error went away; or nothing was owed; or an obligation that failed was dropped or lowered; or a **refutation went away**; or a record was added. A refutation that disappears has to be reported by itself.

### F11. The pool law accepts the mutant that wraps (page 4.7)

*Known for the case of the largest generation.* More generally, the law accepts **every** function that leaves the slot unoccupied, whatever generation it writes, at every table. The difference shows at the next allocation. By hand: slot `(occupied, MAX)`, free it. Shipped: `(retired, MAX)`. Mutant: `(free, 0)`. No handle is live in either. Allocate: in the mutant handle `(0, 0)` is live, and it was freed long ago.

*Repair.* Two observations of a state are to be compared after every sequence of operations. That relation is preserved by the operations and is the coarsest one that is (proved for any state and operations). The real promise, "a freed handle is never live again", is proved of a model of the shipped functions for every history, and the mutant breaks it.

### F12. Two holes in the six rules (pages 0 and 5.4)

*Known.* (others) may put an event into the queue while no process runs, and (start) needs an empty queue. One correction: the block is **not permanent**. Every rule except (power) keeps it, so commands can be started again after a power loss and not before. *Repair:* an event for no process is lost; then every reachable `off` configuration can start any command.

*Known.* A kernel that answers `wait` to some command meets no `Claim_◇`, for any goal and any bound. *Repair:* "comes to rest", ended or waiting with an empty queue, from every command and from every event at rest. A waiting kernel meets it.

### F13. The grade for a step function asks for something no bound with slack gives (page 4.4)

*Known.* Two kernels meet the same progress claim with N = 12; where one asks to set the flag, the other first looks. So the claims force no kind of request. No repair is proposed. A claim about the **effect** a request leaves in the world (as in F5) does force it.

### F14. "A decision owes a law" has no finite solution (pages 4.3, 4.6)

*Known.* A law returns `bool`, so it is a decision, and its input is larger than its subject's. In a finite program that obeys the rule there is no decision at all. Laws have to be a class of their own that owes something else.

### F15. V2 and Q1 at the edges (pages 6.4, 12.1)

*Known.* ∅ is red and one waived claim is green. A minimum `refuted` raised to `unchecked` turns red into green. *Repair:* something was owed before, and a minimum is not a refutation; then only a waiver can be raised to a waiver. For added obligations alone the first condition is enough. Q1 needs only the second, since a green later tier owed something. Q1 is about one set of records and one set of errors; real tiers have their own.

### F16. "Generated" and "tied" do not reach the Rust (page 8.1)

**New.** Two hand-written files with the same text each satisfy the definition of generated: the generator copies the other one, which is in `Tree ∖ {d}`. And a check that compares a file with a stored copy of itself is a tie: it passes, and fails on a changed file. Neither looks at the Rust, and neither is counted as "not tied". *Repair:* a generator may read the Rust and only files generated earlier in a fixed order, and then every generated file is a function of the Rust; a tie needs a parting on **each** side, and then the check depends on the Rust.

### F17. Rules that report something missing are not monotone (page 1.6)

*Known.* "A law is owed and there is none" disappears when a law is added. *Repair:* negation over relations already computed.

### F18. Rule NV passes for a law that accepts nothing (page 4.3)

*Known.* If no answer is accepted at `x₀`, every outcome is forced there. "This is exactly rule NV" (4.4) is therefore true only for functions that pass their laws. *Repair:* at the same case, the function returns, the law accepts the answer, and the answer has the class.

### F19. Two hypotheses missing around A1 and A2 (page 4.4)

*Known.* "Then `Sat(L_f) = {f}`" needs `f ∈ Sat(L_f)`; the law `false` determines every function. A2 is true of one relation and false of one text: `y = helper(x)`, and the helper changes.

### F20. "More samples cover more" (pages 4.2, 12.3)

*Known that samples must be nested.* The cause here is in the design: the seed is taken from the key, and the key holds the number of samples, so 2,000 samples need not contain the 1,000 drawn before. The order is sound when one generator has one seed for every count (proved).

### F21. An assumption that leaves no starting state (page 5.3)

*Known in part.* "Not contradictory" speaks of reachable configurations; with no starting state there are none, and every invariant and progress claim holds. What does catch it is the row "the goal is false in some initial configuration", **if** that row is read in the narrowed world. The page does not say in which world.

### F22. A `stated` record is never valid (pages 4.2, 6.2)

*Known.* 6.2 asks every record for a pinned engine; 4.2 says no engine writes `stated`. Read literally, tier a is always red for a claim that needs an engine.

### F23. The marks of the ratchet (pages 7.2, 7.5)

*Known.* Tighter and looser can both apply: two reasons for one relaxation, or two minimums equivalent in the policy's order, and the page's order of cases then says `tighter` in both directions. In particular, if the proof route trusts everything the verifier trusts, lowering `proved` to `verified` reads as `tighter`. Only two kinds say what an absent entry means, so the worked example counts 3 and not 2. *Repair:* exclusive marks, and a rule for absence for each kind.

### F24. Smaller ones

- **New.** "A minimum of `proved` is met only by kernel-checked evidence" depends on the sets: if `A_V ⊆ A_P`, a `verified` record meets it. F2's repair makes it a matter of the route.
- **New.** "More evidence never makes a result worse" (page 6, plain words) is false: a refutation is evidence. V1 is about stronger records.
- **New.** `held(sampled(0, γ), A)` stands above `stated`: a sampler that ran nothing meets `stated`.
- **New.** R2's transitivity needs that a key names its kind of entry.
- *Known.* An invariant over an abstract world transfers through `β` only.
- *Known.* E2's proof calls a state with no open edge a fixed point. It need not be one; the algorithm's result is, for the other reason the proof gives. E2 is true.
- *Known.* A run in which everything owed is waived is green, with no record at all. The specification of F1 keeps this.

## Findings no earlier review had

1. F6: the progress claim of page 5 does not give the promise of page 0, and misses a hang after one interference.
2. F5.2: the publication promise cannot be an invariant on configurations; F5.3: an idle publisher meets invariant and goal, and the goal fails the page's own row.
3. F2: a `verified` record does not meet a `sampled` minimum; the worked example is red and the default tiers are not nested.
4. F8, last row: the strength that was shown can fall from all inputs to the bare minimum at count 0; R2 is false.
5. F16: two hand-written copies "generate" each other; a file is "tied" by a copy of itself.
6. F10: deleting the generator that refutes turns red to green outside N's four cases, and with F8 at count 0.
7. F4, last row: the countermodel for a closure hashed as a set.
8. F1, last point: the six laws and the missing direction still admit the function that ignores strength.
9. F12: the blocked start ends with a power loss, and with nothing else.
10. F24: the five marked "new".

## Readings chosen where a definition is open

Each is a place where two implementers could differ, and so a finding.

| Where | Open | Chosen |
|---|---|---|
| 0, rule (kernel) | the formula keeps `q` at exit, the sentence below drops it | dropped |
| 0, rule (others) | what an event for no process means | kept, as written; lost, in the repair |
| 5.4, "ends within N steps" | runs that are stuck or wait | every maximal quiet run must end, and a wait is no end |
| 5.4, "from start(x)" | before or after (start) has fired; a start that the queue blocks | after it has fired, with an empty queue |
| 5.4, "some initial configuration" | of which world | see F21 |
| 5.7, `old` | what a reader sees, or what is durable, when the call starts | what a reader sees; the countermodel breaks the other choice at entry |
| 5.2, a name and its data | whether a rename moves data | names point to inodes |
| 4.2, `refuted` | whether two counterexamples are ordered | equivalent |
| 4.2, `bounded(b)` | a number in 4.2, a triple in 5.4 | a number for laws, a triple for manifest bounds |
| 4.2 and 6.6, minimums | `sampled(1000)` without its generator, `grade mutants` and "a law exists" are not elements of `Ev` | the generator is part of the minimum; grades and existence are outside the order |
| 4.4, `α(y) = α(f(x))` | `f(x)` may not be defined | then it is false |
| 4.4, A2, "hash for hash" | the law's text, or all it reaches | one relation; the text reading is refuted |
| 6.4, `R ⪯ R′` | refuted claims, or refuted records | records, as written; the repair speaks of claims |
| 6.4, V2 | one statement for two cases | stated separately |
| 7.1, absent entries | no rule for nine of eleven kinds | "otherwise", hence incomparable |
| 7.2, minimums | whose ranking compares them when the rankings differ | one order for both |
| 7.1, `minimum` | "only relaxations lower a minimum for one claim", and a minimum has a key for one claim | both kept |
| 12.3, `closure(f)` | a set of bodies, or a table | a set, as written |
| 12.3, trust | whether tiers a to c accept a server's record | no, as written |

## Not formalizable here

The conditions F1 to F6 of page 1 (not the findings above), ID1, ID2 and determinism of the fact base; E3; E4; C; Rule B; Rule I, replay and "tied"; items 1, 2, 3, 5 and 6 of G; the lemma of 10.4. They speak about compiled Rust, the compiler, an engine or a real host. Their proofs on the pages are arguments and should be labelled so; "theorem" should be kept for a row of STATUS that is proved.

What the models here leave out: a claim is a number, hashes do not collide, the sets are finite lists, and the pool and publication models were written by hand from the source and the page, so they are as good as that reading.
