# 4 Laws

Map: [3.0](../3.0.md). Exact definitions: [wiki page 4](../../wiki/3.0/3.0-04-Laws.md).

**Defined as.** A law is a Rust predicate over a kernel function's input and output. tauten generates the claim "for every input the function returns and the law accepts". Engines show it at a strength that is a coverage with a set of assumptions. Every decision owes a case per outcome. Every function with a branch owes an adequacy grade, whose top is a proof that the laws determine the function.

## What 2.x has, and what failed

2.x proves theorems in Lean about a translation of the Rust, listed by hand in two places, with a calibration that mutates and re-proves. What failed:

| Fault | Cause |
|---|---|
| [#308](https://github.com/tauten-dev/tauten/issues/308), [#369](https://github.com/tauten-dev/tauten/issues/369) | a second translator whose statements can be false of the program; arithmetic that means one thing in Rust and another in the statement |
| [#301](https://github.com/tauten-dev/tauten/issues/301), [#402](https://github.com/tauten-dev/tauten/issues/402), [#401](https://github.com/tauten-dev/tauten/issues/401), [#391](https://github.com/tauten-dev/tauten/issues/391) | what is owed for a function decided by lists, names and position; a definition accepted as a theorem |
| [#373](https://github.com/tauten-dev/tauten/issues/373), [#372](https://github.com/tauten-dev/tauten/issues/372) | a decision that always refuses satisfies its claims; a function no closed theorem depends on |
| [#334](https://github.com/tauten-dev/tauten/issues/334) | a proof run with no claims was green |
| cost | mutation was 99% of a gate of 3 h 47 min in 0.x |

Changes to the draft spine:

1. **Strength is a partial order of coverage and assumptions**, not the chain "sampled, bounded, proved". Measured: the bounded engine reached one step where the sampler ran forty. Four labels for laws and world claims: `sampled`, `explored`, `verified` (an SMT verifier on the Rust), `proved` (a proof kernel; the word is reserved for it); a rule's result is labelled `analysed`. `verified` and `proved` are not ordered by the definition, since neither trusted base contains the other; ranking `proved` above is a stated policy.
2. **Non-vacuity is a statement about the laws**, not about the function: "some law is false of every function that never gives this outcome". Running the function on a case shows only that the function gives it.
3. **Adequacy is one claim, determination, with several strengths**, and mutation testing is its sampled strength. Determination shown for all inputs makes mutant runs unnecessary for that function.
4. **Search is outside the gate.** Cases, killing inputs and proofs are found by a command and committed; the gate checks them.
5. **No preconditions.** The input domain is the parameter types.

On the proposal to treat adequacy as a ladder with proofs at the top: it is right at the top and wrong as a chain. `determined` implies the other two grades. `mutants` and `outcomes` do not imply each other. And "determines" makes sense only for a promise that fixes the answer; for one that allows several answers the grade is relative to a stated observation, and for a step function it does not apply at all and the grade owed is `outcomes` over the kinds of request plus `mutants` against the world's claims. Wiki page, 4.4.

## Interface

```rust
#[tauten::law(of = free_slot)]
fn frees_exactly_this(before: &[SlotMeta], handle: &RawHandle, after: &[SlotMeta], out: &bool) -> bool { .. }

#[tauten::case(of = is_live, gives = true)]            const LIVE: (&[SlotMeta], RawHandle) = ..;
#[tauten::impossible(of = index_for_len, outcome = None, reason = "a length fits on this target")]
#[tauten::observe(of = free_slot)]                     fn liveness(after: &[SlotMeta]) -> LiveSet { .. }
#[tauten::witness(of = free_slot, mutant = "retire→wrap@L41")]  const WRAPS: (&[SlotMeta], RawHandle) = ..;
```

The attributes supply statements and evidence. None of them makes a function a subject; the derivation does.

Engines are behind one trait, and each adapter is tauten's code:

```rust
pub trait Engine {
    fn digest(&self) -> Digest;
    fn can_check(&self, claim: &ClaimInput) -> bool;
    fn check(&self, claim: &ClaimInput, bounds: &Bounds, out: &RecordDir) -> Result<(), EngineError>;
}
pub struct Record { pub claim: ClaimId, pub evidence: Evidence, pub engine: Digest, pub header: Header }
```

An adapter writes a record only when every case and witness evaluated inside the engine gave the result of the compiled function. A disagreement writes no record and is an error of the run, "engine and compiled code disagree".

Three adapters: a sampler (proptest), a verifier (Verus), and the proof-kernel route (Charon, Aeneas, Lean). The position, its grounds and what would overturn it are in wiki 4.2; accepting it is decision 1. A bounded model checker is not a required engine.

Commands: `cargo tauten find` searches for cases, witnesses and proofs and writes them into the source; it is never part of a gate. The gate reads and checks.

## Tested against itself

- The six controls of the bake-off as an entry corpus: a planted fault in the decision (red); an always-refusing decision (red by a missing case, not by a safety law); a refactoring that keeps behaviour (green, no statement changed); the link between function and statement removed (red: the subject still owes its laws, by derivation); a false world assumption (counted and shown, see part 5); a weakened property (incomparable entry, part 7).
- A law that is always true; a law that calls its function; a case whose function gives another outcome; a witness that no longer kills; a proof of another statement; a proof with an added axiom: each red.
- The five wrong versions of `propagate` against its law.
- Join 1: an engine adapter made to read another feature set produces an invalid record.
- The link: delete the attribute that ties a function to its second text; the claim "the function equals its text" has no record, so the run is red. A verifier report whose total is right and in which one id is missing: red.
- A verifier told to trust one more item: the count of relaxations rises by one.
- A time-out under load followed by a clean run: the time-out is not found in the cache.

## Cost

Sampler: tier b; build 7 s, 21 to 26 s per million runs (measured). Verifier: tier b; 8 to 9.5 s for one kernel's invariant at any run length, the same after a change (measured, one trial). Proof kernel: tier c; 22 s and 459 s for that kernel, about 606 s for the largest adopter's gate by the 2.x route (measured); owed by default only for tauten's own kernels. Adequacy: [part 12](12-tiers-and-cost.md). Search: unbounded, outside the gate; 67 to 431 s per product at 5 s per outcome (measured).

What adopters would owe under rule NV as they stand: 34 to 48 new statements across seven products, against 1,298 under a fixed-shape rule (measured).

## Limits

The statement is the author's; first-order over one call; operators are a fixed list; coverage compares sizes and not distributions. Wiki page, 4.8.

## If the author does not use it

A public function with a branch, a loop or a call, and no law is red at the first build, with a law skeleton for its signature. A law that says nothing is red by rule NV and by its adequacy grade.
