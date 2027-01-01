# 6 The verdict algebra

Map: [3.0](../3.0.md). Exact definitions: [wiki page 6](../../wiki/3.0/3.0-06-Verdict.md).

**Defined as.** One pure function from obligations (derived from the source), records (written by engines; valid when the key is the one this run computes, and written in this run or taken from a cache its tier trusts) and errors to a colour. Green needs: no error, something owed, everything owed satisfied at its minimum. Six laws say it cannot err towards green.

## What 2.x has, and what failed

2.x decides "passed" in several places: each subcommand, a summary line parsed from text, scripts of the product, the build server's reading of an exit status.

| Fault | Cause |
|---|---|
| [#334](https://github.com/tauten-dev/tauten/issues/334) | zero claims was green |
| [#299](https://github.com/tauten-dev/tauten/issues/299) | wrong directory, unknown key, missing or stale facts: green |
| [#390](https://github.com/tauten-dev/tauten/issues/390), [#399](https://github.com/tauten-dev/tauten/issues/399), [#400](https://github.com/tauten-dev/tauten/issues/400) | the result read from text: only the last summary, a quoted line, output cut at a bad byte |
| [#370](https://github.com/tauten-dev/tauten/issues/370) | a product's script could state the verdict |
| [#307](https://github.com/tauten-dev/tauten/issues/307) | a runner that forgot a check passed |
| [#392](https://github.com/tauten-dev/tauten/issues/392), [#393](https://github.com/tauten-dev/tauten/issues/393) | an unreadable model and checks that could not run counted as passed |
| [#384](https://github.com/tauten-dev/tauten/issues/384) | a test that stopped running was invisible |

Changes to the draft spine:

1. **Obligations attach to subjects found by structure.** The draft had "every claim has a strength"; that leaves open where claims come from, and in 2.x they came from lists. Here laws and proofs are evidence for obligations that exist whether or not anybody wrote them.
2. **Evidence is kept as a set per claim**, because the order is partial.
3. **Monotonicity is six small laws of one function** (V1 to V6). "A later commit is not greener than its gate allows" is not among them: that is part 7, and it is a count, not a theorem.

## Interface

```rust
// tauten-verdict: the first crate built, a kernel crate with no dependencies
pub struct ClaimId   { pub kind: ClaimKind, pub subject: SubjectKey, pub statement: Hash256 }
pub enum   Evidence  { Refuted(Witness), Unchecked, Stated, Held { cover: Coverage, assumes: AssumptionSet } }
pub struct Obligation{ pub claim: ClaimId, pub minimum: Evidence }
pub struct Record    { pub claim: ClaimId, pub evidence: Evidence, pub engine: Digest, pub header: Header }
pub enum   Verdict   { Green(Green), Red(Vec<Reason>) }      // `Green` has a private constructor
pub fn verdict(policy: &Policy, owed: &[Obligation], records: &[Record], errors: &[RunError]) -> Verdict;
pub fn at_least(policy: &Policy, minimum: &Evidence, shown: &Evidence) -> bool;   // the policy's order of wiki 4.2
```

The command-line program returns status 0 only from a function that takes a `Green` by value. The result is one file, `target/tauten/result.json`, with a schema generated from the types; the printed summary is rendered from that file by one function. Records are binary files in a directory created for the run and named by its nonce.

Tests are subjects: the test inventory (each test, whether it is ignored, which feature guards it) is read from the facts, and an ignored test is a relaxation entry that needs a reason.

## Tested against itself

- The six laws, proved; the function is determined by them.
- Entry tests for each row of the table above: an empty claim set; a wrong directory; a fact file from another run; a log containing a quoted summary line; output with an invalid byte; a missing shard; a script that prints success; an engine that exits 0 and writes no record. Each red.
- Metamorphic, on the built binary: remove any one record, fact file or law from a green run; the verdict must not stay green unless the removed thing was owed by nothing, and the count must not fall.
- The exit path: a search of the fact base of the command-line crate shows one call site of `std::process::exit` with status 0, inside the function that consumes `Green`.

## Cost

Tier a. Linear in obligations plus records.

## Limits

As good as the derivation of what is owed; says "shown at this strength under these assumptions" and no more; an engine binary with the pinned digest is trusted. Wiki page, 6.7.

## If the author does not use it

There is no way not to: every command that checks ends in this function.
