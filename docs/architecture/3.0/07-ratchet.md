<!-- converted -->
# 7 The ratchet

Map: [3.0](../3.0.md). Exact definitions and statements: [wiki page 7](../../wiki/3.0/3.0-07-Ratchet.md).

**In short.** Everything that can make green easier is an entry of one manifest, computed from the source. The build server stores the manifest of each qualified commit. A candidate is compared with its base entry by entry, by the tool of the base. Every entry that is looser or incomparable is counted and shown.

## What 2.x has, and what failed

2.x has several lock and ratchet files in the repository, for effects, persisted shapes, advice and calibration. Each has its own flag to record it again. One of them has a shrink-only check in Lean.

| Fault | Cause |
|---|---|
| [#376](https://github.com/tauten-dev/tauten/issues/376) | recording a lock again says nothing about what changed |
| [#385](https://github.com/tauten-dev/tauten/issues/385) | a commit that replaces the gate's command, entry point, image or environment is judged by the gate it replaced |
| [#337](https://github.com/tauten-dev/tauten/issues/337), [#396](https://github.com/tauten-dev/tauten/issues/396) | lock files written in place; a failed or stopped build leaves them changed or partial |
| [#338](https://github.com/tauten-dev/tauten/issues/338) | publishing did not depend on the gate |
| [#362](https://github.com/tauten-dev/tauten/issues/362) | a change of serialization attributes did not change the recorded shape |
| [#303](https://github.com/tauten-dev/tauten/issues/303) | tauten's own gate lacked parts it demands of others |
| a lowered pin of tauten | caught by nothing: the pin was not an entry |
| 9 of 14 planted faults in the build definition qualified | the gate's definition lived in the repository it gated |

## How it will be built

The crate `tauten-ratchet` is a kernel crate. Its types and its two functions follow `spec/3.0/lean/Spec3/P07Ratchet.lean`.

| In the Lean file | In the crate | What the Rust adds |
|---|---|---|
| `Key` | the key of an entry | the kind, and the subject as the compiler identifies it. A key and its entry have one kind, by type |
| `Entry` | the value of an entry | a variant for each kind, with digests and descriptions in place of functions |
| `Man` | the manifest | a sorted map. It is written as canonical JSON |
| `Tight` | a comparison for each kind | it is a total match, so a new kind without a comparison does not compile |
| `mark` | the mark | computed from two answers, and never written by hand |
| `counted` | the count | over the keys of both maps, in one merge |

**An entry about what was shown** compares coverages as the verdict does, by their descriptions. When the crate cannot tell that one contains the other, it says no, and the entry is counted. That is the safe direction.

**The entry "rest"** is the hash of all that the derivation read from the policy and from the cones of the claims, minus what has a kind of its own. The derivation takes its input through one reader that records each read. So a new field of the policy lands in the rest without anyone adding it. The result names the texts behind that entry which differ.

**Names of engines.** A task names the part that an engine plays, such as "the verifier". The digest is in the pin. If tasks held digests, a new version of an engine would count once for each claim.

**The seed of a sampler** is a hash of the statement, the types and the generator. It leaves out the body of the function that the law is about, and the number of draws (row seed.body on [wiki page 12](../../wiki/3.0/3.0-12-Tiers-and-cost.md)). The key for the cache still holds the body, as it must: the claim is checked again when the body changes, on the same draws.

**A fresh draw is not part of what was shown.** At tier d the sampler also draws with a number of the run. That record can find a counterexample, and it goes to the verdict. In the manifest it would make each qualification differ from the one before, by 1 for each claim. The function that fills the entry has to leave it out; no type forbids it, and the skeleton had it wrong at first.

**The manifest** is written to `target/tauten/manifest.json` by every run. The job of the build server uploads it after a qualified run. The job is defined on the server:

```text
1 check out the commit
2 fetch the base manifests (fork point, last release) from the server's store
3 run the tauten pinned by the BASE: compare the base with the candidate's tree
4 if a pin changed: both versions derive the manifest of the candidate, and the two are compared
5 run the candidate's pinned tauten at tier d
6 store the result and the manifest under the commit
7 accept a release tag only for a commit with a stored green result of tier d
```

Step 4 gives a number only when both could read the tree and agree on all but pins. Otherwise the answer is "not comparable", which is a value of its own and not a count.

**Persisted shapes.** For each type that passes a serializer, the hash of its encoded form as the facts describe it, attributes included, is part of a promise ([#362](https://github.com/tauten-dev/tauten/issues/362)). Every artifact that a release publishes is a subject, and must have been built by the qualified run ([#398](https://github.com/tauten-dev/tauten/issues/398)).

**A release with a count above 0** is not blocked. It waits for one acknowledgement by the owner, which is stored with the hash of the list that was read. If the list changes, the acknowledgement does not fit any more.

## Tested against itself

What is checked now, in Lean:

- the mark and the count are the only functions that meet their descriptions (rows mark.exact and count.exact);
- 16 wrong comparers are rejected (row count.wrong);
- a count of 0 keeps the promises and what was shown, along a line of commits too (rows R1a, R1b and R2);
- the countermodels to the earlier forms still hold of those forms.

What will be checked on the crate and the built tool:

- The Rust comparison equals the Lean one, through the translation. It is one of the three functions of stage 0 ([part 11](11-tauten-under-itself.md)).
- One planted change for each kind of entry and each direction: a wider budget; each relaxation of the list; a lower minimum; a base more for a strength; a smaller bound; one token of a law; one token of a helper that a law calls; an emptied generator; a law deleted; a function deleted with its laws; a lower pin of tauten; another digest of an engine; an ignored test; an attribute of a serialized type; the sentence of an objective. Each appears with the right mark.
- Pairs of commits that must have a count of 0: an edit of a body; an edit elsewhere in the crate; a new version number; items in another order.
- The fourteen planted faults in the build definition from the verification of 2.x, run against the job of the server. Each fails qualification or is an incomparable entry.
- A candidate that brings a comparer without any changes to report. The count is not affected, because the tool of the base ran.

## What is open

- **The facts of the compiler.** Pairs of commits with a count of 0, and pairs without, are run on the skeleton of the tool (rows manifest-from-tree and points-keep-their-names). Its facts are read from text. The same pairs have to be run when the reader exists.
- **A floor for a kind of claim** has a number of draws and no generator and no seed, because those belong to one claim. The type of a coverage asks for all three. The skeleton writes zeros.

## Cost

Tier a for writing the manifest. The comparison is two file reads and a merge of sorted maps. The tool of the base is fetched once for each base, by digest. A commit that changes a pin derives the manifest twice.

## Limits

There is no base at the first release. A rename is a claim lost and a claim gained. A fix without a test can be lost at a count of 0. The count does not weigh. The server has to be honest and keep its store. Wiki page, 7.8.

## If the author does not use it

It is not the author's to use. A relaxation is an entry wherever it is written, and the comparison runs on the server.
