<!-- converted -->
# 7 The ratchet

Map: [3.0](../3.0.md). Exact definitions and statements: [wiki page 7](../../wiki/3.0/3.0-07-Ratchet.md).

**In short.** Everything that can make green easier is an entry of one manifest, computed from the source. The build server stores one baseline, the manifest of the last commit that it merged into the main line, and a ledger of what its runs did not see met. A candidate is compared with the baseline entry by entry, by the tool of the baseline. Every entry that is looser or incomparable is counted and shown.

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

**A fresh draw is not part of what was shown.** At tier d the sampler also draws with a number of the run. That record can find a counterexample, and it goes to the verdict. In the manifest it would make each qualification differ from the one before, by 1 for each claim. So the function that fills the entry takes records of another type, and only a record of a job that shows something can become one:

<!-- code sketch/iface/src/design/verdict.rs#Lasting -->

```rust
/// What a valid record showed, if it lasts: what a fresh draw showed is another thing in each run. The manifest takes these and
/// nothing else, and only [`ValidRecord::lasting`] makes one. `Ratchet.Lasting`.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Data)]
pub struct Lasting { claim: ClaimId, evidence: Evidence }
```

<!-- end -->

The program `fresh-is-shown` in `spec/3.0/sketch/stops` tries to hand it a fresh draw and does not compile.

**The ledger** is a file for each run, written by the tool and kept by the server. `P07Server.lean` has its definition, and that of the server around it.

<!-- code sketch/cargo-tauten/src/ledger.rs#What -->

```rust
/// What was not met: the claim by its name, all that was promised for it, its tasks, and the code that it is about.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Data)]
pub struct What { pub claim: ClaimId, pub promise: Entry, pub tasks: Entry, pub code: Hash256, pub failure: Failure }
```

<!-- end -->

- A run writes the file as soon as it has a plan, with an entry for each required job. It writes it again after each counterexample and at the end. The server enters a counterexample when its record is admitted. So a run that is stopped at any time leaves a file that says at least as much as is true.
- The server hands the whole ledger to a run before the plan is made, as it does the base manifest. At tier d a ledger that is missing or cannot be read is an error, and the run is red. An empty ledger is a file too.
- The pinned tool of the candidate builds the jobs, because only it can build the candidate's law. The tool of the base makes the list and the count. That the candidate's tool asks for every job is trusted (T8).
- A counterexample is stored as an expression of Rust in one fixed form, with the type of each number. What `Debug` prints is not used. The run reads the expression back and runs it once more before the entry is made. If it cannot be read, or does not fail again, the entry says `unresolved`, and every candidate has it on its list.
- A claim has one entry for each counterexample and one for each job without an answer, at each tier up to the one that ran. An entry says which tier failed and what minimum it asked for.
- The verdict and the entries come from one function, `outcomeAt`. The tool must not make them in two places.

**The manifest** is written to `target/tauten/manifest.json` by every run. The job of the build server uploads it after a qualified run. The job is defined on the server:

```text
1 check out the commit
2 look up both tauten pins in the list of released versions; fetch the baseline (wiki 7.9) and the ledger from the server's store
3 read the pins of the baseline and of the candidate from their files; if one differs, nothing else may
4 run the candidate's pinned tauten at tier d; enter each counterexample as its record is admitted;
  when it was run again and failed again, confirm it; until then its entry is unresolved
5 end the run, at its time budget or when it is dead, and enter what was not met at each tier; admit nothing after that
6 run the tauten pinned by the BASELINE on the candidate's tree and on the records that last: its manifest, its list of the ledger
7 the two manifests agree on every entry, and on the pins of step 3; then count against the baseline, each entry that
  cannot be compared by its name, and add the list
8 store the result and the manifest under the commit
9 to merge or to release: only a run that completed green, with each old input run that is owed now;
  compute the count and the list again; if nothing is unread, act in the same step
  a merge makes the manifest the baseline, and writes it as a ref; nothing else moves it
  a release asks for tier d and for a commit that was the baseline, and adds a tag
```

Step 7 gives a number only when both could read the tree and agree. Otherwise the answer is "not comparable", which is a value of its own and not a count.

**Persisted shapes.** For each type that passes a serializer, the hash of its encoded form as the facts describe it, attributes included, is part of a promise ([#362](https://github.com/tauten-dev/tauten/issues/362)). Every artifact that a release publishes is a subject, and must have been built by the qualified run ([#398](https://github.com/tauten-dev/tauten/issues/398)).

**A release with a count above 0** is not blocked. It waits for one acknowledgement by the owner, which is stored with the hash of the list that was read. If the list changes, the acknowledgement does not fit any more. The machine in Lean does not do this yet: it keeps the keys and not what was read (row read.by-key, [#569](https://github.com/tauten-dev/tauten/issues/569)).

## Tested against itself

What is checked now, in Lean:

- the mark and the count are the only functions that meet their descriptions (rows mark.exact and count.exact);
- 16 wrong comparers are rejected (row count.wrong);
- a count of 0 keeps the promises and what was shown, along a line of commits too (rows R1a, R1b and R2);
- the countermodels to the earlier forms still hold of those forms;
- the server is one machine, `step` in `P07Server.lean`. For every state that it can reach: no promise that was ever in the baseline is lost unless the owner read it, code that a run refuted is not merged or released unless the owner read it, a run that has ended is frozen, and a run is merged once (rows silent-loss, ledger.refuted-code, runs.frozen and publish.once);
- the same step is searched in small worlds. A server that leaves out one of the rules shows a trace (row machine.searched).

What is checked on the skeleton, by `spec/3.0/trace/check.sh`: one refuted law goes into the ledger and comes back as a job of the next run; the law is taken out, weakened, or mended; the run is stopped. Two tables there have a run for each place where one part hands a value to the next, and for each input of the count (wiki 7.10 and 7.6).

What will be checked on the crate and the built tool:

- The Rust comparison equals the Lean one, through the translation. It is one of the three functions of stage 0 ([part 11](11-tauten-under-itself.md)).
- One planted change for each kind of entry and each direction: a wider budget; each relaxation of the list; a lower minimum; a base more for a strength; a smaller bound; one token of a law; one token of a helper that a law calls; an emptied generator; a law deleted; a function deleted with its laws; a lower pin of tauten; another digest of an engine; an ignored test; an attribute of a serialized type; the sentence of an objective. Each appears with the right mark.
- Pairs of commits that must have a count of 0: an edit of a body; an edit elsewhere in the crate; a new version number; items in another order.
- The fourteen planted faults in the build definition from the verification of 2.x, run against the job of the server. Each fails qualification or is an incomparable entry.
- A candidate that brings a comparer without any changes to report. The count is not affected, because the tool of the base ran.

## What is open

- **The facts of the compiler.** Pairs of commits with a count of 0, and pairs without, are run on the skeleton of the tool (rows manifest-from-tree and points-keep-their-names). Its facts are read from text. The same pairs have to be run when the reader exists.
- **The old statement** (wiki 7.8). To run a counterexample under the law of its entry, the server needs that law and its helpers, built with the candidate. The skeleton does not do it and lists the entry. That is the safe direction, and costs an acknowledgement.
- **Publication** (wiki 7.9). The skeleton has no server that merges or releases. The rules are in Lean, with a trace for each.
- **Where the ledger is stored**, and who may write to it, is a matter of the server and not of the tool.

## Cost

Tier a for writing the manifest. The comparison is two file reads and a merge of sorted maps. The tool of the base is fetched once for each base, by digest. A commit that changes a pin derives the manifest twice.

## Limits

The baseline is the empty manifest before the first merge. There is one line for each repository, so a fix that stands on an older commit is counted against all that came since. A rename is a claim lost and a claim gained. A fix without a test can be lost at a count of 0. The count does not weigh. The server has to be honest and keep its store. Refuted code that gets a new name is not followed. Wiki page, 7.8, 7.9 and 7.11.

## If the author does not use it

It is not the author's to use. A relaxation is an entry wherever it is written, and the comparison runs on the server.
