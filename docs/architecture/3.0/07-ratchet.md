# 7 The ratchet

Map: [3.0](../3.0.md). Exact definitions: [wiki page 7](../../wiki/3.0/3.0-07-Ratchet.md).

**Defined as.** Everything that can make green easier is an entry of one manifest, computed from the source. The build server stores the manifest of each qualified commit. A candidate is compared with its base entry by entry, by the base's tool; every looser or incomparable entry is counted and shown.

## What 2.x has, and what failed

2.x has several lock and ratchet files in the repository (effects, persisted shapes, advice, calibration), each with its own "record again" flag, and a proved shrink-only check for one of them.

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

Changes to the draft spine:

1. **The manifest is derived, not stored in the repository.** There is nothing to record again, and nothing to corrupt.
2. **The base is held by the build server and the comparison is run by the base's tool.** Otherwise the one who is checked supplies both the base and the comparer.
3. **Three marks become four**: "incomparable" is its own mark, for a changed statement, pin or gate definition. Calling those "looser" would be a guess; calling them "same" is the fault.
4. **The pin of tauten and the engines, the gate definition, the ranking of the labels, the tier budgets and the charter's sentences are entries.**
5. **Two counts**, against the fork point and against the last release.

## Interface

```rust
// tauten-ratchet: a kernel crate
pub struct Manifest { pub entries: BTreeMap<EntryKey, Entry> }
pub enum   Mark { Same, Tighter, Looser, Incomparable }
pub struct Change { pub key: EntryKey, pub base: Option<Entry>, pub candidate: Option<Entry>, pub mark: Mark }
pub fn compare(base: &Manifest, candidate: &Manifest) -> Vec<Change>;
pub fn count(changes: &[Change]) -> u32;                       // looser + incomparable
```

The manifest is canonical JSON with sorted keys, written to `target/tauten/manifest.json` by every run and uploaded by the build server's job after a qualified run. The job is defined on the server:

```text
1 check out the commit        2 fetch the base manifests (fork point, last release) from the server's store
3 run the BASE's pinned tauten binary: `tauten compare --base … --candidate-tree .`
4 run the candidate's pinned tauten at tier d     5 store result and manifest under the commit
6 a release tag is accepted only for a commit with a stored green tier-d result
```

Persisted shapes are entries: for each type that passes a serialization entry point, the hash of its encoded form as the facts describe it, attributes included ([#362](https://github.com/tauten-dev/tauten/issues/362)). Every artifact a release publishes is a subject that must have been built by the qualified run ([#398](https://github.com/tauten-dev/tauten/issues/398)).

## Tested against itself

- `compare`: R1 as its law; determined, since the comparison is a formula.
- One planted change per entry kind and direction: widen a budget; add each of the thirteen relaxations; lower a minimum; change the ranking of the labels; shrink a bound; change one law by one token; delete a law; delete a function with its laws; lower the pin of tauten; change the engine digest; ignore a test; change a serialization attribute; change an objective's sentence. Each must appear with the right mark, and none may appear as "same".
- The fourteen planted faults in the build definition from the 2.x verification, run against the server's job: each must fail qualification or appear as an incomparable gate entry.
- The candidate ships a comparer that returns no changes: the count is unaffected, because the base's tool ran.

## Cost

Tier a for writing the manifest. The comparison is two file reads and a merge of sorted maps. Running the base's tool needs its binary: fetched once per base, by digest.

## Limits

No base at the first release; a rename is a removed and an added subject; a fix without a test can be lost at count zero; the count does not weigh; the server must be honest and keep its store. Wiki page, 7.6.

## If the author does not use it

It is not the author's to use. A relaxation written anywhere is an entry; the comparison runs on the server.
