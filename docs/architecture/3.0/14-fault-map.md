# 14 Every known fault of 2.x, and the part that answers it

Map: [3.0](../3.0.md). The list is the one of [#403](https://github.com/tauten-dev/tauten/issues/403), "3.0 entry tests", in its order, with [#407](https://github.com/tauten-dev/tauten/issues/407) added. It contains every open fault of the milestone "1 · Bedrock: a green result means something".

**I** = the design makes the fault impossible: there is no place for it to occur. **V** = the design makes it visible: it can occur and is then red or counted. The last column is the mechanism, which is what an attack should aim at.

## The checker sees what is there

| Issue | Part | | Mechanism |
|---|---|---|---|
| #298 call or type reference lost through a re-export or a name | 1 | I | joins on compiler identity only (ID1); an unresolved reference is the error F6 |
| #318 effect through a passed function, trait object, type argument, `Drop`, static initializer | 2 | I | instances; drop calls; `reify`/`indirect`; `static` edges |
| #276 unknown external crate or function pointer counts as no effect | 2 | I | `unknown` is in no budget |
| #304 unknown part of a system-call crate, unnamed `std::os` function, unresolved generic call | 2 | I | opaque and uncatalogued is `unknown`; generic calls are resolved per instance |
| #364 a write through a staged write is an effect of the caller | 2 | I | a write is a request the kernel returns; no product function performs it |
| #274 every form of indexing that can panic | 1, 2 | I | bounds assertions are rows read from MIR, whatever the source form |
| #347 `x[..]` is not reported | 1 | I | the compiler emits no assertion for it, so there is no row |
| #345 `assert!` reported, `debug_assert!` not | 1 | I | assertions are rows of the build that ships; a debug assertion is absent from it. The result names the build mode |
| #346 a panic inside a macro of the same crate | 1 | I | rows come after expansion; `Origin` names the macro for the message |
| #340 which arithmetic panics are covered | 2 | I | overflow, division and remainder are assertion rows; overflow checking is required on (C4) |
| #341 a standard function that panics; a panicking function passed by name | 2 | I | `panic` in the catalog entry; passed functions through `reify` |
| #344 a use through a re-export counts against the right crate | 1 | I | the definition's crate and the crate named in the path are both in the row; the rule states which it uses |
| #394 a forbidden dependency used only in a signature, constant, pattern or import | 1 | I | the dependency rule is over `sig`, `part` and every reference row, not only calls |
| #361 production code making a test fake | 3 | I | fakes are in a separate package; a non-test unit depending on it is red, by package identity |
| #395 `tests/` and `benches/` taken for production code | 1 | I | the unit's target kind comes from Cargo |
| #354 interior mutability in code treated as pure | 2 | I | `state`; kernel shape |

## Locks and ratchets

| Issue | Part | | Mechanism |
|---|---|---|---|
| #376 recording a lock again says nothing | 7 | I | no lock to record; every change is a marked entry |
| #319 library and binary of one name share an entry | 1, 7 | I | entries are keyed by unit |
| #362 a change of Serde attributes changes the written format | 7 | V | the persisted shape's hash is computed from the encoded form; a statement entry |
| #337 a failed build changes a lock | 7 | I | a gate writes no tracked file |
| #396 a stopped write leaves a partial file | 7, 3 | I | the same; tauten's own outputs go through its staged write |

## A green result means that something was checked

| Issue | Part | | Mechanism |
|---|---|---|---|
| #299 wrong directory, unknown key, unused flag, missing or stale facts | 6 | I | each is an error; an error is red (V6); facts carry the run's nonce |
| #307 a runner that forgets a check | 6, 10 | I | one verdict function; obligations derived; no separate commands to forget |
| #334 a proof run with no claims; a claim without a theorem | 6 | I | V3, V4 |
| #390 only the last summary read; a shard missing | 6 | I | records, not summaries; an absent record is `unchecked` |
| #399 a traced or quoted line taken as a result | 6 | I | text is never a record |
| #400 reading stops at invalid bytes | 6 | I | the same; a record that does not decode is an error |
| #370 a project's script states the verdict | 6 | I | only tauten's engine adapters write records, into a directory named by the nonce |
| #384 a test that stopped running | 6, 7 | V | tests are subjects; an ignored or feature-guarded test is a relaxation with a reason |
| #385 a commit weakens the gate | 7 | V | the gate's definition is on the server and is an entry; the base's tool compares |
| #392 a model that cannot be read | 6, 8 | I | an error |
| #393 checks that could not run counted as passed | 6 | I | no record, so `unchecked`; named in the result |

## Proofs say what the sentences about them say

| Issue | Part | | Mechanism |
|---|---|---|---|
| #300 the propagation theorem is too weak | 2, 4 | I | the law is exactness; five wrong algorithms are committed witnesses |
| #301 every kernel function has a claim, whatever its name or place | 6, 10 | I | subjects by structure (Principle N) |
| #372 a function that a closed model calls matters to no theorem | 4, 5 | I | every decision that `step` reaches owes a committed mutant and run that break a world claim; the default world cannot be stricter than the code, since it is not written by the product |
| #407 the machine library delivers, decides and acts in one step over one world value | 5 | I | six fixed rules; each request is its own transition and an outside move is enabled between any two |
| #373 a decision that always refuses | 4 | I | rule NV |
| #401 a definition accepted as a theorem; a library that does not exist | 4, 6 | I | a record names the hash of the generated statement; nothing is matched by name |
| #402 belonging decided by name prefix | 1, 4 | I | a law names its function by path resolved by the compiler |
| #391 a claim listed twice | 6 | I | obligations are a set keyed by claim id |
| #308 a second translator | 4 | I | the statement is the compiled Rust; there is no second text |
| #348 a finding labelled stronger than its evidence | 4, 6 | I | labels are regions of the evidence order, printed with coverage and assumptions |

## Types that keep their promise

| Issue | Part | | Mechanism |
|---|---|---|---|
| #333 a derive builds a value that breaks the predicate | 3 | I | closure: `make` and `impl` rows outside the construct's own |
| #336 change after the check through interior mutability | 3 | I | frozen |
| #387 a clone that breaks the predicate | 3 | I | allowed traits only as the standard derive writes them; inner types frozen |
| #388 `.len()` with a meaning from scope | 3 | I | callees of a predicate by identity, from a fixed list |
| #389 a macro drops part of the item | 3 | V | the macro refuses what it does not keep; tested on every item form |
| #369 arithmetic of a predicate differs between Rust and the statement | 2, 4 | I | one statement, the compiled one; overflow checking on in every build |
| #368 construction or change around the constructor | 3 | I | closure condition 1 |
| #379 a crate takes tauten's name | 1, 3 | I | package identity (ID2) |
| #273 a stamp accepted by another cell, or after a change | 3 | I | issuer identity in the stamp |
| #339 a handle accepted by another pool, a clone, a constant pool | 3 | I | issuer identity; no `Clone`; identity 0 excluded |
| #367 an id accepted by another vector of its brand | 3 | I | the brand token is consumed by one vector |

## The project's own gates and documents

| Issue | Part | | Mechanism |
|---|---|---|---|
| #302 every rule has a planted violation and a control; one list | 1, 8 | I | required fields of a rule definition; the list is generated |
| #303 tauten runs on itself; a missing binary is an error | 11 | I | tauten as a product; every artifact is a subject |
| #305 documents claim only what a gate shows | 8 | V | generated, tied or counted |
| #363 lists, counts, versions, names in documents | 8 | I | generated blocks |
| #306 the proof toolchain rebuilt from the repository, named by digest | 7, 9 | V | pins by digest are entries; the image build must reproduce the digest |
| #338 publishing does not depend on the gate | 7 | I | the server accepts a release tag only for a commit with a stored tier-d green |
| #398 artifacts a release publishes are not built by a gate | 7 | I | each published artifact is a subject of the qualified run |
| #397 extraction deletes the old files first | 8 | I | derived files are written and renamed |

## Faults and work that no part covers

| Item | Why no part covers it |
|---|---|
| a fix whose test was never written | reverting it changes no statement, subject or test; the count is zero (wiki 7.6). The model of tauten's charter finds the same. Only the habit "a fix comes with an entry test" closes it, and a habit is not a mechanism |
| #343 enrolment in the build server; #306 where it is about the server | the design assumes an honest server that keeps its store (T12). Making it so is operations |
| #309 rehearsal against two adopters | it is stage condition B5 of part 11, so the check is designed; running it is work |
| #349 the version and its notes; #310 the record of what was done | process |
| a defect in the server's own job definition at the first release | no base exists to compare against |
| a blind spot shared by every stage and planted by no entry test | part 11's limit |
| what an early 2.x fix took away on purpose (#383: a sound snapshot of a pool) | a missing feature, in milestone `3.0 · 3` |
| promises about what is drawn (layout, colour, the screen shows the true state) | the reach study of the charter leaves these kinds of guarantee with the products or a kit above tauten |
