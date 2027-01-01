<!-- converted -->
# 14 Every known fault of 2.x, and the part that answers it

Map: [3.0](../3.0.md). The list is the one of [#403](https://github.com/tauten-dev/tauten/issues/403), "3.0 entry tests", in its order, with [#407](https://github.com/tauten-dev/tauten/issues/407) added. It contains every open fault of the milestone "1 · Bedrock: a green result means something".

**I**: where the named part is built as designed, the fault has no place to occur. **V**: it can occur, and is then red or counted, or is found only in part. The last column is the mechanism, which is what a reviewer should press on.

Nothing of this is built, so every line is a plan. A line becomes more than that when its entry test exists and is green. Where a line rests on a statement that is still open, the line says so.

## The checker sees what is there

| Issue | Part | | Mechanism |
|---|---|---|---|
| [#298](https://github.com/tauten-dev/tauten/issues/298) call or type reference lost through a re-export or a name | 1 | I | joins on the compiler's identities only ([wiki 1.1](../../wiki/3.0/3.0-01-Facts.md)); an unresolved reference is an error |
| [#318](https://github.com/tauten-dev/tauten/issues/318) effect through a passed function, trait object, type argument, `Drop`, static initializer | 2 | I | instances; drop calls; `reify`/`indirect`; `static` edges |
| [#276](https://github.com/tauten-dev/tauten/issues/276) unknown external crate or function pointer counts as no effect | 2 | I | what is on no list is `unknown`, and `unknown` is in no budget |
| [#304](https://github.com/tauten-dev/tauten/issues/304) unknown part of a system-call crate, unnamed `std::os` function, unresolved generic call | 2 | I | the same; generic calls are resolved for each instance |
| [#364](https://github.com/tauten-dev/tauten/issues/364) a write through a staged write is an effect of the caller | 2 | I | a write is a request the kernel returns; no product function performs it |
| [#274](https://github.com/tauten-dev/tauten/issues/274) every form of indexing that can panic | 1, 2 | I | bounds assertions are rows read from MIR, whatever the source form |
| [#347](https://github.com/tauten-dev/tauten/issues/347) `x[..]` is not reported | 1 | I | the compiler emits no assertion for it, so there is no row |
| [#345](https://github.com/tauten-dev/tauten/issues/345) `assert!` reported, `debug_assert!` not | 1 | I | assertions are rows of the build that ships; a debug assertion is absent from it. The result names the build mode |
| [#346](https://github.com/tauten-dev/tauten/issues/346) a panic inside a macro of the same crate | 1 | I | rows come after expansion; `Origin` names the macro for the message |
| [#340](https://github.com/tauten-dev/tauten/issues/340) which arithmetic panics are covered | 2 | I | overflow, division and remainder are assertion rows; overflow checking is required on. That every unit of a build has it is open ([#441](https://github.com/tauten-dev/tauten/issues/441)) |
| [#341](https://github.com/tauten-dev/tauten/issues/341) a standard function that panics; a panicking function passed by name | 2 | I | `panic` in the line of the listed function; passed functions through `reify` |
| [#344](https://github.com/tauten-dev/tauten/issues/344) a use through a re-export counts against the right crate | 1 | I | the definition's crate and the crate named in the path are both in the row; the rule states which it uses |
| [#394](https://github.com/tauten-dev/tauten/issues/394) a forbidden dependency used only in a signature, constant, pattern or import | 1 | I | the dependency rule is over `sig`, `part` and every reference row, not only calls |
| [#361](https://github.com/tauten-dev/tauten/issues/361) production code making a test fake | 3 | I | fakes are in a separate package; a non-test unit depending on it is red, by package identity |
| [#395](https://github.com/tauten-dev/tauten/issues/395) `tests/` and `benches/` taken for production code | 1 | I | the unit's target kind comes from Cargo |
| [#354](https://github.com/tauten-dev/tauten/issues/354) interior mutability in code treated as pure | 2 | I | the kind `state`, and the lists of what a kernel may use |

## Locks and ratchets

| Issue | Part | | Mechanism |
|---|---|---|---|
| [#376](https://github.com/tauten-dev/tauten/issues/376) recording a lock again says nothing | 7 | I | no lock to record; every change is a marked entry |
| [#319](https://github.com/tauten-dev/tauten/issues/319) library and binary of one name share an entry | 1, 7 | I | entries are keyed by unit |
| [#362](https://github.com/tauten-dev/tauten/issues/362) a change of Serde attributes changes the written format | 7 | V | the hash of a stored shape is computed from the encoded form, and is an entry |
| [#337](https://github.com/tauten-dev/tauten/issues/337) a failed build changes a lock | 7 | I | a gate writes no tracked file |
| [#396](https://github.com/tauten-dev/tauten/issues/396) a stopped write leaves a partial file | 7, 3 | I | the same; tauten's own outputs go through its staged write |

## A green result means that something was checked

| Issue | Part | | Mechanism |
|---|---|---|---|
| [#299](https://github.com/tauten-dev/tauten/issues/299) wrong directory, unknown key, unused flag, missing or stale facts | 6 | I | each is an error; an error is red ([wiki 6.7](../../wiki/3.0/3.0-06-Verdict.md)); facts carry the run's nonce |
| [#307](https://github.com/tauten-dev/tauten/issues/307) a runner that forgets a check | 6, 10 | I | one verdict function; obligations derived; no separate commands to forget |
| [#334](https://github.com/tauten-dev/tauten/issues/334) a proof run with no claims; a claim that nothing shows | 6 | I | a tree that owes nothing is red, and a claim without a record is not met ([wiki 6.7](../../wiki/3.0/3.0-06-Verdict.md)) |
| [#390](https://github.com/tauten-dev/tauten/issues/390) only the last summary read; a shard missing | 6 | I | records, not summaries; an absent record is `unchecked` |
| [#399](https://github.com/tauten-dev/tauten/issues/399) a traced or quoted line taken as a result | 6 | I | text is never a record |
| [#400](https://github.com/tauten-dev/tauten/issues/400) reading stops at invalid bytes | 6 | I | the same; a record that does not decode is an error |
| [#370](https://github.com/tauten-dev/tauten/issues/370) a project's script states the verdict | 6 | I | only tauten's engine adapters write records, into a directory named by the nonce |
| [#384](https://github.com/tauten-dev/tauten/issues/384) a test that stopped running | 6, 7 | V | tests are subjects; an ignored test, or one behind a feature, is a relaxation with a reason |
| [#385](https://github.com/tauten-dev/tauten/issues/385) a commit weakens the gate | 7 | V | the gate's definition is on the server and is an entry; the base's tool compares; an obligation that a server run did not see met stays in the ledger ([row 13](16-decisions.md)) |
| [#392](https://github.com/tauten-dev/tauten/issues/392) a model that cannot be read | 6, 8 | I | an error |
| [#393](https://github.com/tauten-dev/tauten/issues/393) checks that could not run counted as passed | 6 | I | no record, so `unchecked`; named in the result |

## Proofs say what the sentences about them say

| Issue | Part | | Mechanism |
|---|---|---|---|
| [#300](https://github.com/tauten-dev/tauten/issues/300) the statement about the spread of effects is too weak | 2, 4 | I | the law is exactness; seven wrong algorithms are kept, and each has to fail |
| [#301](https://github.com/tauten-dev/tauten/issues/301) every kernel function has a claim, whatever its name or place | 6, 10 | V | every function that decides and is reachable owes a law, whatever its name ([wiki 10.2](../../wiki/3.0/3.0-10-Nothing-is-opt-in.md)). Not impossible: an instance that is local to a function is not seen yet ([#441](https://github.com/tauten-dev/tauten/issues/441)), and a law can say little |
| [#372](https://github.com/tauten-dev/tauten/issues/372) a function that a closed model calls matters to no statement | 4, 5 | V | every decision that `step` reaches owes a changed copy of it and a run that break a claim about the world; the default world cannot be stricter than the code, since the product does not write it. Not impossible: that such a copy is found for each decision that matters is open ([#457](https://github.com/tauten-dev/tauten/issues/457)) |
| [#407](https://github.com/tauten-dev/tauten/issues/407) the machine library delivers, decides and acts in one step over one world value | 5 | I | the rules of the composition are fixed and are tauten's; each request is a transition of its own, and a move from outside is possible between any two |
| [#373](https://github.com/tauten-dev/tauten/issues/373) a decision that always refuses | 4 | V | a case for each outcome that the type of the answer shows ([wiki 4.3](../../wiki/3.0/3.0-04-Laws.md)). Not impossible: three programs hide the decision where no type shows it, and pass ([#451](https://github.com/tauten-dev/tauten/issues/451)) |
| [#401](https://github.com/tauten-dev/tauten/issues/401) a definition accepted as a statement with its proof; a library that does not exist | 4, 6 | I | a record names the hash of the generated statement; nothing is matched by name |
| [#402](https://github.com/tauten-dev/tauten/issues/402) belonging decided by name prefix | 1, 4 | I | a law names its function by path resolved by the compiler |
| [#391](https://github.com/tauten-dev/tauten/issues/391) a claim listed twice | 6 | I | obligations are a set keyed by claim id |
| [#308](https://github.com/tauten-dev/tauten/issues/308) a second translator | 4 | I | the statement is the compiled Rust; there is no second text |
| [#348](https://github.com/tauten-dev/tauten/issues/348) a finding labelled stronger than its evidence | 4, 6 | I | a label is computed from the coverage and the engine, and printed with both and with the assumptions |

## Types that keep their promise

| Issue | Part | | Mechanism |
|---|---|---|---|
| [#333](https://github.com/tauten-dev/tauten/issues/333) a derive builds a value that breaks the predicate | 3 | I | one rule over every body: who may make, change or take apart a value ([wiki 3.1](../../wiki/3.0/3.0-03-Constructs.md)) |
| [#336](https://github.com/tauten-dev/tauten/issues/336) change after the check through interior mutability | 3 | I | no such type may be inside a construct |
| [#387](https://github.com/tauten-dev/tauten/issues/387) a clone that breaks the predicate | 3 | I | a trait that makes a value is the construct's own or the standard derive's, and its function is under the same rule |
| [#388](https://github.com/tauten-dev/tauten/issues/388) `.len()` with a meaning from scope | 3 | I | callees of a predicate by identity, from a fixed list |
| [#389](https://github.com/tauten-dev/tauten/issues/389) a macro drops part of the item | 3 | V | the macro refuses what it does not keep; tested on every item form |
| [#369](https://github.com/tauten-dev/tauten/issues/369) arithmetic of a predicate differs between Rust and the statement | 2, 4 | I | one statement, the compiled one; overflow checking on in every build |
| [#368](https://github.com/tauten-dev/tauten/issues/368) construction or change around the constructor | 3 | I | the same rule as in [#333](https://github.com/tauten-dev/tauten/issues/333) |
| [#379](https://github.com/tauten-dev/tauten/issues/379) a crate takes tauten's name | 1, 3 | I | the identity of the package, and not its name |
| [#273](https://github.com/tauten-dev/tauten/issues/273) a stamp accepted by another cell, or after a change | 3 | I | issuer identity in the stamp |
| [#339](https://github.com/tauten-dev/tauten/issues/339) a handle accepted by another pool, a clone, a constant pool | 3 | I | issuer identity; no `Clone`; identity 0 excluded |
| [#367](https://github.com/tauten-dev/tauten/issues/367) an id accepted by another vector of its brand | 3 | I | one scope makes one token, and one vector takes it and keeps it |

## The project's own gates and documents

| Issue | Part | | Mechanism |
|---|---|---|---|
| [#302](https://github.com/tauten-dev/tauten/issues/302) every rule has a planted violation and a control; one list | 1, 8 | I | required fields of a rule definition; the list is generated |
| [#303](https://github.com/tauten-dev/tauten/issues/303) tauten runs on itself; a missing binary is an error | 11 | I | tauten as a product; every artifact is a subject |
| [#305](https://github.com/tauten-dev/tauten/issues/305) documents claim only what a gate shows | 8 | V | generated, tied or counted |
| [#363](https://github.com/tauten-dev/tauten/issues/363) lists, counts, versions, names in documents | 8 | I | generated blocks |
| [#306](https://github.com/tauten-dev/tauten/issues/306) the proof toolchain rebuilt from the repository, named by digest | 7, 9 | V | pins by digest are entries; the image build must reproduce the digest |
| [#338](https://github.com/tauten-dev/tauten/issues/338) publishing does not depend on the gate | 7 | I | the server accepts a release tag only for a commit with a stored tier-d green |
| [#398](https://github.com/tauten-dev/tauten/issues/398) artifacts a release publishes are not built by a gate | 7 | I | each published artifact is a subject of the qualified run |
| [#397](https://github.com/tauten-dev/tauten/issues/397) extraction deletes the old files first | 8 | I | derived files are written and renamed |

## Faults and work that no part covers

| Item | Why no part covers it |
|---|---|
| a fix whose test was never written | reverting it changes no statement, subject or test; the count is zero ([wiki 7.9](../../wiki/3.0/3.0-07-Ratchet.md)). The model of tauten's charter finds the same. Only the habit "a fix comes with an entry test" closes it, and a habit is not a mechanism |
| [#343](https://github.com/tauten-dev/tauten/issues/343) enrolment in the build server; [#306](https://github.com/tauten-dev/tauten/issues/306) where it is about the server | the design assumes an honest server that keeps its store (T12). Making it so is operations |
| [#309](https://github.com/tauten-dev/tauten/issues/309) rehearsal against two adopters | it is condition B5 of [part 11](11-tauten-under-itself.md), so the check is designed; running it is work |
| [#349](https://github.com/tauten-dev/tauten/issues/349) the version and its notes; [#310](https://github.com/tauten-dev/tauten/issues/310) the record of what was done | process |
| a defect in the server's own job definition at the first release | no base exists to compare against |
| a blind spot shared by every stage and planted by no entry test | part 11's limit |
| what an early 2.x fix took away on purpose ([#383](https://github.com/tauten-dev/tauten/issues/383): a sound snapshot of a pool) | a missing feature, in milestone `3.0 · 3` |
| promises about what is drawn (layout, colour, the screen shows the true state) | the reach study of the charter leaves these kinds of guarantee with the products or a kit above tauten |
