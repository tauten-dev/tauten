# 1 Facts

Map: [3.0](../3.0.md). Exact definitions: [wiki page 1](../../wiki/3.0/3.0-01-Facts.md).

**Defined as.** One reader, running as the compiler, writes for every compiled unit a set of relations keyed by the compiler's identities. A rule is a Datalog query over those relations. No rule reads a name.

## What 2.x has, and what failed

2.x has the right start: a driver on the compiler's MIR, `CrateId` from the compiler's stable crate id, `DefKey` from the definition-path hash, a fact file per crate at format version 5. The failures are all places where a second, textual way of recognising something stayed beside it:

| Fault | Cause |
|---|---|
| [#298](https://github.com/tauten-dev/tauten/issues/298): 3,080 of 3,125 cross-crate calls of one adopter unmatched | calls joined by printed path; a re-export prints another path |
| [#344](https://github.com/tauten-dev/tauten/issues/344), [#394](https://github.com/tauten-dev/tauten/issues/394) | dependency rule saw calls and field types only, and counted a use against the wrong crate |
| [#274](https://github.com/tauten-dev/tauten/issues/274), [#345](https://github.com/tauten-dev/tauten/issues/345), [#346](https://github.com/tauten-dev/tauten/issues/346), [#347](https://github.com/tauten-dev/tauten/issues/347) | panics recognised by source form (one kind of index expression; macros by name) |
| [#379](https://github.com/tauten-dev/tauten/issues/379) | "the tauten crate" recognised by its name |
| [#402](https://github.com/tauten-dev/tauten/issues/402), [#301](https://github.com/tauten-dev/tauten/issues/301) | what belongs to a function decided by a name prefix or its place in the file |
| [#395](https://github.com/tauten-dev/tauten/issues/395), [#319](https://github.com/tauten-dev/tauten/issues/319) | test targets and same-named library and binary not kept apart |
| [#299](https://github.com/tauten-dev/tauten/issues/299) | missing or stale facts did not fail the check |

The inventory of 2.x counted five ways of recognising a thing, four of them textual. 3.0 has one.

## Interface

Crates: `tauten-facts` (the schema; no dependency on the compiler, so every other crate can read facts) and `tauten-reader` (the only crate that links the compiler's internals).

```rust
// tauten-facts
pub struct Header { pub schema: u32, pub tree: Hash256, pub toolchain: String, pub target: String,
                    pub cfg: Vec<String>, pub overflow_checks: bool, pub nonce: [u8; 16] }
pub struct CrateId(pub u64);                          // the compiler's stable crate id
pub struct DefKey  { pub krate: CrateId, pub local: u64 }   // definition-path hash
pub struct TyKey(pub u128);                           // the compiler's stable type hash
pub struct InstKey { pub def: DefKey, pub args: Vec<TyKey> }
pub struct PkgId   { pub name: String, pub version: String, pub source: String, pub checksum: Hash256 }
pub struct UnitFacts { pub header: Header, pub pkg: PkgId, pub krate: CrateId,
                       pub counts: Vec<BodyCounts>,  /* one sorted Vec per relation of the wiki page */ }
pub fn read(bytes: &[u8]) -> Result<UnitFacts, FactError>;   // total: every malformed input is an Err
```

File: one `<unit-hash>.facts` per unit under `target/tauten/facts/`, rows sorted, encoded with an existing schema-driven binary format (no hand-written parser). The header is the first section and is checked before anything else is read.

Rules are written in Datalog through an existing in-process engine and compiled with tauten. A rule definition is a value of one type:

```rust
pub struct Rule { pub id: RuleId, pub query: Query, pub message: Template,
                  pub correction: Template, pub planted: &'static str, pub control: &'static str }
```

All six fields are required, so a rule without a correction, a planted violation or a clean control does not compile ([#302](https://github.com/tauten-dev/tauten/issues/302)).

## Tested against itself

- A corpus of small crates, one per relation and per lowering (each indexing form, each macro origin, re-exports three deep, a dependency renamed in the manifest, a crate named `tauten` that is not tauten, a library and a binary of one name, code in `tests/` and `benches/`), each with its expected rows.
- Determinism: two reads of the same tree give byte-equal files apart from the nonce.
- Planted faults in the reader's output: drop one row of each relation from a fact file; the count rule (F2, F3) must go red. Hand a rule a file with another nonce, another tree hash, a truncated file: error, never "no findings".
- Every rule's planted violation is red with that rule's id; its control is green.

## Cost

Tier a. Incremental per crate: Cargo reruns the reader exactly when it would rerun the compiler. Measured with the 2.x reader: 4.65 s for one adopter's workspace. The reader adds instance collection, which the compiler already does for code generation; the figure for 3.0 is to be measured on the three largest adopters.

## Limits

Only what was compiled is read; build scripts and procedural macros are not; bodiless functions are known through the catalog; the reader is pinned to one toolchain. Stated in full on the wiki page, 1.8.

## If the author does not use it

There is nothing to not use: the reader is the compiler for workspace crates. A build without it does not compile the tauten library ([part 10](10-nothing-is-opt-in.md)).
