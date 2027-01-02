<!-- converted -->
# 1 Facts

Map: [3.0](../3.0.md). Definitions and statements: [wiki page 1](../../wiki/3.0/3.0-01-Facts.md). This page says how they will be built, what it costs, and what is open.

**In short.** One reader, running as the compiler, writes for every compiled unit a set of tables keyed by the compiler's identities. A rule is a Datalog query over those tables. No rule reads a name.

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

Two crates. `tauten-facts` holds the schema and does not depend on the compiler, so every other crate can read facts. `tauten-reader` is the only crate that links the compiler's internals.

<!-- code sketch/iface/src/design/verdict.rs#Header -->

```rust
/// What one run is about.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Data)]
pub struct Header { pub schema: u32, pub tree: Hash256, pub build: Build, pub run: RunId }
```

<!-- end -->

<!-- code sketch/iface/src/design/verdict.rs#Build -->

```rust
/// The inputs of the build beside the tree. Two runs on one tree with one of these see one program.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Data)]
pub struct Build {
    pub toolchain: String,
    pub target: String,
    pub features: Vec<String>,
    pub cfg: Vec<String>,
    pub overflow_checks: bool,
    pub panic: Panic,
    pub profile: String,
    /// The variables that the compiler read, each with its value. `None`: it asked, and the variable was not set.
    pub env: Vec<(String, Option<String>)>,
}
```

<!-- end -->

<!-- code sketch/iface/src/lib.rs#page01::DefKey -->

```rust
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct DefKey { pub krate: CrateId, pub local: u64 }
```

<!-- end -->

<!-- code sketch/facts/src/lib.rs#InstKey -->

```rust
/// One instance of one definition. Two instances that differ in a constant only are two.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Data, Serialize, Deserialize)]
pub struct InstKey { pub def: String, pub args: Vec<Arg> }
```

<!-- end -->

<!-- code sketch/facts/src/lib.rs#Arg -->

```rust
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Data, Serialize, Deserialize)]
pub enum Arg {
    Type(String),
    /// The value of a constant argument, with its type.
    Const { ty: String, value: String },
}
```

<!-- end -->

<!-- code sketch/iface/src/lib.rs#page01::UnitFacts -->

```rust
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UnitFacts { pub header: Header, pub pkg: PkgId, pub krate: CrateId,
                       pub counts: Vec<BodyCounts>, /* one sorted Vec per relation of the wiki page */ }
```

<!-- end -->

<!-- code sketch/iface/src/lib.rs#page01::read -->

```rust
pub fn read(bytes: &[u8]) -> Result<UnitFacts, FactError> { todo!() }
```

<!-- end -->

`read` is total: every malformed input is an error. An instance holds its constant arguments, with their types, and the header holds the options of the build and each variable that the compiler read. The skeleton names a definition by its path, where the reader will have the key above.

Each unit has one file, `<unit-hash>.facts`, under `target/tauten/facts/`. Its rows are sorted and encoded with an existing binary format that is driven by a schema. Nobody writes a parser by hand. The header is the first section and is checked before anything else is read.

Rules are written in Datalog through an existing engine that runs in the process, and are compiled with tauten. A rule is a value of one type:

<!-- code sketch/iface/src/lib.rs#page01::Rule -->

```rust
pub struct Rule { pub id: RuleId, pub query: Query, pub message: Template,
                  pub correction: Template, pub planted: &'static str, pub control: &'static str }
```

<!-- end -->

All six fields are required. So a rule without a correction, a planted violation or a clean control does not compile ([#302](https://github.com/tauten-dev/tauten/issues/302)).

## How the reader is built

1. It asks for the compiled form before optimisation, in every crate. With optimisation on, bodies of the standard library stand inside the product's own, and the first measurement of the three example products counted them as the product's.
2. It walks from the roots of the unit. Roots are `main`, exported and public functions, the initializers of statics, and each generic public function as it is written.
3. The bodies of constants, statics and promoted values are nodes like functions.
4. Every walk over types and over instances has a limit on the size of what it opens. Beyond it the answer is `unknown`. The prototype opens arguments of up to 1000 parts. Without the limit, it does not end on two small programs of the corpus.
5. Which constructs, types, entries and items there are comes from the four tables in `spec/3.0/fragment/`. The schema, the rules and the corpus are generated from them, so there is no second list.
6. The names and values of all variables that the compiler reports as read go into the header.

A prototype of this reading is in `spec/3.0/attacks/probe/`. It answers questions about one crate, and writes no tables.

## The cone

The cone is a query: the closure of the eight cases from the roots of a claim. Each claim then has a table from every member to the hash of its content. It is a table and not a set of hashes: if two helpers exchange their bodies, the set stays the same.

## Tested against itself

- Small crates, one for each table and each way of lowering: each form of indexing, each origin of a macro, re-exports three deep, a dependency renamed in the manifest, a crate named `tauten` that is not tauten, a library and a binary of one name, code in `tests/` and `benches/`. Each has its expected rows.
- Two reads of the same tree give files that are equal byte for byte, apart from the nonce.
- Planted faults: one row of each table is dropped, and the rule that compares the counts must go red. A rule is handed a file with another nonce, another tree hash, or a file that was cut short: an error, and never "no findings".
- Every rule's planted violation is red with that rule's id, and its control is green.
- For the cone, a pair of programs for each of the eight cases: a change along the case changes the cone's table, and a change outside leaves it.

## Cost

Tier a. Cargo runs the reader again exactly when it would run the compiler again. Measured with the 2.x reader: 4.65 s for one adopter's workspace. The reader of 3.0 also collects instances, which the compiler does for code generation anyway. Its time is not measured.

## Open

| What | What would settle it |
|---|---|
| that the reader reports every case of the cone | the pairs of programs above |
| that the options of everything linked are equal | a rule over the headers of all units of one build |
| the time of the reader | a run on the three largest adopters |

## Limits

Only what was compiled is read. Build scripts and procedural macros are not. The reader is pinned to one toolchain. The full list is on the wiki page, 1.8.

## If the author does not use it

There is nothing to not use. The reader is the compiler for the crates of the workspace, and a build without it does not compile the tauten library ([part 10](10-nothing-is-opt-in.md)).
