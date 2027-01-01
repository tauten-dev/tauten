---
rfc: "2027-01-01-structural-item-identity"
title: "Structural item identity and unresolved references as errors"
status: draft
implementation: in-progress
authors:
  - claude
created: 2027-01-01
updated: 2027-01-01
issue: "https://github.com/tauten-dev/tauten/issues/298"
milestone: "Bedrock: a green result means something"
supersedes: []
superseded_by: []
blocked_on:
  - "Owner acceptance of draft RFC"
---

# RFC: Structural item identity and unresolved references as errors

## Summary

Facts identify every definition and every reference by rustc's `DefPathHash`
instead of a printed path, and the analyzer joins on it. A reference into a
workspace crate whose definition is not in the facts is an error, `TAU-I001`.
The facts format becomes version 4. Printed paths stay beside the keys for
messages, configuration patterns, lock files and the effect catalog.

Policy for crates outside the workspace does not change (#276).

## Motivation

rustc prints a re-exported item as `store::write_report` at a use and as
`store::inner::write_report` at its definition. The analyzer looked the first
string up in a map keyed by the second, found nothing, and added no edge. A pure
component could call a re-exported function that writes files and pass.

`crates/tauten-driver/tests/cross_crate_identity.rs` plants one violation per
affected rule through a re-export. On `main` at `53a4949` `check` exits 0 with no
findings. With this change it exits 1 with exactly `TAU-A008`, `TAU-E001`,
`TAU-M002`, `TAU-P001`, `TAU-P002` and `TAU-R006`, and nothing on the clean
controls beside them.

References between workspace crates, on fresh facts of two adopters:

| Adopter | Call edges | Unresolved before | After | Type references before | Unresolved | After | Unresolved |
|---|---:|---:|---:|---:|---:|---:|---:|
| collet | 3,132 | 3,087 | 0 | 1,125 | 1,109 | 1,125 | 0 |
| tympan | 4,884 | 1,244 | 15 | 8,817 | 1,981 | 8,770 | 0 |

The 15 are calls to trait methods without a default, which have no body. The
count of type references differs because the crate is now the defining crate, not
the first segment of the printed path.

## Behaviour

```text
error[TAU-I001]: crate `app` refers to `store::checksum` of workspace crate `store`, whose definition cannot be resolved
```

- `check` lists `TAU-I001` with the other diagnostics and exits 1. Every other
  subcommand that analyses facts prints it to stderr, reports and records
  nothing, and exits 1: a lock or ratchet written from an incomplete graph would
  hide the gap.
- Facts of another format version are refused, with the remedy in the message.
- `check` can report violations that were always there. In collet: none. In
  tympan: 16 `TAU-M002`, and no new effect in any item (see Evidence).
- A persisted type's lock changes if it reaches a workspace type through a
  re-export, because that type is now followed (`TAU-P001` until re-recorded).
  Neither adopter's lock changed.
- A type is a tauten capability because tauten defines it, not because its name
  ends in `ReadDir`. Same-named types of a project are no longer charged, and
  tauten's own are recognised through any re-export.

## Proof obligations

- **Kernel:** none changes. `propagate`, `violations` and `dep_allowed` receive a
  more complete graph; the extraction is untouched.
- **Theorems and mutants:** none new.
- **Tested and unproved:** the driver's keys and the analyzer's joins, as listed
  under Evidence. `proofs/TRUST.md` names the assumption that `DefPathHash` does
  not collide, and what is not followed.

## Design

**Key.** `DefKey` is `tcx.def_path_hash(def_id)`: the `StableCrateId` and a hash
of the definition path. rustc itself uses it to find a definition across crates
and compiler sessions. Definitions, callees, types inside types, parents of
closures and traits all carry one.

**What must resolve.** The driver records whether a callee has a body, and
whether a reference inside a type is an ADT, a closure or a trait. Callees with a
body and closures must be items; ADTs must be ADT definitions. Constructors,
foreign functions, intrinsics, trait methods without a default, and traits have no
entry in the facts and need none. A crate belongs to the workspace if it has facts
or `cargo metadata --no-deps` lists it.

**Two compilations of one crate.** Cargo compiles a member twice when a proc macro
or build script also depends on it. Each compilation has its own `StableCrateId`,
and a dependent refers to exactly one. The driver therefore also keeps each
compilation under `facts/variants/`, and loading adds those that loaded code refers
to. Rules report on the last compilation of each unit, as before; variants supply
definitions, and effect violations that only they contain.

**Capabilities.** A definition of the `tauten` crate reached through another
crate's re-export is printed rooted at `tauten`, so the catalog lists each
capability once. The suffix tests are deleted from the effect catalog, the minter
list and the driver. Suffix tests remain for lock guards, `JoinHandle`,
`fs::File`, and for test doubles such as `::MockClock::`: those name types of
external crates or of the project itself, which have no single definition to
compare with.

## Compatibility and reversibility

Older facts are refused, never mixed; delete the tauten target directory after
upgrading. Configuration, locks and ratchets keep their formats. Reverting needs
only another re-extraction.

## Alternatives

- **Crate name plus definition path.** Readable, but a library and a binary of one
  name, or two compilations of one crate, would share keys, and a type and a
  function of one name in one module print alike.
- **Resolve re-exports in the analyzer.** It would rebuild rustc's name resolution
  from incomplete data.
- **Match by unique name when the path fails.** A guess, silent when wrong.
- **One fact file per crate, falling back to the path when the compilation
  differs.** A compilation without a feature could stand in for one with it, and
  hide the effect.
- **Make `TAU-I001` a warning.** It would leave the verdict green on a graph known
  to be incomplete.

## Evidence and tests

`cross_crate_identity.rs`, all through the command line on real crates:

- each affected rule through a re-export, with clean controls;
- each kind of item with a body: function, inherent method, trait impl, default
  method, generic, `async fn`, returned closure, macro-generated function;
- capabilities through a re-export, and a project type with a capability's name;
- a crate compiled for host and target;
- `TAU-I001` for a definition missing from facts, facts of another compilation, and
  no facts; and that nothing is recorded;
- facts of format 3 refused.

**Findings in tympan.** All 16 use an item through a re-export whose defining
crate the component does not list. Eight are in `tympan-source` and `tympan-text`,
which use `Rect`, `Point` and `fit` of `tympan-kernel` through `tympan-model`.
Eight are in the command line's `args` and `human` modules, which use `Scale`,
`Code` and the report types of `tympan-model` through `tympan-engine`. All are
true of the written policy. Whether the policy or the code should change is the
project's decision.

**Merged items.** Beyond the audit's finding, distinct items that printed the same
path were merged into one node of the effect graph: 159 in collet and 97 in tympan,
the growth in node count (7,023 to 7,182 and 13,631 to 13,728). Each now has its own.

**Known gap.** Effects do not flow through a callee that the caller's caller
chooses: a trait method called on a type parameter or a trait object, or a function
passed by name. Identity does not help, because at the call the callee is the
bodiless trait method. `gap_callees_bound_by_the_callers_caller_are_not_followed`
pins it.

## Rollout

1. Merge after acceptance; no release is tied to it.
2. The changelog of the next release names `TAU-I001`, format 4 and the remedy.
3. Adopters triage what appears when they upgrade (question 8 in
   [#310](https://github.com/tauten-dev/tauten/issues/310)).

## Unresolved questions

### Owner: does use through a re-export count as depending on the defining crate?

The code on this branch implements the strict reading: yes, `TAU-M002` counts the
use against the crate that defines the item.

#### Recommendation (not a decision; the owner decides)

Effects, protocol obligations and persistence always follow the definition,
whatever path names it. That is the soundness fix and is not in question.

For the dependency policy (`TAU-M002`) the project lead recommends the opposite
default from the one implemented: a use through a public re-export counts as a
dependency on the crate that re-exports it, which is the crate the source names and
the one Cargo sees. A configuration switch makes it count against the defining
crate, for workspaces that want the strict reading.

- A `pub use` is the re-exporting crate's statement that the item is part of its
  interface. It is how a layered workspace grants access on purpose.
- No adopter receives these findings today, because the join for re-exported items
  never worked. The strict default would add findings on upgrade that nobody chose:
  16 in tympan.

The strongest evidence against: the strict reading shows real coupling to the
defining crate's types that the lenient one hides, and `TAU-M002` already took the
strict reading wherever the join did work.

If the owner takes the recommendation:

- **Switch:** `strict_reexports` under `[modules]`, default `false`; `true` keeps
  what this branch does. The name is a proposal.
- **Facts:** the driver must also record which crate the source names. The printed
  path cannot stand in for it: rustc may print a different re-export.
- **Fixture:** the planted `TAU-M002` keeps its expectation, because `store` both
  defines and re-exports the type. A third crate that re-exports an item of another
  is needed: no `TAU-M002` by default, one with the switch on.
- **Adopters:** tympan's 16 findings should disappear by default; re-measure.

### Other questions

- **Owner:** does a new error that can turn a green project red need a major
  version (question 4 in #310)?

## Decision log

- 2027-01-01: drafted with the implementation and its measurements.
- 2027-01-01: recorded the project lead's recommendation on re-exports, which differs
  from the implementation. Undecided.
