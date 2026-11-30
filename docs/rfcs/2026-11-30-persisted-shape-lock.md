---
rfc: "2026-11-30-persisted-shape-lock"
title: "A lock on the shape of persisted types, with recorded dispositions"
status: accepted
implementation: complete
authors:
  - fable
created: 2026-11-30
updated: 2026-11-30
issue: https://github.com/tauten-dev/tauten/issues/113
milestone: "0.4.0"
supersedes: []
superseded_by: []
blocked_on: []
---

# RFC: A lock on the shape of persisted types, with recorded dispositions

Covers [#113](https://github.com/tauten-dev/tauten/issues/113) in milestone
0.4.0. It is the lock half of
[#25](https://github.com/tauten-dev/tauten/issues/25), which keeps the
derive and the generated decoder behind its own trigger.

## Summary

A project declares which Rust items are written to a store that outlives one
run. tauten fingerprints each declared item as written and commits the
fingerprints in a lock file. When a declared shape no longer matches its
lock entry, `cargo tauten check` reports one finding, `TAU-R005`, until the
change is recorded with a **disposition**: what happens to the bytes already
written.

The two decisions are functions that are already proved. "The lock is
current" is `binding::fresh`. "The lock may be rewritten" is
`registry::conserves`, with a disposition as the amendment. No decision is
added to the shell and no kernel function is new.

What this is not: it does not find persisted types, it does not decode
anything, and it does not check that a disposition is true. A project that
declares nothing sees no change.

## Motivation

One adopter shipped a release that refused every store written by the
release before it. A persisted record had gained a defaulted field that is
recomputed at run time. Old bytes still decoded, every test of the new code
passed, and an equality-based admission check then failed for all existing
data. The retro asks for the general form upstream
([gripsack#419](https://github.com/gripsack-dev/gripsack/issues/419),
item 3).

The defect is not specific to that project or to its codec. A persisted
shape is an input that old data was written under, and nothing asks, at the
moment the shape changes, what becomes of that data. tauten already asks the
same question of proof records, generated files and the agent profile: the
Binding primitive of the
[roadmap RFC](2026-11-19-roadmap-five-primitives.md) lists "persisted
evidence" among what it absorbs.

An issue alone is not enough because this adds a rule, a file format and a
verb.

## Proof obligations

No new kernel function. Every decision is an existing proved function given
new inputs; the theorems and mutants are the ones in the record today.

| Decision | Kernel function | Existing theorems | Existing mutants |
|---|---|---|---|
| A declared entry still has the shape that was locked: same input keys, same bytes | `binding::fresh(locked, current)` | `fresh_iff`, `changed_never_fresh`, `missing_key_never_fresh`, `extra_key_never_fresh` | `changed-accepted`, `missing-key-accepted`, `extra-key-accepted` |
| The set of locked entries is the set of declared ones (an entry declared and not locked, or locked and no longer declared, is not current) | `binding::fresh` over one binding per entry | the same | the same |
| The lock may be rewritten: every entry that changed or disappeared is named by a disposition | `registry::conserves(old, new, amended)` | `conserves_iff`, `amendment_is_explicit` | `removal-accepted`, `amendment-not-required` |
| A disposition names a change that happened: the old entry is not kept | `registry::kept(new, id, 0)` must be `false` | `kept_spec` | `removal-accepted` |
| The lock's last recorded shape is the shape it holds (a hand-replaced fingerprint is inconsistent) | `binding::same_bytes` | `same_bytes_spec` | `last-byte-ignored`, `length-ignored` |
| A declared item tauten could not read is never clean | `rule::clean(Input::Unparsed, _)` | `unparsed_not_clean` | `unparsed-input-is-clean` |
| The lock file's format version is read | `version::admit` | `version_admit_spec`, `never_admits_newer` | `newer-admitted`, `absent-admitted` |

- **Rule table:** `TAU-R005` is a row, covered by the `Table` and `Rule`
  theorems, with a reject fixture and an accept fixture.
- **Tested and unproved:**
  - The scanner that turns a declared item into a fingerprint (`syn`). One
    fixture per input class: an edit that must move the fingerprint (a
    field added, removed, reordered or retyped; a variant added; a `serde`
    attribute changed; a codec version changed) and one that must not (a
    doc comment, formatting, an undeclared neighbour, a function body in
    the same file). It joins the scanner mutation gate.
  - The reader of `Cargo.lock` for codec versions.
  - The writer of the lock.
- **Named condition** (`proofs/TRUST.md`), `SHAPE.source-determines-bytes`:
  the bytes a declared type is written as are a function of the declared
  items as written and of the listed codec packages at their locked
  versions. The scanner section below lists what breaks it.
- **Reviewed, not checked:** a disposition. It is a dated statement by
  whoever recorded it, visible in the lock's diff.

## Behaviour

### Declaration

In the root manifest, beside the generated-file entries:

```toml
[[workspace.metadata.tauten.persisted]]
name  = "package-receipt"
items = [
  "crates/store/src/receipt.rs::PackageReceipt",
  "crates/store/src/receipt.rs::Producer",
]
codec = ["serde", "serde_json"]

[[workspace.metadata.tauten.persisted]]
name  = "journal"
items = ["crates/store/src/wire.rs"]     # a whole file: every item in it
codec = ["postcard"]
```

### The lock

`tauten-persisted.lock` at the workspace root, written only by the CLI:

```json
{
  "version": 1,
  "generated_by": "cargo tauten persisted",
  "entries": [ {
    "name": "package-receipt",
    "inputs": {
      "item:crates/store/src/receipt.rs::PackageReceipt": "9c1f0a…",
      "item:crates/store/src/receipt.rs::Producer": "77e2b4…",
      "codec:serde": "1.0.219",
      "codec:serde_json": "1.0.140"
    },
    "history": [
      { "disposition": "initial", "to": "51d0…" },
      { "disposition": "migrated", "to": "e04a…",
        "moved": ["item:crates/store/src/receipt.rs::PackageReceipt"],
        "reason": "0.59 reads 0.58 receipts through upgrade_v3",
        "evidence": ["crates/store/tests/corpus.rs"] }
    ]
  } ]
}
```

### Check

Illustrative output:

```console
$ cargo tauten check
error[TAU-R005]: persisted shape `package-receipt` changed since it was locked
  = first moved input: item:crates/store/src/receipt.rs::PackageReceipt
  = fix: decide what happens to stored bytes, then record it:
         cargo tauten persisted --accept package-receipt --disposition <identical|rewritten|migrated> --reason "..."
```

- One finding per entry that is not current. An entry that is declared and
  not locked, a lock entry that is no longer declared, a declared item that
  is missing or ambiguous, and a file `syn` cannot parse are each reported
  under the same rule with their own text. None is ever clean.
- JSON: `{"id":"TAU-R005","entry":"…","moved":"…"}` on the usual line.
- Levels: `deny` in every tier. Scope `workspace`, so under `--package` it
  is listed as not run.
- No `persisted` entries and no lock: no finding.

### The verb

```console
$ cargo tauten persisted                       # status, read-only; exit 1 if not current
$ cargo tauten persisted --record              # lock entries that are new; refuses if any entry changed
$ cargo tauten persisted --accept package-receipt --disposition migrated \
      --reason "0.59 reads 0.58 receipts through upgrade_v3" --evidence crates/store/tests/corpus.rs
$ cargo tauten persisted --accept old-index --disposition retired --reason "removed in 0.60; stores are rebuilt"
```

Dispositions, a closed set:

| Disposition | It says |
|---|---|
| `identical` | The shape text changed and the bytes did not: old data is read and written exactly as before |
| `rewritten` | Stores are rewritten by the new version before they are read; old bytes are never decoded with the new shape |
| `migrated` | The new version reads old bytes through a migration |
| `retired` | The type is no longer persisted (only for an entry that was removed) |

- `--accept` is refused, and writes nothing, for an entry that did not
  change: a disposition cannot be recorded in advance.
- `--record` is refused while any locked entry has changed or disappeared
  without a disposition, and lists them.
- A disposition needs a non-empty reason. `evidence` is optional text.

What an existing project can notice: nothing until it declares an entry.
Then one new file, one new rule and one new verb.

## Design

**The shape of an item.** The scanner parses the file and finds the item by
name at module level (`mod_a::Item` for an inline module). The fingerprint
covers, in a canonical token form: the item's attributes except doc
comments (so every `serde`, `repr`, `derive` and `cfg` attribute), its
generics, and each field or variant in order with its attributes, name and
type as written. Visibility, doc comments and formatting are left out. A
path without `::` names a whole file: every item in it, in the same form,
which is the way to lock hand-written codec implementations together with
the types they encode. Fingerprints are FNV-1a 64, change detection only,
as for every other input.

**Codec versions.** Each name under `codec` binds the version that
`Cargo.lock` holds for that package. A package that is absent, or present
in two versions, makes the entry not current and says why.

**What the scanner does not see** (the rule's `dominion`, repeated in
RULES.md and TRUST.md):

- the definition of a type a field mentions, unless that type is itself
  declared;
- an item or a field that a macro generates (an item the scanner cannot
  find is a finding, never clean);
- a hand-written `Serialize` or `Deserialize` implementation, unless its
  file is declared as a whole;
- which `cfg` branches are active;
- anything outside the declared list. Nothing forces a project to declare
  all of its persisted types.

**Check time.** `check` reads the declarations, computes the current inputs
and calls `binding::fresh` once over the entries and once per entry, then
`same_bytes` between each entry's inputs and the `to` of its last history
element. It needs no build and no tool.

**Record time.** `--record` and `--accept` compute the new entries and call
`registry::conserves(old, new, amended)`, where an entry's identifier is
the interned pair of its name and its inputs, and `amended` holds the old
entries the command line gives a disposition for. `registry::kept` refuses
a disposition for an entry that is unchanged. The file is written in one
step through a temporary file and a rename.

**Trust in the lock.** Conservation is relative to the committed lock, as
`TAU-R001` is to the baseline and `TAU-R002` to `claims.json`: whoever
reviews a commit that rewrites it is trusted to see a disposition in its
diff. The history chain makes a silent rewrite inconsistent: replacing an
entry's inputs by hand without adding a history element fails the
`same_bytes` check.

## Compatibility and reversibility

Additive. A project without declarations is untouched. The lock has its own
format version, admitted by `version::admit`; a newer lock is refused by
name. Reverting removes one rule and one verb; a committed lock is then an
inert file.

## Alternatives

- **Do nothing; each project writes a corpus test.** A corpus test over
  bytes from released versions is the check that actually decodes, and it
  stays necessary. It runs after the change. The lock asks the question at
  the change, and costs a project one manifest entry.
- **A derive whose trait bounds make the compiler decide which types a
  shape reaches** (the macro of #25). It closes the scanner's largest blind
  spot. It also makes every persisted type depend on a tauten crate, which
  the adopter that asked does not do today. It stays #25, with a sharper
  trigger: a lock in use where an undeclared field type changed and was
  missed.
- **Use the generated-file stage.** A command that prints a schema and a
  byte comparison already exist (`cargo tauten generated`). That detects
  "not regenerated", which a single commit fixes by regenerating. It has no
  place for a disposition, which is the point of the request.
- **Compare with the previous commit in Git.** It would catch a hand edit
  of the lock. It makes the verdict depend on history, not on the tree, so
  the same commit could pass or fail depending on what it is compared with.
- **Have the kernel decide which disposition fits which change.** tauten
  cannot know whether bytes are identical or a migration exists. A table of
  allowed pairs would look like a guarantee and be a formality. Recorded in
  [#30](https://github.com/tauten-dev/tauten/issues/30).
- **Find persisted types automatically** (anything that derives
  `Serialize`). A heuristic with false positives on every wire type; a
  heuristic never blocks, so it would be advice. Recorded in #30.

## Evidence and tests

- Scanner fixtures per input class, as listed under proof obligations.
- `tests/persisted.rs`: an edit without a disposition is `TAU-R005` naming
  the entry and the first moved input; `--accept` clears it and appends
  history; `--accept` on an unchanged entry is refused; `--record` with a
  changed entry is refused and writes nothing; a hand-replaced fingerprint
  is a finding; a removed declaration needs `retired`; an unparsable file
  is a finding.
- A reject fixture and an accept fixture in `fixtures/`.
- On a disposable copy of the adopter that asked, at the commit before its
  regression: the receipt types declared and locked, then the regressing
  change applied. Expected: `TAU-R005` on that entry. Recorded on #113 with
  the count of declared items, or the reason the scanner did not see the
  change.
- Quality, unit, the scanner mutation gate and the full proofs gate (no new
  claim).

## Rollout

All in 0.4.0, last in the milestone; it may carry to the next release
without holding the tag.

1. The scanner and its fixtures; `cargo tauten persisted` (status only).
2. The lock, `--record` and `--accept`, decided by the existing kernel
   functions.
3. `TAU-R005` in `check`, RULES.md, TRUST.md, the agent profile ("decide
   what happens to stored bytes before recording a disposition") and the
   guide.
4. The adopter trial above, as evidence; it never gates a tauten release.

## Unresolved questions

1. **Owner:** where does the lock live? Default: `tauten-persisted.lock`
   at the workspace root, beside `tauten-baseline.json`, with the
   declarations in the root manifest. One file per workspace keeps the
   review in one diff.
2. **Owner:** must a disposition carry evidence? Default: a reason is
   required, evidence is optional. tauten cannot judge the evidence, and a
   required field would be filled by reflex.
3. **Owner:** should a declared item whose fields mention a type that is
   defined in the same file and not declared be reported? Default: no. A
   scanner cannot resolve names, so it would be a heuristic; the whole-file
   form is the complete alternative, and #25's derive is the
   compiler-decided one.
4. **Owner:** `TAU-R005` at `deny` from its first release? Default: yes.
   The rule exists only for a project that declared an entry, and a warning
   is what the motivating regression would have scrolled past.
5. **Owner:** the name of the second disposition. Default: `rewritten`. It
   is the general word for what the request calls "republished".

## Decision log

- 2026-11-30: drafted from gripsack#419 item 3 and the 2026-11-28 note on #25; filed as #113.
- 2026-11-30: accepted by the owner, who delegated the open questions to the defaults stated below: (1) one lock at the workspace root; (2) a reason is required, evidence is optional; (3) no finding for an undeclared neighbour type; (4) `deny` from the first release; (5) the disposition is named `rewritten`.
- 2026-11-30: implemented steps 1 to 3 of the rollout (scanner and status verb; lock, `--record`, `--accept`; `TAU-R005` in `check`, RULES.md, TRUST.md, agent profile, guide). `implementation: partial` only because step 4, the adopter trial, is evidence that never gates a release and is not done. Choices the text left open: (a) a `retired` entry is removed from `entries` and appended to a top-level `retired` list (name, last digest, reason, evidence) so the lock keeps a record of it; (b) the history step's `to` and the fingerprints are 16-digit hex FNV-1a 64, and `to` is the digest of the entry's sorted `key NUL value` lines; (c) the JSON line is the ordinary diagnostic, with the entry name in `message` and the lock file as `file` (no extra `entry`/`moved` fields); (d) a lock entry whose history disagrees with its inputs refuses `--record` and `--accept` as well as being a finding; (e) the scanner resolves item names for struct, enum, union, type, trait, fn, const, static and inline `mod` (nested by `mod::Item`), and an item found more than once (for example under two `cfg` branches) is ambiguous, a finding; (f) a path that is absolute or contains `..` is a finding; (g) with `--package`, the rule is not run (workspace scope). No new kernel function was needed. The fixtures are `fixtures/persisted` (accept) and `fixtures/rej-persisted` (reject); codec versions are covered by unit tests, since a fixture with a registry dependency would need a build.
- 2026-11-30: step 4, the adopter trial. A disposable copy of Gripsack at `0ecafe30~1`, the commit before the 0.59 receipt regression. Two entries: `PackageReceipt` alone (1 item), and `PackageReceipt`, `CondaRuntimeReceipt` and `SystemRuntime` (3 items, the types its fields reach), both with codec `serde`, `serde_json`. After the regressing commit `0ecafe30` (`SystemRuntime` gains `#[serde(default)] required_by`), the 3-item entry is `changed`, first moved input `item:crates/gripsack-exec/src/workspace/conda/validate.rs::SystemRuntime`; `check --structure-only` reports one TAU-R005 error, `--record` is refused, and `--accept --disposition migrated` clears it. The 1-item entry stays current: the field type's definition is not seen unless declared, the documented blind spot. The trial also showed that workspace-scope findings were rendered as `(untiered crate ``)`; they now print `(workspace)`. Implementation complete.
