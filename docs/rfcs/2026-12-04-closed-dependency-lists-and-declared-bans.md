---
rfc: "2026-12-04-closed-dependency-lists-and-declared-bans"
title: "A closed dependency list for any crate, project-declared API bans, and ureq in the network list"
status: accepted
implementation: complete
authors:
  - fable
created: 2026-12-04
updated: 2026-12-04
issue: https://github.com/tauten-dev/tauten/issues/115
milestone: "0.7.0"
supersedes: []
superseded_by: []
blocked_on:
  - "owner: accept or reject each part; questions 1 to 5 below"
---

# RFC: A closed dependency list for any crate, project-declared API bans, and ureq in the network list

Covers [#115](https://github.com/tauten-dev/tauten/issues/115) and
[#114](https://github.com/tauten-dev/tauten/issues/114) in milestone 0.7.0,
and records why [#116](https://github.com/tauten-dev/tauten/issues/116) is
not proposed. Each part can be accepted or rejected on its own.

## Summary

1. **Part A, closed dependency lists (#115).** `TAU-T003` stops being a
   kernel-only rule. Any crate may declare the complete list of third-party
   packages it may depend on (`[package.metadata.tauten] allowed-deps`); a
   normal or build dependency outside the list is a finding. A kernel crate
   always has a list, as today. A crate outside the kernel that declares
   nothing is not checked, as today. The decision is the proved
   `layout::t003`, widened; a list tauten could not read is a finding.
2. **Part B, `ureq` (#114, second half).** The entry points of `ureq` join
   the built-in network list next to `reqwest`.
3. **Part C, project-declared bans (#114, first half).** A workspace may add
   API paths to the ban list of the `kernel` and `core` tiers
   (`[[workspace.metadata.tauten.ban]]`), reported as `TAU-A000` with the
   project's reason. A declaration can only add. Clippy decides each site by
   resolved path, as for the built-in list; a declared path that does not
   resolve in a crate that can see its crate is a finding, never a silent
   no-op.

Not proposed: confining ambient authority to declared modules of an edge
crate (#116). See [Alternatives](#alternatives).

Nothing changes for a workspace that declares neither key, except Part B
(new findings for a `kernel` or `core` crate that calls `ureq`) and two
tightenings of `TAU-T003` listed under
[Compatibility](#compatibility-and-reversibility).

## Motivation

Gripsack 0.7 makes `cargo tauten check` a required step with no baseline in
its new crates
([gripsack#496](https://github.com/gripsack-dev/gripsack/pull/496),
`docs/spec/architecture.md`, decision D-0012). Its enforcement table names
what tauten 0.6.0 does not decide and a script
(`scripts/check_architecture.py`) decides instead: the closed third-party
list of every crate, and archive calls that write to an ambient path.

- **Closed lists.** `TAU-T003` already decides this for one tier:
  `layout::t003` returns `false` for `Core` and `Edge`
  (`crates/tauten-check-kernel/src/layout.rs:40-45`). The reader, the
  dependency partition and the reject fixture exist
  (`crates/cargo-tauten/src/workspace.rs:95-118`,
  `crates/tauten-check/src/structure.rs:412-444`,
  `fixtures/cases/rej-kernel-dep`). What is missing is the opt-in for the
  other tiers. Writfold carries the same kind of list by hand
  (`crates/writfold-xtask/src/graph.rs`, see [LAYERS.md](../archive/LAYERS.md)).
  [LAYERS.md](../archive/LAYERS.md) records edge lists **between workspace crates**
  as a no-fit; this is about third-party packages of one crate and does not
  reopen that.
- **`ureq`.** The built-in network list names `reqwest` and not the other
  common blocking client (`crates/tauten-check/rules.toml`, the group
  "ambient network or standard streams"). That is a gap in the profile for
  every project, not a Gripsack matter.
- **Project bans.** `TAU-A001` says what it does not see: "APIs not on the
  tier's ban list (clippy.toml), including dependency functions that wrap a
  banned one". A `core` crate that may depend on `tar` can call
  `tar::Archive::unpack(dest)`, which writes under an ambient path, and
  tauten reports nothing. The crate is general (any archive, database or
  temp-file crate has such calls); the list of paths is the project's.

What a closed list already buys without Part C: a crate whose list does not
contain `ureq` or `tempfile` cannot call them, whatever their API is, and
that is decided by the proved kernel over a manifest. Part C is needed only
for a dependency the crate **may** use but not in full (`tar`, `zip`). For
Gripsack that is five paths. Part A is therefore the stronger and cheaper
part and comes first.

## Proof obligations

### Part A

- **Kernel** (`crates/tauten-check-kernel/src/layout.rs`):

  ```rust
  /// What a crate's manifest says about its closed dependency list.
  pub enum DepList {
      /// No list.
      Absent,
      /// A list of package names; its contents are passed beside it.
      Declared,
      /// A list is present but was not understood.
      Unparsed,
  }

  /// TAU-T003 for one third-party dependency `dep` of a crate of tier
  /// `tier`; `allowed` is the declared list (empty unless `Declared`).
  pub fn t003(tier: Tier, list: DepList, dep: usize, allowed: &[usize]) -> bool;

  /// TAU-T003 for the declaration itself, so that an unread list is a
  /// finding even for a crate with no dependency.
  pub const fn t003_declared(list: DepList) -> bool;
  ```

  `t003`: `Unparsed` is a finding; `Declared` is a finding exactly when
  `dep` is not in `allowed`; `Absent` is a finding in the kernel tier and
  not otherwise. `t003_declared`: a finding exactly for `Unparsed`.
- **Theorems** (`proofs/Tauten/Layout.lean`):
  - `t003_iff` (restated): the result is `true` exactly when the list is
    `Unparsed`, or `Declared` with `dep ∉ allowed`, or `Absent` in the
    kernel tier. Never fails.
  - `declared_list_closed_in_every_tier`: with `Declared`, the result is
    `dep ∉ allowed` whatever the tier. The new guarantee.
  - `absent_list_open_outside_kernel`: with `Absent`, `Core` and `Edge`
    give `false`. Every crate that declares nothing behaves as in 0.6.0.
  - `kernel_absent_is_empty_list`: for the kernel tier, `Absent` gives the
    same result as `Declared` with an empty list.
  - `unparsed_list_never_clean`: `Unparsed` gives `true` from both
    functions, for every tier and dependency.
  - `t003_declared_iff`.
- **Mutants** (`proofs/mutants.py`), with the theorems each must break. The
  sets are predictions; the measured sets go in the decision log.
  - `allowlist-inverted` (existing): `t003_iff`,
    `declared_list_closed_in_every_tier`.
  - `declared-list-ignored-outside-kernel` (`Declared` in `Core` and `Edge`
    returns `false`): `t003_iff`, `declared_list_closed_in_every_tier`.
  - `absent-kernel-open`: `t003_iff`, `kernel_absent_is_empty_list`.
  - `absent-closed-everywhere`: `t003_iff`,
    `absent_list_open_outside_kernel`.
  - `unparsed-list-is-absent`: `t003_iff`, `unparsed_list_never_clean`.
  - `unparsed-declaration-clean` (`t003_declared` returns `false`):
    `t003_declared_iff`, `unparsed_list_never_clean`.
- **Rule table:** `TAU-T003` stays one row, scope `crate`, so under
  `--package` it runs for the selected crates (`rule::ran`) and the `Table`
  and `Rule` theorems cover it unchanged.
- **Tested and unproved:** the manifest reader that turns
  `cargo metadata` and the two keys into `DepList`, the interned names and
  the dependency list (which dependency is third-party, which section it
  came from, its real package name). Unit tests per case under
  [Evidence and tests](#evidence-and-tests); `workspace.rs` is already in
  the scanner mutation gate.

### Parts B and C

None in the kernel: no decision logic changes.

- Whether a call site is a finding is decided by Clippy over resolved paths
  (`clippy::disallowed_methods`, `disallowed_types`, `disallowed_macros`),
  as for every built-in ban. Its severity is the existing proved
  `rule::finding_severity` for `TAU-A000`, whether it is kept is
  `compiler::kept`, and the exit verdict is `compiler::passes`.
- A declaration that cannot be read stops the run (exit 2, "tauten could
  not run"), as a malformed `[[workspace.metadata.tauten.persisted]]` does
  (`crates/cargo-tauten/src/persisted.rs:60-71`). It is not a finding, so no
  finding logic is added.
- **Tested and unproved:** the reader of the declarations; merging them
  into the generated `clippy.toml` per tier; the build-directory key; the
  mapping of a Clippy configuration warning to `TAU-A000` (below); the
  `why` text and the JSON marker. The mapping is the same kind of code as
  `rule_for` (`crates/tauten-check/src/diag.rs:266-277`) and is covered by
  the golden compiler record (`crates/cargo-tauten/tests/golden/`).

## Behaviour

### Part A: `allowed-deps`

```toml
# crates/gripsack-manifest/Cargo.toml
[package.metadata.tauten]
tier = "core"
layer = "model"
allowed-deps = ["toml", "sha2"]

[dependencies]
gripsack-kernel = { workspace = true }   # a workspace member: not counted
toml = "0.9"
sha2 = "0.11"
serde_json = "1"
```

```console
$ cargo tauten check --structure-only
error[TAU-T003]: core crate `gripsack-manifest` depends on `serde_json` ([dependencies]), which is not in its allowed-deps
  = fix: Remove the dependency, move the code to a crate that may use it, or add it to `[package.metadata.tauten] allowed-deps` in a reviewed change.
```

- **Which dependencies.** Normal and build dependencies, including
  target-specific tables, by the package's real name (a renamed dependency
  `json = { package = "serde_json" }` is reported as `serde_json`). The
  message names the section. Dev-dependencies are not counted.
- **Which are third-party.** Every dependency that is not a member of the
  workspace. A member is recognised by its path, not by its name, so a
  registry package that shares a member's name is third-party. Path and Git
  dependencies outside the workspace are third-party and are listed by
  name.
- **The key.** `allowed-deps` in any tier. In a kernel crate `kernel-deps`
  remains accepted as the same list. An empty list means no third-party
  dependency. An absent key means no rule outside the kernel, and an empty
  list in the kernel.
- **Never silently clean.** These are `Unparsed`, reported once per crate as
  `TAU-T003` at the manifest: a value that is not a list of strings; both
  keys in one manifest; `kernel-deps` in a crate that is not `kernel`.
- **Does not see** (the rule's `dominion`): dev-dependencies; transitive
  dependencies; the version, source and features of a listed name (a Git
  fork named `toml` passes; `cargo deny` decides sources); crates outside
  the kernel that declare no list.
- It is a manifest rule: it runs under `--structure-only`.
- The rule's title becomes "Declared dependency lists are closed" and its
  levels `deny` in all three tiers. The ID does not change.

### Part B: `ureq`

Added to the group "ambient network or standard streams", `kernel` and
`core`, kind `method`, `allow-invalid = true` like every built-in path:

- 2.x (checked against `ureq` 2.12.1, `src/lib.rs:492-591`,
  `src/agent.rs:136,252`): `ureq::get`, `ureq::head`, `ureq::patch`,
  `ureq::post`, `ureq::put`, `ureq::delete`, `ureq::request`,
  `ureq::request_url`, `ureq::agent`, `ureq::builder`, `ureq::Agent::new`,
  `ureq::AgentBuilder::new`.
- 3.x (to be checked against the 3.x source when implemented; a path that
  does not exist is ignored): `ureq::options`, `ureq::connect`,
  `ureq::trace`, `ureq::run`, `ureq::Agent::new_with_defaults`,
  `ureq::Agent::new_with_config`, `ureq::Agent::config_builder`.

Receiving a `&ureq::Agent` as a parameter stays allowed: that is a
capability arriving in a signature. As with `reqwest`, the list is entry
points; "does not see" already says that a dependency function that wraps
one is not seen. A crate that must not do HTTP at all should leave `ureq`
out of its `allowed-deps` (Part A).

### Part C: `[[workspace.metadata.tauten.ban]]`

```toml
# workspace Cargo.toml
[[workspace.metadata.tauten.ban]]
path   = "tar::Archive::unpack"
tiers  = ["kernel", "core"]
reason = "writes to an ambient path; iterate entries and write through the Fs port"

[[workspace.metadata.tauten.ban]]
path   = "std::collections::BTreeMap"
kind   = "type"                      # method (default), type or macro
tiers  = ["kernel"]
reason = "example of a type ban"
```

```console
$ cargo tauten check
error[TAU-A000]: use of a disallowed method `tar::Archive::unpack`
  --> crates/gripsack-engine/src/unpack.rs:14:32
  = why: writes to an ambient path; iterate entries and write through the Fs port (banned by this workspace)
```

- JSON output carries the project's reason as `why` and a new key
  `"ban": "project"`. (`"source"` is taken: it holds the lint name,
  `crates/tauten-check/src/diag.rs:126`.)
- **Add only.** The schema has `path`, `kind`, `tiers`, `reason` and
  nothing else: no level, no way to name a built-in ban to remove it.
  Unknown keys are refused.
- **Tiers.** Only `kernel` and `core`, the tiers where `TAU-A000` has a
  level. `edge`, or a name that is not a tier, is refused: a ban that
  could never be reported must not look declared.
- **Refused declarations** stop the run with exit 2 and name the entry: an
  unknown key or tier, `edge`, a missing or empty `path`, `tiers` or
  `reason`, an unknown `kind`, the same `path` and `kind` declared twice,
  and a path the profile already bans in that tier (the message names the
  built-in rule).
- **A path that does not resolve.** Declared paths are written without
  `allow-invalid`. Clippy then warns, per crate, when the path's crate is
  in that crate's dependency graph and the item does not exist ("does not
  refer to a reachable function"); it says nothing when the crate is not in
  the graph. tauten reports that warning as `TAU-A000` at error level, at
  the workspace manifest, naming the path and the crate it failed in. So a
  misspelt item is a finding wherever the crate is visible, and a ban on a
  crate nobody in those tiers depends on is inert, which is correct: it
  cannot be called.
- **Tests and exceptions.** As for every `TAU-A000` ban: not applied to
  test targets; in `core` a reasoned `#[expect(clippy::disallowed_methods,
  reason = "…")]` is an exception; in `kernel` there is none (`TAU-X004`).
  The lint is shared, so such an `#[expect]` covers built-in and declared
  bans at that site alike.
- **`cargo tauten explain TAU-A000`**, run inside a workspace, lists the
  workspace's bans after the profile's, marked as the workspace's. `explain
  --markdown` (the generator of [RULES.md](../RULES.md)) never includes
  them.
- **Does not see**, added to the rule's text: a declared path that Clippy
  cannot match (a trait method named by one of its impls: the call
  resolves to the trait's method; a path behind a `cfg` or feature that is
  off in this build); a wrapper in a dependency.

### What an existing setup can notice (CHANGELOG)

- `TAU-T003` counts build-dependencies of a kernel crate (it counted normal
  dependencies only). A kernel crate with a build-dependency outside
  `kernel-deps` gets a finding.
- `kernel-deps` in a crate that is not `kernel` is a finding (it was
  ignored).
- A registry dependency with the same name as a workspace member is
  third-party (it was treated as the member).
- `kernel` and `core` crates that call `ureq` get `TAU-A001` findings.
- New: `allowed-deps`, `[[workspace.metadata.tauten.ban]]`, the JSON key
  `ban`.

## Design

- **Reader (A).** `Member` gains `dep_list: DepListDecl` (absent, names, or
  unparsed with the reason) and `third_party: Vec<ThirdParty>` (real name,
  section, rename), replacing `external_deps` and `kernel_dep_allowlist`
  (`crates/tauten-check/src/structure.rs:79-82`). `workspace.rs` fills them
  from `cargo metadata`: `DependencyKind::Normal` and `Build`, the
  dependency's `target` for the section text, `rename`, and `path` against
  the members' manifest directories.
- **Check (A).** `Ctx::kernel_deps` becomes `Ctx::dep_list`: one call of
  `layout::t003_declared`, then `layout::t003` per third-party dependency,
  with names interned as today.
- **Bans (C).** `cargo-tauten` reads the declarations once per run
  (`workspace.rs`), validates them, and passes them to
  `Profile::clippy_toml` as extra entries for the tiers they name, with the
  reason `TAU-A000: <reason> (banned by this workspace)` so that the
  existing `rule_for` attributes the site to `TAU-A000`. The declarations
  join the tuple hashed into the build-directory key
  (`crates/cargo-tauten/src/clippy.rs:41-48`), so a changed declaration is
  never masked by a cached run. The wrapper is unchanged: it selects the
  configuration by tier.
- **Configuration warnings (C).** A compiler message with no code whose
  primary span is a file under the generated configuration root is about a
  declared entry (built-in entries carry `allow-invalid = true` and cannot
  produce one). `from_compiler` maps it to `TAU-A000`; the line gives the
  entry. No message text is matched.

## Compatibility and reversibility

- An older `cargo-tauten` ignores `allowed-deps` and the `ban` tables
  (unknown metadata), so a project that relies on them must pin a
  version that reads them; a checksummed release binary in the project's
  tools image is how projects do that today.
- Reverting Part A restores the old `t003` and its one mutant; no file
  format is involved. Reverting Part C removes a manifest table. Part B is
  a list edit.
- The three tightenings of `TAU-T003` are in the CHANGELOG list above.
  None is hit by the two kernel crates that declare a tier in a manifest
  today (`tauten-check-kernel`, `writfold-core`: no build-dependency, no
  `kernel-deps` entry); Strop and the Gripsack 0.63 tree declare no tier in
  a manifest.

## Alternatives

- **Do nothing; projects keep a script.** Works, and Gripsack has one. The
  script is a second, unproved copy of a decision tauten already proves for
  one tier, and each project writes its own.
- **A new rule `TAU-T005` beside an untouched `TAU-T003`.** Purely
  additive, but two rules, two keys and two lists for one decision, and a
  kernel crate that wants its build-dependencies closed would list its
  dependencies twice. Owner question 1.
- **`cargo deny`.** Its `[bans]` table is one list for the workspace, or a
  deny entry with allowed wrappers per banned crate. It cannot say "this
  crate may use exactly these", and a crate that is not yet on a deny list
  passes.
- **`init` writes the current dependencies as the list.** Not proposed: a
  list nobody reviewed is not a decision. A later request can add a
  proposal to the plan output.
- **Declared bans with a level, or in the edge tier.** A per-project level
  is the "per-scope profile switch" dropped in
  [#30](https://github.com/tauten-dev/tauten/issues/30). `TAU-A000` has no
  level in `edge`.
- **Bans as effect labels ([#19](https://github.com/tauten-dev/tauten/issues/19)).**
  #19 is about what a signature grants (`TAU-F001`), not about calls in a
  body. Gripsack's port traits are a candidate for #19's trigger (an
  adopter-owned capability the fixed table cannot express); that is a
  separate question, asked on #114.
- **#116: authority confined to declared modules of an edge crate. Not
  proposed.**
  1. It is a per-scope profile switch (dropped in #30): the `core` levels
     of three rules applied to part of a crate.
  2. A module is not a boundary the checker can hold. An unlisted file may
     call `crate::wire::read_home()`, a wrapper in a listed file, and
     nothing is reported: that is "a dependency function that wraps a
     banned one", inside the same crate. Between crates the same move is
     refused by `TAU-T002`, because a `core` crate cannot depend on an
     `edge` crate, and that is decided by the proved `tiers::may_depend_on`.
  3. Clippy's configuration is per crate
     (`crates/cargo-tauten/src/wrapper.rs:34`), so the rule would be a
     tauten-side filter of Clippy findings by file path, a second decision
     over the same sites (the reason given in #30 for refusing the
     `TAU-E001` filter).
  4. It would not replace the check Gripsack has. That check is "files
     under `commands/` do not import `gripsack-host`"; adapter constructors
     in `gripsack-host` are not on any ban list.

  What a project does instead: put the code that must not hold authority
  in a `core` crate and keep the binary crate to `main` and the wiring.
  `cargo tauten new` already lays a workspace out this way
  (`crates/cargo-tauten/templates/new/edge/src/main.rs`). For Gripsack:
  `gripsack-cli` (`core`: clap types, `commands/`, rendering, exit status)
  and `gripsack` (`edge`: `main.rs` builds the adapters and calls
  `gripsack_cli::run`). Then `TAU-T002` forbids importing `gripsack-host`,
  `TAU-A001` and `TAU-A002` apply to every command, and `TAU-O001` holds
  because commands already write to `&mut Output`. Reopen with a crate
  that cannot be split this way and a decision that does not rest on file
  paths.

## Evidence and tests

- **Measured for this RFC (Rust 1.98.0, Clippy 0.1.98), on a scratch crate
  depending on `tar` 0.4.46:**
  - `tar::Archive::unpack` and `tar::Entry::unpack_in` in
    `disallowed-methods` are reported at `tar::Archive::new(r).unpack(d)`
    and `entry.unpack_in(d)`, with the entry's reason as a note (generic
    impls and methods resolve).
  - `tar::Archive::unpak` (misspelt) and
    `filetime::set_file_mtimes_typo` (a transitive dependency, misspelt)
    each give a warning with no code, located in `clippy.toml` at the
    entry's line: "does not refer to a reachable function".
  - `zip::ZipArchive::extract`, with `zip` not in the dependency graph,
    gives nothing.
- **Fixtures (A)**, with third-party crates as path stubs outside the
  fixture workspace, as `rej-kernel-dep` does: `rej-dep-unlisted` (core,
  normal dependency), `rej-dep-target` (target-specific table),
  `rej-dep-renamed` (reported by its real name), `rej-dep-build`,
  `rej-dep-list-unparsed` (`allowed-deps = "toml"`), `rej-dep-two-keys`;
  `acc-dep-closed` (listed third-party dependencies, a workspace member
  not counted, a dev-dependency not counted) and `acc-dep-empty` (empty
  list, no third-party dependency). `rej-kernel-dep` keeps passing
  unchanged.
- **Fixture (B):** `rej-ambient-http`, a `core` crate that calls
  `ureq::get` on a path stub named `ureq`.
- **Fixtures (C)**, in their own workspaces beside `fixtures/layers`:
  `fixtures/bans` (one declared ban; a `core` crate that calls it expects
  `TAU-A000`; an `edge` crate that calls it expects nothing; a test target
  expects nothing; a misspelt path expects `TAU-A000` at the manifest) and
  `fixtures/rej-ban-decl` (an unknown tier, `edge`, an unknown key: exit 2
  each).
- **Unit tests:** the reader (sections, rename, member by path), the merge
  into `clippy.toml` per tier and test flag, the build-directory key
  changing with a declaration, `explain` with and without a workspace.
- **Gates:** quality, unit, the scanner mutation gate over `workspace.rs`,
  the golden compiler record re-recorded with the configuration warning,
  and the full proofs gate for Part A before the shell is wired.

## Rollout

Each step is safe on its own. All in 0.7.0.

1. **A, kernel.** `DepList`, the widened `t003`, `t003_declared`, the
   theorems and mutants through the proofs gate. The shell passes
   `Declared` for a kernel crate and `Absent` otherwise, so no behaviour
   changes.
2. **A, shell.** The reader, the messages, the rule's table entry, the
   fixtures, [RULES.md](../RULES.md) regenerated, ADOPTING and CHANGELOG.
3. **B.** The `ureq` paths and `rej-ambient-http`.
4. **C.** The reader and refusals; the merge and the cache key; the
   configuration-warning mapping with the golden record; `explain`; the
   fixtures. No-fit exit: if the mapping cannot be made without matching
   message text on the pinned toolchain, Part C ships with the warning left
   as it is today (a `rustc` warning in the output), the rule's "does not
   see" says a misspelt path is not an error, and the owner decides whether
   that is enough.

Cut line: steps 1 to 3 make 0.7.0. Step 4 ships in it if its fixtures and
the golden record are green on the release commit; otherwise it carries to
the next release and does not hold the tag.

## Unresolved questions

1. **Owner:** widen `TAU-T003` (proposed), or add `TAU-T005` and leave
   `TAU-T003` as it is?
2. **Owner:** the key's name. Proposed `allowed-deps`; the issue wrote
   `dependencies`, which reads like Cargo's own table.
3. **Owner:** count build-dependencies, including for kernel crates
   (proposed: yes, and listed in the CHANGELOG as a change)?
4. **Owner:** is Part B covered by this RFC, or waived as a list edit so
   that it can land before the rest?
5. **Owner:** confirm that #116 is recorded in #30 as not proposed, with
   the crate split as what a project does instead.
6. **Gripsack:** does 0.7 keep `zip::ZipArchive::extract_with_options` and
   the stream reader's `extract` (`zip` 9.0.5, `src/read/extract.rs:341`,
   `src/read/stream.rs:210`) out of the engine too? The list in #114 names
   two of the four extracting calls. Lists of calls go stale with each
   release of the dependency; say so in the project's own review rule.

## Decision log

- 2026-12-04: drafted from the grooming of #114, #115 and #116.
- 2026-12-04: **accepted** by the owner, all three parts as drafted:
  widen `TAU-T003` (no `TAU-T005`); key `allowed-deps`; build-dependencies
  counted in every tier, kernel included (a CHANGELOG change). Part B
  (#119) is waived as a list edit and may land first. #116 is not
  proposed: it is recorded in #30, with the crate split as the
  alternative. Question 6 stays with Gripsack.
