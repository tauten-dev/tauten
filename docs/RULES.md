# tauten 2.0 Rules

The 22 rule codes that `cargo tauten` (`tauten-v2`) can report. This table is
edited by hand, together with `rules.toml`; generating it is
[#302](https://github.com/tauten-dev/tauten/issues/302).

**Label** is the claim basis the tool prints with a finding:

- **proved-under-assumptions**: a function of `tauten-analyzer-kernel` decided
  the finding. What is proved about that function is in the next column, and
  what it trusts is in [proofs/TRUST.md](../proofs/TRUST.md): among other
  things, that the facts it is given are right and complete.
- **compiler-mir**: ordinary Rust code decided it over facts from `rustc`, Cargo
  or the configuration. No proof; the evidence is the tests.
- **heuristic**: advisory warning threshold that never blocks CI.

Where two labels are given, a finding judged against a ratchet file carries
`proved-under-assumptions` and any other carries `compiler-mir`. `TAU-M002`
and `TAU-M004` findings about the configuration itself carry `compiler-mir`.
`TAU-E002` is printed without a label. `TAU-E001` and `TAU-M002` are to carry
`compiler-mir` until #300 lands (owner, 2027-01-01; not implemented yet,
[#348](https://github.com/tauten-dev/tauten/issues/348)).

**Tested** says how the rule firing is tested: *end to end* (a test compiles a
fixture crate and expects the finding), *unit tests only* (over facts built by
hand in the test), or *untested*.

Severity `error / warning`: a warning when `warn_only` is set in
`[structure]` or `[persisted]`. In `[structure]` it also changes the label to
`heuristic`.

A rule can only judge what it is given. If the facts or the configuration are
incomplete, `cargo tauten` reports no findings at all and fails
([below](#when-there-is-no-verdict)).

| Rule | Severity | Label | What is proved in Lean | Tested | Title |
|---|---|---|---|---|---|
| `TAU-I001` | error | compiler-mir | nothing | end to end | Reference to a function or type of a workspace crate whose definition is not in the facts (missing, or from a different build) |
| `TAU-E001` | error | proved-under-assumptions | proved under stated assumptions: the budget comparison, and that no direct effect is lost. Not proved: that effects reach every caller ([#300](https://github.com/tauten-dev/tauten/issues/300)) | end to end | Component effect budget violation (calls, closure/coroutine captures, `dyn Trait` coercions) |
| `TAU-E002` | error | compiler-mir | nothing | **untested** | Inferred effects differ from `tauten-effects.lock`, or the lock is missing or invalid. Reported only by `cargo tauten effects --lock`, never by `cargo tauten check` |
| `TAU-E003` | error | compiler-mir | nothing | unit tests only | Unknown effect name in `[effects.extern]` |
| `TAU-R006` | error | compiler-mir | nothing | end to end | Linear `#[must_finish]` type dropped on normal or `?` exit without completion |
| `TAU-A020` | error | compiler-mir | nothing | end to end | Async or thread `JoinHandle` / `smol::Task` dropped silently |
| `TAU-A008` | error | compiler-mir | nothing | end to end | `#[non_suspendable]` or lock guard held live across `.await` |
| `TAU-U003` | error | compiler-mir | nothing | end to end | Exported `extern "C"` function may unwind across FFI boundary |
| `TAU-U004` | error / warning | compiler-mir / proved-under-assumptions | proved under stated assumptions: the ratchet decision only | end to end | Macro-aware production `panic!`/`unreachable!`/`todo!`/`unimplemented!`/`.unwrap()`/`.expect()` outside `#[tauten::startup]`, and with `deny_indexing` every `x[i]` and `x[a..b]` ([what it covers](#what-tau-u004-covers)) |
| `TAU-S050` | error | compiler-mir / proved-under-assumptions | proved under stated assumptions: the ratchet decision only | end to end | Narrow capability minted (or ambient authority under global/per-component `strict_ambient`) outside `#[tauten::startup]` boundary (with optional shrink-only ratchet) |
| `TAU-S051` | error | compiler-mir | nothing | unit tests only | Test or mock capability constructor called in production code |
| `TAU-P001` | error | compiler-mir | nothing | end to end | Transitive persisted ADT shape drift (`tauten-persisted.lock`) |
| `TAU-P002` | error / warning | compiler-mir / proved-under-assumptions | proved under stated assumptions: the ratchet decision only | unit tests only | Local ADT crosses serialization boundary without `#[tauten::persisted]` coverage or `[persisted].exempt_types` (opt-in via `require_boundary_annotations`, with shrink-only ratchet) |
| `TAU-M001` | warning | heuristic | nothing | **untested** (the cycle detection has a unit test, the warning has none) | Large intra-crate module dependency cycle (with smallest breaking edges) |
| `TAU-M002` | error | proved-under-assumptions | proved under stated assumptions: the allowed-dependency and ratchet decisions | end to end | Cross-component dependency violation (`dep_allowed`) or stale shrink-only ratchet |
| `TAU-M003` | error | compiler-mir | nothing | unit tests only | Unclaimed non-test module when `require_component_coverage = true` |
| `TAU-M004` | error | proved-under-assumptions | proved under stated assumptions: the list decision; stale entries and unreadable graphs are plain code | end to end | External package outside the closed `external_deps` list of a component, or a stale or unmatched list entry |
| `TAU-M005` | error | proved-under-assumptions | proved under stated assumptions: the list decision | end to end | Package in `[dependencies_policy].deny` reached directly or transitively |
| `TAU-C001` | error / warning | compiler-mir / proved-under-assumptions | proved under stated assumptions: the ratchet decision only | end to end | Function Sonar cognitive complexity exceeds `[structure].max_cognitive_complexity` (inline closures roll up at `nesting + 1`; `?`/`.await` add `+0`) |
| `TAU-C002` | error / warning | compiler-mir / proved-under-assumptions | proved under stated assumptions: the ratchet decision only | end to end | Function control-flow nesting depth exceeds `[structure].max_nesting_depth` |
| `TAU-C003` | error / warning | compiler-mir / proved-under-assumptions | proved under stated assumptions: the ratchet decision only | end to end | File non-test production SLOC exceeds `[structure].max_file_prod_sloc` (with declarative-table exemptions) |
| `TAU-C004` | error / warning | compiler-mir / proved-under-assumptions | proved under stated assumptions: the ratchet decision only | end to end | ADT surface budget exceeded (`max_struct_fields`, `max_enum_variants`, or split-invariant `max_inherent_methods`) |

## What `TAU-U004` covers

Each row has a test in `crates/tauten-driver/tests/panic_lowerings.rs`, also the rows
that are not reported.

| Code | Reported with |
|---|---|
| `panic!`, `unreachable!`, `todo!`, `unimplemented!` | `deny_panics` |
| `.unwrap()`, `.unwrap_err()`; `.expect()`, `.expect_err()` unless `allow_expect` is set | `deny_panics` |
| `x[i]` on a slice, an array, a `Vec`, a map or any other type with `Index`, also through references and `Deref` | `deny_indexing` |
| `x[a..b]`, `x[a..]`, `x[..b]` on a slice, an array, a `Vec` or a `str` | `deny_indexing` |
| `x[..]` on the same types, which cannot panic | `deny_indexing`, for now; accepted to be dropped ([#347](https://github.com/tauten-dev/tauten/issues/347)) |
| `a[0]`, `a[LAST]` or `a[const { LAST - 1 }]` on an array: an index that is a literal, a named constant or a `const` block, and in bounds | not reported: cannot panic |
| Any other index into an array, also if the compiler could compute it: `a[1 + 1]`, `a[LAST - 1]`, `a[Color::Green as usize]`, `let i = 0; a[i]` | `deny_indexing` |
| The initializer of a `const` or `static`, `const { .. }` | not reported: a panic there is a compile error |
| `assert!`, `assert_eq!`, `assert_ne!` | not reported yet; accepted for `deny_panics` ([#345](https://github.com/tauten-dev/tauten/issues/345)) |
| `debug_assert!` | not reported, on purpose |
| Anything inside a macro other than the four panic macros, the crate's own macros included. Arguments of a macro are reported | not reported; accepted for the crate's own macros ([#346](https://github.com/tauten-dev/tauten/issues/346)) |
| `a + b`, `-a`, `a << b` (overflow); `a / b`, `a % b` (zero) | **not seen** |
| Library functions that panic, such as `split_at`, `copy_from_slice` or `RefCell::borrow_mut` | **not seen** |
| A panicking function passed by name, such as `.map(Option::unwrap)` | **not seen** |
| Unit tests, and everything in `tests/`, `benches/` and `examples/` | not reported, on purpose, also with `--all-targets` |
| Doc tests | **not seen**: `check` never compiles them |

The two switches are independent. Both respect `#[tauten::startup]`, `exclude_files`
and the ratchet.

## Does the build profile change the findings?

Not by its optimization. `check`, `check -- --release` and any `opt-level` give the same
findings for the same code. The body of an `async` function or block is the one thing that
can only be read after rustc's optimizations, which drop constant branches and the calls in
them. The driver therefore turns these optimizations off for the workspace, whatever the
profile or `RUSTFLAGS` say. This matters to every rule that reads the body of a function.

Two settings of a profile still count, because they change the program:

- `debug-assertions` and everything else that `cfg` can ask for. Code that is compiled out
  is not checked.
- `panic = "abort"`: nothing unwinds then, so `TAU-U003` has nothing to report.

If these differ between your profiles, run `check` for each. `check` neither refuses an
optimised profile nor warns about one (owner, 2027-01-01).

## When there is no verdict

These are not rules: they have no code, cannot be configured or ratcheted, and no
finding is printed beside them. `check` and every other subcommand that reads the
same input stop with a message on stderr. All are ordinary Rust code, with nothing
proved in Lean. Each has an end-to-end test, in
`crates/tauten-driver/tests/check_fails_closed.rs` or, for another facts format, in
`cross_crate_identity.rs` beside it.

| Refused | Exit code |
|---|---|
| No `tauten.v2.toml` (or `tauten.toml`) in the workspace root, without `--config` or `--no-config` | 2 |
| `--no-config` although that file exists | 2 |
| A configuration that sets nothing: empty, only comments, or only empty tables | 2 |
| An unknown key in the configuration, at any depth | 2 |
| A component whose patterns match no module, unless one names a target outside the run | 2 |
| An unknown flag, a flag the subcommand does not use, or one without the flag it needs | 2 |
| The driver cannot write facts, or a source changed while it was compiled | Cargo's, 101 |
| The facts directory cannot be locked or updated | 1 |
| No facts | 1 |
| Facts of another checkout or workspace | 1 |
| A library or binary of a workspace member that is not part of the last run of Cargo | 1 |
| A compilation of that run without facts | 1 |
| A fact file that belongs to no compilation of that run | 1 |
| A fact file of another facts format or another tauten version | 1 |
| A fact file whose source files have changed since | 1 |

The members and their targets come from `cargo metadata`, and the compilations from
Cargo's own messages. Before it runs Cargo, tauten drops facts that are stale or of
another version, and Cargo then compiles those crates again. The refusals about single
fact files therefore appear mostly with `--no-extract`.

An unknown key in a ratchet file is a finding of the rule it belongs to
(`TAU-C001`, `TAU-M002`, `TAU-S050` or `TAU-P002`).

Every compilation of a target is checked. Cargo compiles a member for the host too if
a build script or a proc macro needs it, and once for each `--target`, and features and
`cfg` can differ between them. A finding that several have in common is printed once, and
counts are those of the compilation with the most. If a persisted type has different shapes, the
lock has an entry for each.

Targets that Cargo leaves out by itself are not an error. `note: not analysed: …`
names a target whose `required-features` are off and a member that has neither a
library nor a binary. Tests, examples and benchmarks are analysed only with
`--all-targets`.

### In CI, extract afresh

A CI job starts without tauten's target directory (`target/tauten-v2` by default). It
neither restores it from a cache nor keeps it in a volume (owner, 2027-01-01). Cargo decides
by file times whether a build script or a path dependency outside the workspace has changed,
so an old directory can give an old result
([what is outside the run](../proofs/TRUST.md#what-is-outside-the-run)). Nothing enforces
this: a job that breaks the rule is green.

## When `proofs` refuses

`cargo tauten proofs` runs the project's `proofs/gate.sh` and exits with 1 if the script
fails, or if its output does not show that a calibration ran. It reads the lines that
`TautenMachine.Calibrate` prints, on stdout and stderr. This is ordinary Rust code, with
nothing proved in Lean; its tests are in `crates/tauten-driver/src/calibration.rs` and
`crates/tauten-driver/tests/proofs_fails_closed.rs`.

| Refused | Message |
|---|---|
| No `CALIBRATE_SUMMARY` line. Only a line that starts with this word counts, or has only the position before it that Lake adds | `no calibration: …` |
| A summary with zero claims, unless it is that of a shard to which no claim fell | `zero claims: …` |
| A summary with failures, also if a later one has none | `… calibration failure(s)` |
| A summary with fewer perturbations than claims | `fewer perturbations than claims …` |
| A summary or shard line that does not have the expected form | `… tauten does not understand` |
| Shards `k/n` of which not every `k` ran, or that together did not select every claim | `… shards ran …`, `… shards of … selected …` |
| A shard without a summary of its own that has as many claims as it selected | `shard … started, and no summary …` |
| A summary that names a shard which did not start, or started with another number of claims | `a summary of a shard …` |
| Output that could not be read to its end | `… could not be read …` |

Both lines of a shard have a number for the list of claims (`list=…`), and the summary names
the shard. So each of two audits needs all its own shards, also if they have as many claims.
An older `TautenMachine` prints neither. There a shard is matched with any summary that has its
number of claims, and two audits with as many claims, each of which ran one half, pass as one.

It trusts the script: one that prints such a line itself, for example from an old log,
passes ([#370](https://github.com/tauten-dev/tauten/issues/370)). And it does not see which
claims there should be. That is for the audit file of the project: `checkInventory` in
`TautenMachine.Calibrate` fails if

- an audited theorem does not exist, is in no claim, or uses an axiom other than `propext`,
  `Classical.choice` and `Quot.sound`;
- a theorem of a claim is not audited;
- an extracted function or method has no claim and is not in the list of those without one
  on purpose, or the extraction has an axiom in its place;
- a claim or that list names something that is not an extracted function, or no module
  belongs to the library;
- a claim names no theorem beyond those of earlier claims of the same function.
  `runCalibration` refuses this too.

It finds functions by what Aeneas writes above each definition, and not by name. Lean code
that Aeneas did not write has no such text; there only what returns a `Result` counts, so it is
of no use for a project that calibrates its own Lean definitions.

It does not judge the claims. A theorem that only says "does not panic" passes, and so
does one theorem claimed for two functions
([#301](https://github.com/tauten-dev/tauten/issues/301)).
