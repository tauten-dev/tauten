# Adopting tauten 2.0 (Agent & Developer Runbook)

A step-by-step runbook for migrating an existing Rust workspace (from tauten
0.12.x or from scratch) to **tauten 2.11.1**.

Starting a new project? Begin with [the six-step flow](../skills/project-flow/references/flow.md) and its [skills](../skills/README.md).

## 1. Choose your installation route

### Option A: Container image (recommended for CI & zero local nightly setup)

- **MIR/HIR checks only (lighter image):** `ghcr.io/tauten-dev/tauten-cli:v2.11.1`
- **MIR/HIR checks + Lean 4.35 / Aeneas / Charon proofs (with prebuilt `/opt/tauten-machine`):** `ghcr.io/tauten-dev/tauten-lean:v2.11.1`

```console
docker run --rm -v "$PWD:/workspace" ghcr.io/tauten-dev/tauten-cli:v2.11.1 cargo-tauten check
```

### Option B: Local install (reuses Charon's pinned nightly)

```console
rustup toolchain install nightly-2026-09-17 --component rustc-dev llvm-tools
cargo +nightly-2026-09-17 install --locked --git https://github.com/tauten-dev/tauten --tag v2.11.1 tauten-driver
```

`cargo tauten` automatically invokes `nightly-2026-09-17` inside an isolated
`target/tauten-v2` directory so your stable builds and IDE caches stay untouched.

## 2. Day-1 zero-config baseline (5 minutes)

Run `init` to infer every crate's actual MIR effect footprint and lock every
currently-pure crate to `effects = []`:

```console
cargo tauten init --write
cargo tauten check
cargo tauten audit
cargo tauten modules
cargo tauten structure --top 20
```

What `cargo tauten init --write` generates in `tauten.v2.toml`:
- Every crate that currently performs zero I/O / `unsafe` / FFI is locked to
  `effects = []`, so `cargo tauten check` reports `TAU-E001` when the analyzer sees
  a new effect in it. The budget comparison is proved in Lean; that effects reach
  every caller is not yet ([#300](https://github.com/tauten-dev/tauten/issues/300)), and effects the analyzer cannot see
  are not reported ([proofs/TRUST.md](../proofs/TRUST.md)).
- Every crate that currently performs I/O gets its exact observed effect set
  (`fs.read`, `fs.write`, `net`, `clock`, `env`, `process`, `unsafe`, `ffi`).
- If pre-existing detached `JoinHandle` drops (`TAU-A020`) are detected, `init`
  sets `deny_join_handle_drop = false` with a comment noting the exact count so
  you can turn it back on as you join or supervise them.

### What makes `check` fail without a finding

`check` stops with a message instead of a verdict when it knows that it did not apply
your policy to a library or binary of a member
([full list](RULES.md#when-there-is-no-verdict)). What a passing run has not looked at
is in [TRUST.md](../proofs/TRUST.md#what-is-outside-the-run). In practice:

- **Configuration:** `tauten.v2.toml` must be in the workspace root, and set something.
  To try tauten before writing one, pass `--no-config`; it is refused once there is a
  file. A misspelt key is an error that names the key, and so is a component whose
  patterns match no module.
- **Flags:** a subcommand refuses flags it does not use, such as
  `cargo tauten persisted --lock` (plain `cargo tauten persisted` compares the lock).
- **Arguments to Cargo:** `cargo tauten check -- --exclude my_crate` fails, because
  `my_crate` is then not checked.
- **Cached builds:** you need not delete fact files. Facts of a crate are extracted
  again when a file that the compiler read for that crate has other content, when they
  are missing, and after an upgrade between versions that both record their version (the
  first is the one after 2.11.1). If tauten still refuses the facts, delete its target
  directory, as the message says.
- **Old file times:** Cargo decides everything else by time: whether to run a build
  script again, and whether a path dependency outside the workspace has changed. If a
  cache or a second checkout brings in such a file with an older date, `check` uses
  the old result. **In CI, always start without `target/tauten-v2`:** do not restore it
  from a cache or keep it in a volume ([the rule](RULES.md#in-ci-extract-afresh)).
- **Several commands in one job:** run `cargo tauten check` first and pass
  `--no-extract` to the others. They refuse the facts of another checkout, and those of
  a crate whose own source files changed in between. They do not notice a changed build
  script, `Cargo.toml` or environment variable.
- **Several jobs at once** may share a build directory; they wait for each other.

## 3. Lock in intra-crate module boundaries & persisted shapes

### Module cycles & shrink-only ratchet (`#193`)

1. Run `cargo tauten modules` to inspect existing intra-crate cycles and their
   smallest breaking edges.
2. Declare intra-crate components in `tauten.v2.toml` using module globs
   (`my_crate::domain::**`, `my_crate::storage::**`) and selective `allowed_deps = [...]`
   (components that omit `allowed_deps` stay unconstrained unless
   `require_component_coverage = true` is set, while `allowed_deps = []`
   strictly forbids all outgoing cross-component edges).
3. Capture today's cross-component violations in a shrink-only ratchet:

```console
cargo tauten modules --write-ratchet tauten-modules-ratchet.toml
```

Add `ratchet_file = "tauten-modules-ratchet.toml"` under `[modules]`. From then
on, `cargo tauten check` fails if any violation grows **or** if a baseline entry
becomes stale after cleanup.

### Structural health & complexity budgets (`#240`)

1. Run `cargo tauten structure --top 20` to inspect ranked hotspot files
   (non-test `prod_sloc`, `test_sloc`, `total_cognitive`, `cog/100`), functions
   (Sonar cognitive complexity with inline closure rollup and zero-cost `?`/`.await`),
   and split-invariant ADTs (`fields`, `variants`, `inherent_methods` across all
   `impl` blocks/files).
2. Opt into budgets under `[structure]` in `tauten.v2.toml` (`max_cognitive_complexity`,
   `max_nesting_depth`, `max_file_prod_sloc`, `max_struct_fields`, `max_enum_variants`,
   `max_inherent_methods`, `deny_panics`, `allow_expect`, `deny_indexing`, `warn_only`) and lock
   current exceedances into a shrink-only ratchet:

```console
cargo tauten structure --write-ratchet tauten-structure-ratchet.toml
```

`deny_indexing` reports `x[i]` and `x[a..b]` on every type. Use `.get(..)`, an iterator
or a pattern instead. On an array, an index that is in bounds is allowed if it is written
as a literal, a named constant or a `const { .. }` block: `a[0]`, `a[LAST]` and
`a[const { LAST - 1 }]`, but not `a[LAST - 1]`, `a[Color::Green as usize]` or
`let i = 0; a[i]`. Tests are not checked. What `deny_panics` and `deny_indexing` do and do
not see is listed in [RULES.md](RULES.md#what-tau-u004-covers).

### Transitive persisted shapes & serialization boundary lock (`#140`, `#244`)

Mark persisted root ADTs with `#[tauten::persisted]` (or list them under
`[persisted] types = [...]`) and record the transitive structural lock:

```console
cargo tauten persisted --record
```

Any nested local ADT mutation now triggers `TAU-P001` naming the exact nested
type that changed. External/std and generic types are recorded explicitly under
`unfollowed_external` / `unfollowed_generics`.

To stop new unmarked serde/bincode/rkyv/prost types from sneaking in without a
`#[tauten::persisted]` root, opt into `TAU-P002`:

```toml
[persisted]
lock_file = "tauten-persisted.lock"
require_boundary_annotations = true
exempt_types = ["my_crate::lsp::**"]
ratchet_file = "tauten-persisted-ratchet.toml"
```

```console
cargo tauten persisted --write-ratchet tauten-persisted-ratchet.toml
```

### Incremental capability adoption via per-component / ratcheted `strict_ambient` (`#243`)

Enable `strict_ambient = true` globally under `[startup]` or selectively on
individual `[components.*]` entries, and lock existing ambient `std::fs` /
`tokio::fs` / `std::time` / `Command` sites into a shrink-only ratchet:

```console
cargo tauten startup --write-ratchet tauten-startup-ratchet.toml
```

New I/O code outside `#[tauten::startup]` is then steered automatically toward
`tauten::cap::{ReadDir, WriteDir, HttpEndpoint, WallClock, MonotonicClock, Subprocess}`
without requiring a big-bang rewrite.

### Guided adoption radar & agent trigger table (`#246`)

```console
cargo tauten advise --markdown       # 3-phase "Road to Valhalla" checklist (always exits 0)
cargo tauten init --agent-guide      # 1-page trigger table to paste into AGENTS.md
```

Deliberately declined advisory items can be recorded with an audited reason in
`tauten.v2.toml` under `[advise.accepted."<target>"]` (`rule` + `reason`);
`advise` counts accepted waivers separately and flags stale entries once they
no longer fire. `--write-ratchet` on `modules`, `startup`, `persisted`, and
`structure` refuses to raise or add entries to an existing ratchet file unless
`--allow-increase` is explicitly passed.

### Closed third-party dependency allowlists & global bans (`#262`)

Lock any component to an explicit closed allowlist of third-party Cargo package
names (`TAU-M004`) and ban unwanted crates transitively across the whole
workspace (`TAU-M005`), both decided by Lean-proved `tauten-analyzer-kernel`:

```toml
[dependencies_policy]
deny = ["openssl", "openssl-sys", "native-tls"]

[components.kernel]
match = ["my_kernel"]
effects = []
external_deps = []           # zero third-party normal/build crates allowed

[components.adapter]
match = ["my_adapter"]
effects = ["fs.read", "fs.write"]
external_deps = ["serde", "toml"]
```

### Optional inferred effects lock

```console
cargo tauten effects --lock --record   # creates tauten-effects.lock
cargo tauten effects --lock            # fails CI if workspace effects expand
```

## 4. Migrating from 0.12.x (`tauten` crate & macros)

Update your `Cargo.toml` dependency to tag `v2.11.1` (or git pin):

```toml
# Full capability surface (default enables `entropy`, `identity`, `dir-fd`):
tauten = { git = "https://github.com/tauten-dev/tauten", tag = "v2.11.1" }

# Pure / deterministic crates (zero third-party runtime deps: no `getrandom` or `rustix`):
tauten = { git = "https://github.com/tauten-dev/tauten", tag = "v2.11.1", default-features = false }
```

Optional features on `tauten`:
- `entropy` *(default)*: `cap::Entropy` + `getrandom`.
- `identity` *(default)*: `cap::Identity` + `rustix/process` (Unix).
- `dir-fd` *(default)*: `cap::ReadDirFd` / `cap::WriteDirFd` + `rustix/fs` (Unix).
- `serde`: validating Serde support for `#[tauten::refined(..., serde)]`.
- `test-support`: test fakes (never enable in production; banned by `TAU-S051`).

**Checker / library version pairing:** Within `2.x`, running a newer
`cargo-tauten` checker (`2.y`) against an older `tauten` library (`2.x <= 2.y`)
is supported — MIR `DefPath`s and marker attributes are additive across `2.x`
minor releases. The reverse (library newer than checker) is not guaranteed
because newly added capability types are recognized only by `cargo-tauten >=`
the version that introduced them.

| 0.12.x construct | 2.0 replacement |
|---|---|
| `#[tauten::effects(...)]` | **Delete!** Effects are inferred from MIR automatically (`TAU-E001`). |
| `[package.metadata.tauten] tier = "kernel\|core\|edge"` | `[components.*]` in `tauten.v2.toml` (supports crate & intra-crate module globs). |
| `#[refined(\|v\| v >= 1 && v <= 100)]` | `#[tauten::refined(value >= 1 && value <= 100, serde)]` (`const fn lit::<50>()` + validating Serde). The type cannot be built or changed past the predicate by ordinary code: no `Self(x)` or `self.0` even in its own module (use `try_new`, `lit`, `get`), no derive except `Copy` beside those it adds, no `pub` field, and an inner type that is `tauten::refine::Frozen` (standard types only: no own types, and no other refined type). Write `impl Default` by hand with `lit`. The dependency has to be called `tauten`, or `extern crate other_name as tauten;` has to stand in the crate root; a crate that gives this name to itself replaces the checks ([#379](https://github.com/tauten-dev/tauten/issues/379)). [What no longer compiles](rfcs/2027-01-01-refined-values-stay-checked.md#what-worked-in-v2111-and-does-not-now). |
| `#[requires]` / `#[ensures]` wrapping `Result<T, ContractViolation>` | Static-only `#[tauten::requires(...)]` / `#[tauten::ensures(...)]` — never alters your return type; works on `async fn`, `const fn`, and `impl Trait`. |
| `Authority::acquire()` | Narrow capabilities in `tauten::cap::{ReadDir, WriteDir, HttpEndpoint, WallClock, MonotonicClock, Subprocess}` minted inside `#[tauten::startup]`. |
| `Evidence::redeem()` | `#[derive(tauten::Marked)]` + `tauten::stamped::{StateCell, Stamped, Rev}`. Only the cell that issued a stamp accepts it, and only until the next `mutate` or accepted `commit`, whatever that leaves behind; a clone is another cell. A `const` or `static` of type `&StateCell<_>` cannot hold `&StateCell::new(..)`: make the cell itself a `static` and refer to that. |
| `tauten::machine::replay` | `tauten::machine::{Machine, WorldDriver}` + `#[derive(tauten::Conform)]` (world keeps the command log). |
| `ManualClock::advance(&mut self)` | `tauten::durable::SharedManualClock::advance(&self, delta)` (interior-mutable). |

## 5. Migrating Lean 4 proofs (`proofs/`)

1. Depend on `lean/tauten-machine` (`TautenMachine`) in `proofs/lakefile.toml` at
   tag `v2.11.1` (or inside `ghcr.io/tauten-dev/tauten-lean:v2.11.1`, point directly
   at the prebuilt offline package `path = "/opt/tauten-machine"` — also symlinked
   at `/opt/tauten/lean/tauten-machine` — for zero-network builds).
2. Configure `[proofs]` in `tauten.v2.toml` (`crate = "crates/my-kernel"`,
   `extracted = "proofs/Extracted"`, `split = "module"`) and replace custom
   `proofs/extract.sh` + `proofs/split.py` with `cargo tauten proofs extract`
   (and `--check` for CI drift verification, or `cargo tauten split-lean DIR --narrow-imports ...`).
3. Delete the Python mutant runner of 0.x under `proofs/` and keep a single `proofs/gate.sh` (see
   tauten's own `proofs/gate.sh`) that runs Charon + Aeneas drift check and
   `lake build` (with `Audit.lean` calling `runCalibration`, `runCalibrationMulti`,
   or `runCalibrationChunks`).
   - **Multi-library proof repos** (e.g., `Writfold` + `Calculus`): call
     `runCalibrationMulti `Extracted [`Writfold, `Calculus] specs` so every
     proof library's enums and pure-model definitions (`Option`, `List`,
     `Array`, `Int`, 0-ary enums) are indexed and calibrated.
   - **Large suites (>500 claims):** pass 40-claim chunks to
     `runCalibrationChunks `Extracted [`Writfold, `Calculus] [chunk0, chunk1, ...]`
     to avoid Lean's `maxRecDepth` limit, and optionally fan out across parallel
     processes with `TAUTEN_CALIBRATE_SHARD=0/4` .. `3/4` (`seq 0 3 | xargs -P4 -I{} env TAUTEN_CALIBRATE_SHARD={}/4 lake env lean Audit.lean`).
3. Run via `cargo tauten proofs` (which executes `proofs/gate.sh` and asserts
   `CALIBRATE_SUMMARY ... failures=0`).
4. For pure value-oriented domain modules (`struct`, `enum`, `match`, no `&mut`),
   try `cargo tauten emit-lean -- -p <your-domain-crate>` to emit bare Lean 4 in
   under 1 second with zero Aeneas/Mathlib boilerplate — or pass
   `--predicates-only` to extract only `#[tauten::refined]` `*_check` and
   `#[tauten::requires]`/`#[tauten::ensures]` `*_requires`/`*_ensures` Lean 4
   predicates. What you prove about this output is about a model: it is a second
   translator, outside tauten's proofs, and it treats machine integers as unbounded
   ([proofs/TRUST.md](../proofs/TRUST.md)).
