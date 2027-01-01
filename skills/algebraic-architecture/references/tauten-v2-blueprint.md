# Tauten v2 Blueprint & Agent Trigger Table

Synthesized from `tauten` (`v2.11.1`, `ADOPTING-2.0.md`, `RULES.md`), `gripsack/tauten.v2.toml`,
`collet/tauten.v2.toml`, `strop/AGENTS.md`, `tympan/AGENTS.md`, and `writfold/AGENTS.md`.

## 1. Tauten v2 Agent Trigger Table

Reach for the matching `tauten` primitive instead of plain `std` patterns (except inside
Ring 0 `*-kernel`, which stays zero-dependency and is proved in Lean):

| When you are writing... | Reach for (`tauten` / `tauten-macros`) | Enforced by |
|---|---|---|
| Filesystem, HTTP, clock, env, or subprocess I/O | `tauten::cap::{ReadDir, ReadStream, WriteDir, HttpEndpoint, WallClock, MonotonicClock, Subprocess}` (or Ring 2 port traits) minted once in `#[tauten::startup]` | `TAU-E001`, `TAU-S050`, `TAU-S051` |
| Atomic crash-safe file writes | `WriteDir::write` / `tauten::durable::publish_atomic` (tested with `FakeFs` + `SharedManualClock`) | `TAU-S050`, `TAU-S051` |
| Persisted / serialized config, ledger, or wire root | `#[tauten::persisted]` + `cargo tauten persisted --record` | `TAU-P001`, `TAU-P002` |
| Third-party format you only read | Entry in `[persisted].exempt_types` with a one-line reason | `TAU-P002` |
| Bounded numeric/string invariant at a boundary | `#[tauten::refined(expr, serde)]` (`const fn lit::<V>()`, validating Serde, `PREDICATE_LEAN`) | compile-time + `emit-lean` |
| Transaction, guard, or handle that must be closed | `#[tauten::must_finish]` (consuming finisher calling `core::mem::forget(self)`) | `TAU-R006` |
| Guard that must not cross `.await` | `#[tauten::non_suspendable]`; for cross-`.await` workflow state use `#[derive(tauten::Marked)]` + `tauten::stamped::{StateCell, Stamped}` | `TAU-A008` |
| Pure domain math outside Ring 0 | `#[tauten::pure]`, `#[tauten::requires(...)]`, `#[tauten::ensures(...)]` + `cargo tauten emit-lean` | `TAU-E001`, Lean 4 |
| Generational arena or stateful protocol loop | `tauten::pool::Pool<T>`, `Brand<'id>`, or `Machine` + `WorldDriver` + `#[derive(tauten::Conform)]` | Lean 4 / conformance |

## 2. Starter `tauten.v2.toml` (Zero-Ratchet Ring Blueprint)

```toml
[components.my_kernel]
match = ["my_kernel"]
effects = []
allowed_deps = []
external_deps = []

[components.my_model]
match = ["my_model"]
effects = []
allowed_deps = ["my_kernel"]
external_deps = ["serde", "tauten"]

[components.my_engine]
match = ["my_engine"]
effects = []
allowed_deps = ["my_kernel", "my_model"]
external_deps = ["thiserror", "tauten"]

[components.host_pure]
match = ["my_host::budget::**", "my_host::parse::**"]
effects = []
allowed_deps = ["my_kernel", "my_engine"]
external_deps = ["tauten"]

[components.my_host]
match = ["my_host"]
effects = ["fs.read", "fs.write", "clock", "env"]
allowed_deps = ["my_kernel", "my_engine", "host_pure"]
external_deps = ["rustix", "thiserror", "tauten"]

[components.my_cli]
match = ["my_cli"]
effects = []
allowed_deps = ["my_kernel", "my_model", "my_engine"]
external_deps = ["clap", "tauten"]

[components.my_bin]
match = ["my_bin"]
effects = ["fs.read", "clock", "env"]
allowed_deps = ["my_kernel", "my_model", "my_engine", "my_host", "my_cli"]
external_deps = ["clap", "tauten"]

[dependencies_policy]
deny = ["openssl", "openssl-sys", "native-tls"]

[proofs]
crate = "crates/my-kernel"
extracted = "proofs/Extracted"
split = "module"

[protocol]
deny_join_handle_drop = true
deny_extern_c_unwind = true

[startup]
enabled = true
strict_ambient = true
deny_test_mocks_in_prod = true

[persisted]
lock_file = "tauten-persisted.lock"
require_boundary_annotations = true
exempt_types = []

[modules]
require_component_coverage = true

[structure]
max_cognitive_complexity = 20
max_nesting_depth = 4
max_file_prod_sloc = 500
max_struct_fields = 12
max_enum_variants = 16
max_inherent_methods = 16
deny_panics = true
deny_indexing = true
allow_expect = false
```

## 3. Core Tauten v2 Rules Reference

| Rule | Basis | Meaning |
|---|---|---|
| `TAU-E001` / `TAU-E002` | Lean-proved kernel | Component effect budget violation (direct, transitive, closure/coroutine, `dyn Trait`) or effects lock drift. |
| `TAU-M002` / `TAU-M003` | Lean-proved / MIR | Cross-component dependency violation or unclaimed non-test module. |
| `TAU-M004` / `TAU-M005` | Lean-proved kernel | External crate outside component `external_deps` allowlist, or transitive banned crate (`openssl`). |
| `TAU-S050` / `TAU-S051` | MIR / Lean-proved | Ambient authority or capability minted outside `#[tauten::startup]`, or test mock called in prod. |
| `TAU-P001` / `TAU-P002` | MIR / Lean-proved | Transitive persisted ADT shape drift (`tauten-persisted.lock`), or unannotated local serde boundary. |
| `TAU-R006` | MIR | Linear `#[tauten::must_finish]` value dropped on normal or `?` exit without completion. |
| `TAU-A008` / `TAU-A020` | MIR | `#[non_suspendable]`/lock guard held across `.await`, or `JoinHandle` dropped silently. |
| `TAU-U003` / `TAU-U004` | MIR | `extern "C"` may unwind across FFI; production `panic!`/`.unwrap()`/`.expect()` outside startup. |
| `TAU-C001`..`TAU-C004` | MIR | Cognitive complexity (closures roll up, `?`/`.await` cost 0), nesting depth, prod SLOC, split-invariant ADT size. |

## 4. Day-1 & Maintenance Commands

```sh
cargo tauten init --write                    # Infer initial pure components
cargo tauten check                           # Blocking MIR/HIR gate (0 errors)
cargo tauten persisted --record              # Update lock after intentional schema bump
cargo tauten advise --markdown               # Non-blocking improvement checklist
cargo tauten proofs                          # Extract drift + Lean build + axiom audit + Calibrate
```

Containerized zero-host-setup images (pin by immutable digest in Dockerfiles):
- `ghcr.io/tauten-dev/tauten-cli:v2.11.1` (MIR/HIR checks)
- `ghcr.io/tauten-dev/tauten-lean:v2.11.1` (Charon/Aeneas + Lean 4 + prebuilt `/opt/tauten-machine`)
