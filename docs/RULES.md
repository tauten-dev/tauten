# tauten 2.0 Rules

Every diagnostic emitted by `cargo tauten` (`tauten-v2`) carries an honest
claim basis:

- **proved-under-assumptions**: decided by the Lean-proved `tauten-analyzer-kernel`
  over compiler-resolved MIR facts (`proofs/TRUST.md` states the exact TCB).
- **compiler-mir**: decided directly over `rustc`'s typed MIR and `TyCtxt`.
- **heuristic**: advisory warning threshold that never blocks CI.

| Rule | Severity | Claim basis | Title |
|---|---|---|---|
| `TAU-I001` | error | compiler-mir | Reference to a function or type of a workspace crate whose definition is not in the facts (missing, or from a different build) |
| `TAU-E001` | error | proved-under-assumptions | Component effect budget violation (calls, closure/coroutine captures, `dyn Trait` coercions) |
| `TAU-E002` | error | proved-under-assumptions | Inferred effects lock drift (`tauten-effects.lock`) |
| `TAU-R006` | error | compiler-mir | Linear `#[must_finish]` type dropped on normal or `?` exit without completion |
| `TAU-A020` | error | compiler-mir | Async or thread `JoinHandle` / `smol::Task` dropped silently |
| `TAU-A008` | error | compiler-mir | `#[non_suspendable]` or lock guard held live across `.await` |
| `TAU-U003` | error | compiler-mir | Exported `extern "C"` function may unwind across FFI boundary |
| `TAU-S050` | error | compiler-mir / proved-under-assumptions | Narrow capability minted (or ambient authority under global/per-component `strict_ambient`) outside `#[tauten::startup]` boundary (with optional shrink-only ratchet) |
| `TAU-S051` | error | compiler-mir | Test or mock capability constructor called in production code |
| `TAU-P001` | error | compiler-mir | Transitive persisted ADT shape drift (`tauten-persisted.lock`) |
| `TAU-P002` | error / warning | compiler-mir / proved-under-assumptions | Local ADT crosses serialization boundary without `#[tauten::persisted]` coverage or `[persisted].exempt_types` (opt-in via `require_boundary_annotations`, with shrink-only ratchet) |
| `TAU-M001` | warning | heuristic | Large intra-crate module dependency cycle (with smallest breaking edges) |
| `TAU-M002` | error | proved-under-assumptions | Cross-component dependency violation (`dep_allowed`) or stale shrink-only ratchet |
| `TAU-M003` | error | compiler-mir | Unclaimed non-test module when `require_component_coverage = true` |
| `TAU-C001` | error / warning | compiler-mir | Function Sonar cognitive complexity exceeds `[structure].max_cognitive_complexity` (inline closures roll up at `nesting + 1`; `?`/`.await` add `+0`) |
| `TAU-C002` | error / warning | compiler-mir | Function control-flow nesting depth exceeds `[structure].max_nesting_depth` |
| `TAU-C003` | error / warning | compiler-mir | File non-test production SLOC exceeds `[structure].max_file_prod_sloc` (with declarative-table exemptions) |
| `TAU-C004` | error / warning | compiler-mir | ADT surface budget exceeded (`max_struct_fields`, `max_enum_variants`, or split-invariant `max_inherent_methods`) |
| `TAU-U004` | error / warning | compiler-mir | Macro-aware production `panic!`/`unreachable!`/`todo!`/`unimplemented!`/`.unwrap()`/`.expect()` outside `#[tauten::startup]` |
