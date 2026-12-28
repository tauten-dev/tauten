# tauten v2 (Isolated Clean-Slate Workspace)

Isolated workspace implementing the clean-slate v2 architecture
([RFC 2026-12-28-v2-clean-slate-architecture](../docs/rfcs/2026-12-28-v2-clean-slate-architecture.md))
without disturbing `0.12.x` adopters or the root stable-Rust workspace.

## Crates

| Crate | Toolchain | Role |
|---|---|---|
| `crates/tauten-facts` | Stable / Nightly (zero `rustc_private`) | Versioned (`FORMAT_VERSION = 1`) serializable Fact Graph schema (`CrateFacts`, `ItemFacts`, `AdtFacts`, `TypeRef`, `CallEdge`, `CaptureFact`, `DynCoercionFact`, `UnsafeSite`, `DropFact`, `AwaitLiveFact`) + transitive ADT graph helper. |
| `crates/tauten-driver` | `nightly-2026-09-17` (Charon's pinned nightly) | Thin `rustc_driver` `RUSTC_WORKSPACE_WRAPPER` (`tauten-driver`) + runner CLI (`tauten-v2 extract`) emitting per-crate `.facts.json` files into an isolated `target/tauten-v2` directory. |

## Usage (inside `tauten:local` / `ghcr.io/tauten-dev/tauten:0.12.0`)

```console
$ cd v2
$ RUSTUP_TOOLCHAIN=nightly-2026-09-17 cargo build --release
$ target/release/tauten-v2 extract --manifest-path /path/to/workspace/Cargo.toml --json
```

## M1 Rehearsal Measurements (`#211`, 4 CPUs, `nice -n 19`, zero annotations)

| Workspace | Crates | Items | ADTs | Call Edges | Captures | `dyn` Coercions | Unsafe Sites | Drops | Cold | 1-file Incremental |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **Gripsack** | 8 | 5,295 | 634 | 30,750 | 1,068 | 1,271 | 917 | 10,419 | 17.56s | **0.60s** |
| **Writfold** | 15 | 28,359 | 2,058 | 184,075 | 7,145 | 5,511 | 8,676 | 68,476 | 43.64s | **8.07s** |
