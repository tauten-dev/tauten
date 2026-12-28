# TautenMachine (Lean 4 Library)

Standalone Lake package bundling tauten's reusable Lean 4 verification modules
([#209](https://github.com/tauten-dev/tauten/issues/209)):

| Module | Purpose |
|---|---|
| `TautenMachine.Machine` | Sans-IO step machines (`Machine`, `RMachine`, `World`, `SysReachable`, `RSysReachable`, `SysCrashReachable`, `RSysCrashReachable`, `QuietReachable`, discharge) |
| `TautenMachine.Assumption` | `@[tauten_assumption "ID"]` attribute for named world assumptions (never axioms) |
| `TautenMachine.Alloc` | `ALLOC.object-size` (`SliceFits`, `VecFits`) bounds for Rust collections |
| `TautenMachine.Total` | Total-shape (`∀ args, f args ⦃ _ ⦄`) and allocation-bounded theorem audit |
| `TautenMachine.Calibrate` | Single-session in-Lean proof calibration (`RFC 2026-12-28-in-lean-proof-calibration`, `#208`) |

## Usage in `lakefile.toml`

Inside the pinned tauten proofs toolchain image (`/opt/aeneas/backends/lean`):

```toml
[[require]]
name = "TautenMachine"
git = "https://github.com/tauten-dev/tauten"
subDir = "lean/tauten-machine"
rev = "v0.12.0"
```

Then import only what you need:

```lean
import TautenMachine.Machine
import TautenMachine.Calibrate
```
