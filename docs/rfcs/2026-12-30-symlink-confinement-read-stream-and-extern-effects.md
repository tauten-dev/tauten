---
rfc: "2026-12-30-symlink-confinement-read-stream-and-extern-effects"
title: "Symlink-safe cap confinement, ReadStream capability, rustix/nix/std::os & [effects.extern] effects soundness, and ADV-PURE-LEAN interior-mutability filtering"
status: accepted
implementation: complete
authors:
  - owner
  - neon
  - carbon
created: 2026-12-30
updated: 2026-12-30
issue: "https://github.com/tauten-dev/tauten/issues/255"
milestone: "2.4.0"
supersedes: []
superseded_by: []
blocked_on: []
---

# RFC: Symlink-safe `cap` confinement, `ReadStream`, and `[effects.extern]` (`2.4.0`)

## Summary

Real-world `v2.3.0` adoption in Tympan (`#255`) and Gripsack (`#256`) uncovered
symlink-following bugs in `tauten::cap`, a gap for reading pipes/process
substitutions (`/dev/stdin`, `/dev/fd/N`), and soundness holes in the MIR
effects catalog (`rustix::*`, `nix::*`, `std::os::*`, `<File as io::Write>`,
`InlineAsm`). Following a Carbon architectural review, this RFC records the
accepted `2.4.0` design:

1. **Parent-confined final-entry operations & symlink bug fixes (`#255`):**
   - Split confinement into `resolve_confined` (follow target, reject empty
     paths and dangling/escaping symlinks via `symlink_metadata`) vs.
     `resolve_confined_entry` (confine parent inside `root`, reject empty
     paths, `.`, and trailing `/` / `/.`, and act on the final directory entry
     without following a final symlink).
   - Route `symlink_metadata` (when not `.` or trailing `/`), `WriteDir::{stage, write, remove_file}`,
     `StagedWrite::commit`, `WriteDir::commit_all`, and
     `PublishStorage::{write_temp, sync_temp, rename}` through
     `resolve_confined_entry`.
   - Replace `target.is_dir()` (which follows symlinks via `stat`) with
     `is_real_dir` (`symlink_metadata` `lstat`) so staging/renaming over a
     symlink-to-dir replaces the symlink cleanly without probing outside `root`.
   - Add `WriteDir::remove_file` (unlinking the final entry without following it).
2. **Startup-minted single-input stream capability `tauten::cap::ReadStream` (`#255`):**
   - Add `ReadStream::{open, stdin, open_or_stdin}` (startup-only minters in
     `TAU-S050`), `ReadStream::from_bytes` (under `#[cfg(any(test, feature = "test-support"))]`,
     forbidden in production by `TAU-S051`), `label`, `read_bounded`,
     `read_to_string_bounded`, and `impl io::Read`.
   - Opens paths directly without `canonicalize` (rejecting directories via
     `metadata().is_dir()`), supporting `-`, `/dev/stdin`, `/dev/fd/N`, FIFOs,
     and user-named CLI files while carrying `EFF_FS_READ` only (never `EFF_FS_WRITE`).
3. **Effects & ambient soundness: trait-impl normalization, `rustix`/`nix`/`std::os`, and `InlineAsm` (`#256`):**
   - Normalize `<SelfTy as TraitPath>::method` callees in `effects.rs` and
     `startup.rs` so `std::os::*::fs::FileExt`, `std::io::{Read, BufRead, Write, Seek}`
     on `File` / `TcpStream` / `UnixStream`, and `tokio::io::AsyncRead/Write` are
     classified uniformly while preserving `#251` (pure `MetadataExt`,
     `PermissionsExt`, `FileTypeExt`, `OpenOptionsExt`, `DirEntryExt`, `DirBuilderExt`;
     non-ambient open-handle ops `FileExt::*`, `rustix::fs::fsync`, `CommandExt::exec`).
   - Add `rustix::*`, `nix::*`, and `std::os::*` (`fs`, `net`, `process`, `fd`)
     to both `effects.rs` and `startup.rs` `strict_ambient`, excluding pure
     value/bitflag types (`Errno`, `OFlags`, `Mode`, `AtFlags`, `SocketAddr`, etc.).
   - Classify `UnsafeKind::InlineAsm` as `EFF_FFI | EFF_UNSAFE`.
4. **Declarative `[effects.extern]` & honest unmodeled visibility (`#256`):**
   - Add `[effects.extern]` in `tauten.v2.toml` accepting either
     `["fs.read", "fs.write"]` or `{ effects = [...], ambient = true, suggest = "..." }`,
     with longest-prefix specificity (allowing `= []` carve-outs under broader globs),
     never stripping `EFF_UNSAFE`/`EFF_FFI`, and emitting `TAU-E003` on unknown
     effect names.
   - Record `EffectsReport.unmodeled_external_in_pure` (informational in
     `cargo tauten effects` and `--json`, zero noisy warnings in `check`).
5. **Interior-mutability & blocking disqualification in `ADV-PURE-LEAN` (`#256`):**
   - Disqualify functions whose signature types transitively contain raw pointers
     or interior-mutability/synchronization primitives (`UnsafeCell`, `Cell`,
     `RefCell`, `Atomic*`, `std::sync::*` except `Arc`/`Weak`, `parking_lot::*`,
     `lock_api::*`, `tokio::sync::*`, `dashmap::*`, `arc_swap::*`, etc.) or whose
     calls transitively invoke them or `std::thread::*`.

## Proof Obligations

- `tauten-analyzer-kernel` (`16/16` calibrated claims in `proofs/V2Proofs/Analyzer.lean`)
  is unchanged; existing proofs and calibration continue to pass with zero
  extra axioms.
- `#255` is verified by real filesystem tests covering in-tree symlinks,
  dangling symlinks, escaping symlinks, symlinks-to-directories, trailing
  slashes, empty paths, named FIFOs, and anonymous pipes via `/dev/fd`.
- `#256` is verified by unit tests and end-to-end MIR tests covering `rustix`,
  `FileExt::read_at`/`write_at`, `<File as io::Write>`, `[effects.extern]`
  carve-outs + `TAU-E003`, `unmodeled_external_in_pure`, and `ADV-PURE-LEAN`
  interior-mutability filtering.

## Decision Log

- **2026-12-30 (accepted under owner delegation):** Groomed via Carbon review;
  versioned as `2.4.0` (new public `ReadStream` capability, `WriteDir::remove_file`,
  `[effects.extern]` schema, and `TAU-E003`).
