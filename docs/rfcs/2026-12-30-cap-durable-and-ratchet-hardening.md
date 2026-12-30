---
rfc: "2026-12-30-cap-durable-and-ratchet-hardening"
title: "Adopter hardening from 2.2 burn-downs: atomic WriteDir, real PublishStorage, Subprocess::command, coherent ambient I/O, shrink-only --write-ratchet, and auditable advise"
status: accepted
implementation: complete
authors:
  - owner
  - neon
created: 2026-12-30
updated: 2026-12-30
issue: "https://github.com/tauten-dev/tauten/issues/247"
milestone: "2.3.0"
supersedes: []
superseded_by: []
blocked_on: []
---

# RFC: Adopter hardening from 2.2 burn-downs (`2.3.0`)

## Summary

Early 2.2.0 "Road to Valhalla" burn-downs across adopting CLI and editor
repositories surfaced eight concrete gaps and bugs (`#247`–`#254`). This RFC
records the accepted 2.3.0 design for all eight:

1. **Truly atomic `WriteDir::write` & complete CLI capability operations (`#247`, `#248`):**
   - Preserve `io::ErrorKind` in `CapError::Io { kind, message }` + add
     `CapError::TooLarge { limit, path }` and `CapError::io_kind()`.
   - Add `FileId` (Unix `(dev, ino)`), `FileInfo`, `read_stream_bounded`,
     `ReadDir::{resolve, metadata, symlink_metadata, exists, read_bounded, read_to_string_bounded}`,
     `WriteDir::open_existing`, truly atomic `WriteDir::write`, multi-file
     `StagedWrite` / `WriteDir::stage` / `WriteDir::commit_all`, and
     `impl PublishStorage for WriteDir`.
2. **Composable `Subprocess` builder (`#253`):**
   - Add `Subprocess::command(&self, impl AsRef<OsStr>) -> Result<Command, CapError>`,
     `Subprocess::any()` (recognized as a startup minter in `TAU-S050`), and
     `Subprocess::run_os`.
3. **Coherent ambient I/O vs. open-handle operations (`#249`, `#251`):**
   - Add `std::path::Path::{exists, try_exists, is_file, is_dir, is_symlink, metadata, symlink_metadata, read_dir, read_link, canonicalize}`
     to both `effects` (`fs.read`) and `strict_ambient` (`TAU-S050`).
   - Exclude pure value accessors and unexecuted builders (`Metadata::*`,
     `FileType::*`, `Permissions::*`, `FileTimes::*`, `DirEntry::{path, file_name}`,
     `OpenOptions::*` except `open`, `DirBuilder::*` except `create`) from both
     `effects` and `strict_ambient`.
   - Exclude operations on already-open `File` / `DirEntry` handles from
     `strict_ambient` while keeping real I/O (`File::sync_all`, etc.) in `effects`.
4. **Enforced shrink-only `--write-ratchet` (`#252`):**
   - Route `--write-ratchet` across `modules`, `startup`, `persisted`, and
     `structure` through Lean-proved `tauten_analyzer_kernel::ratchet_check`:
     if the file already exists and any entry would rise or be added, leave the
     file untouched, list every worsened/new entry, and exit non-zero unless
     `--allow-increase` is explicitly passed.
5. **Tightened & auditable `cargo tauten advise` (`#250`, `#254`):**
   - Add `[advise.accepted]` (`rule` + `reason`) with accepted counts and stale
     acceptance reporting.
   - Tighten `ADV-PURE-LEAN` (skip `allowed_deps = []` and already-extracted
     proof crates; focus on functions with contracts or non-trivial pure logic
     not yet contracted/extracted), `ADV-STAMPED` (drop `version`/`seq` and
     deserialized wire DTOs), `ADV-REFINED` (drop `_ms`/`_bytes`/`version`
     unless a validator method exists), and `ADV-POOL` (require active slot
     insert/remove operations).

## Proof Obligations

- `#252` reuses the already Lean-proved `tauten_analyzer_kernel::ratchet_check`
  and `ratchet_ok` (`16/16` calibrated claims in `proofs/V2Proofs/Analyzer.lean`).
  No new kernel function is required; shell wiring is covered by integration
  tests confirming non-zero refusal on growth and file preservation.
- `#249` / `#251` update the `compiler-mir` ambient/effect catalog in
  `effects.rs` and `startup.rs` with positive and negative fixture tests.
- `#250` / `#254` stay strictly advisory (`heuristic`, exit `0`).

## Decision Log

- **2026-12-30 (accepted under owner delegation):** Owner directed triage,
  grooming, and immediate implementation of `#247`–`#254` for `2.3.0`.
