---
rfc: "2026-12-31-staged-permissions-and-descriptor-at-calls"
title: "Preserve file permissions in WriteDir::stage, normalize <impl T> value types, distinguish held-fd *at calls from CWD/abs-path, and classify process identity under env"
status: accepted
implementation: complete
authors:
  - owner
  - neon
created: 2026-12-31
updated: 2026-12-31
issue: "https://github.com/tauten-dev/tauten/issues/257"
milestone: "2.5.0"
supersedes: []
superseded_by: []
blocked_on: []
---

# RFC: Staged permissions & descriptor-relative `*at` classification (`2.5.0`)

## Summary

Adopter adoption of `v2.4.0` in Tympan (`#257`), Gripsack (`#258`), and Strop
(`#258#issuecomment-8235906980`) surfaced two focused issues resolved in `2.5.0`:

1. **Preserve permissions on staged writes (`#257`):**
   - `WriteDir::stage` inspects `fs::symlink_metadata(&target)` without
     following symlinks. When an existing regular file (`file_type().is_file()`)
     is being replaced, the temp file is created with mode `0o600` on Unix
     (eliminating any wider-permission window while writing), receives the
     target's `Permissions` via `file.set_permissions(...)` on the open handle
     before `sync_all()`, and is atomically renamed into place.
   - Brand-new files and symlink replacements keep standard umask-respecting
     defaults.
   - Added `WriteDir::stage_with_permissions(rel, bytes, perms)` (always
     creating as `0o600` on Unix first before applying `perms` and `sync_all`)
     and `StagedWrite::set_permissions(&self, perms)` for callers that need an
     explicit mode before `commit()`.
2. **Coherent `<impl T>` normalization, held-fd `*at` vs. `CWD`/abs-path, and `env` process identity (`#258`):**
   - Normalize `rustc` inherent-impl MIR paths (`...::<impl T>::method` ->
     `T::method`) uniformly across `effects.rs` and `startup.rs` so `FileType::is_file`,
     `XattrFlags::empty`, and every `bitflags!` / value-type inherent method is
     recognized as pure (`0` effects, non-ambient).
   - Treat descriptor-relative `*at` calls (`openat`, `statat`, `statx`,
     `mkdirat`, `unlinkat`, `renameat`, `renameat_with`, `linkat`, `symlinkat`,
     `readlinkat`, `chmodat`, `chownat`, `utimensat`, `accessat`, `faccessat`,
     `mknodat`, `mkfifoat`, `fstatat`, `fchmodat`, `fchownat`, `RawDir`) as
     capability-handle operations (`fs.read` / `fs.write` in `TAU-E001`, NOT
     ambient by themselves in `TAU-S050`).
   - In `tauten-driver/src/extract.rs`, detect ambient uses of `CWD` /
     `AT_FDCWD` (both unevaluated `::CWD`/`::AT_FDCWD` constants and
     const-evaluated negative `BorrowedFd` scalars) and `*at` calls given an
     absolute string literal starting with `/`, emitting synthetic ambient call
     edges (`rustix::fs::CWD` / `rustix::fs::at_absolute_path`) caught by
     `TAU-S050` outside `#[tauten::startup]`.
   - Reclassify read-only process identity/info syscalls (`geteuid`, `getuid`,
     `getegid`, `getgid`, `getpid`, `getppid`, `getpgrp`, `getsid`, `getgroups`,
     `getresuid`, `getresgid`, `uname`, `std::process::id`,
     `std::os::unix::process::parent_id`) from `EFF_PROCESS` to `EFF_ENV` while
     keeping them ambient under `strict_ambient` (`TAU-S050`).

## Proof Obligations

- `tauten-analyzer-kernel` (`16/16` calibrated claims in `proofs/V2Proofs/Analyzer.lean`)
  is unchanged; existing proofs and calibration continue to pass with standard
  3 axioms only.
- `#257` is verified by Unix filesystem tests checking `0600` preservation,
  `0755` preservation, symlink replacement (not copying `0777`), `stage_with_permissions`,
  and `StagedWrite::set_permissions`.
- `#258` is verified by unit and end-to-end MIR tests covering `<impl rustix::fs::FileType>::is_file`,
  `<impl rustix::fs::XattrFlags>::empty`, held-fd `*at` vs. `CWD` & absolute-path
  `*at`, and `geteuid` under `effects = ["env"]`.

## Decision Log

- **2026-12-31 (accepted under owner delegation):** Triaged `#257` and `#258`
  into milestone `2.5.0` (SemVer minor bump for `stage_with_permissions` and
  `StagedWrite::set_permissions`).
