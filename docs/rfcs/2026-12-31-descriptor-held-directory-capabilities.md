---
rfc: "2026-12-31-descriptor-held-directory-capabilities"
title: "Descriptor-held Unix directory capabilities (ReadDirFd, WriteDirFd, EntryName, DirFdError)"
status: accepted
implementation: complete
authors:
  - owner
  - neon
  - carbon
created: 2026-12-31
updated: 2026-12-31
issue: "https://github.com/tauten-dev/tauten/issues/261"
milestone: "2.8.0"
supersedes: []
superseded_by: []
blocked_on: []
---

# RFC: Descriptor-held Unix directory capabilities (`2.8.0`)

## Summary

Milestone `2.8.0` closes `#261` by adding Unix descriptor-held directory
capabilities (`#[cfg(unix)]`) under `tauten::cap` backed by `OwnedFd` and safe
`rustix::fs` while preserving `#![forbid(unsafe_code)]` on `crates/tauten`:

- **`EntryName`**: validated single-component Unix filename (non-empty, not `.`
  or `..`, contains neither `/` nor `\0`, preserves arbitrary non-UTF-8 Unix
  byte sequences via `OsString`). Every `*at` entry method takes `&EntryName`
  so callers cannot smuggle path traversal or absolute paths into single-entry
  descriptor operations.
- **`DirFdError` (`#[non_exhaustive]`)**: preserves the raw OS `io::Error`
  (including `raw_os_error()` for `EXDEV`, `EEXIST`, `EACCES`, `ELOOP`,
  `ENOTEMPTY`, `EISDIR`, `ENOTDIR`, `ENOSYS`, `ENOENT`) alongside
  `InvalidEntryName(String)` and `PathEscape(String)`, with `From<DirFdError> for io::Error`.
- **`DirStat`**: compact `Copy` metadata struct returned by `stat()` (`fstat`)
  and `lstat()` (`statat` with `SYMLINK_NOFOLLOW`), exposing `dev`, `ino`,
  `mode`, `len`, `nlink`, `mtime`, `blocks`, `is_file`, `is_dir`, `is_symlink`.
- **`ReadDirFd`** (`Clone + Send + Sync + Debug`, `AsFd`, backed by
  `Arc<OwnedFd>`):
  - Startup-only root minters (`TAU-S050`, `EFF_FS_READ`):
    - `ReadDirFd::open(path)` (`O_RDONLY | O_DIRECTORY | O_CLOEXEC`, falling
      back on `EACCES` to Linux `O_PATH | O_DIRECTORY | O_CLOEXEC` so `0711`
      search-only directories work without listing permission).
    - `ReadDirFd::open_search(path)` (Linux `O_PATH | O_DIRECTORY | O_CLOEXEC`,
      non-Linux Unix fallback `O_RDONLY | O_DIRECTORY | O_CLOEXEC`) for root
      anchors such as `/` that are traversed rather than listed.
  - Child narrowing (NOT startup-only; operates on an already-held capability):
    - `open_dir(&self, name: &EntryName) -> Result<ReadDirFd, DirFdError>`
      (`O_NOFOLLOW`, `EACCES` -> `O_PATH` fallback on Linux).
    - `open_dir_rel(&self, rel: impl AsRef<Path>) -> Result<ReadDirFd, DirFdError>`
      (validates relative path with no `/` prefix or `..`; Linux `openat2` with
      `RESOLVE_BENEATH`, component-wise `O_NOFOLLOW` walk on non-Linux Unix).
  - Read operations (`EFF_FS_READ`):
    - `open_file(&self, name: &EntryName) -> Result<File, DirFdError>`
      (`O_RDONLY | O_NOFOLLOW | O_NONBLOCK | O_CLOEXEC` + `fstat` guard
      rejecting directories with `EISDIR` and FIFOs/special files with `EINVAL`).
    - `open_file_raw(&self, name: &EntryName) -> Result<OwnedFd, DirFdError>`
      (`O_RDONLY | O_NOFOLLOW | O_CLOEXEC`).
    - `stat(&self) -> Result<DirStat, DirFdError>` (`fstat`).
    - `lstat(&self, name: &EntryName) -> Result<DirStat, DirFdError>`
      (`statat` with `SYMLINK_NOFOLLOW`).
    - `read_link(&self, name: &EntryName) -> Result<PathBuf, DirFdError>`
      (`readlinkat`).
    - `read_dir(&self) -> Result<Vec<EntryName>, DirFdError>` (sorted entries
      excluding `.` and `..`; maps `EBADF` on `O_PATH` handles to `EACCES`).
    - `#[cfg(target_os = "linux")] open_beneath(&self, rel: impl AsRef<Path>, flags: OpenBeneathFlags) -> Result<OwnedFd, DirFdError>`
      (safe `openat2` wrapper with `RESOLVE_BENEATH` and optional `NO_SYMLINKS`
      / `NO_XDEV` without leaking `rustix` types into `tauten`'s public API).
- **`WriteDirFd`** (`Clone + Send + Sync + Debug`, `AsFd`, backed by
  `Arc<OwnedFd>`):
  - Startup-only root minters (`TAU-S050`, `EFF_FS_WRITE | EFF_FS_READ`):
    `WriteDirFd::open(path)` and `WriteDirFd::open_search(path)`.
  - Zero-effect read narrowing: `as_read_dir(&self) -> ReadDirFd` (`0` effect,
    non-startup) and `as_fd(&self) -> BorrowedFd<'_>` (`0` effect).
  - Child narrowing (non-startup, `EFF_FS_READ`): `open_dir(&self, name)` and
    `open_dir_rel(&self, rel)`.
  - Read operations delegated to `as_read_dir()` (`EFF_FS_READ`).
  - Write operations (`EFF_FS_WRITE`):
    - `create_file_new(&self, name: &EntryName, mode: u32) -> Result<File, DirFdError>`
      (`O_RDWR | O_CREAT | O_EXCL | O_NOFOLLOW | O_CLOEXEC`).
    - `mkdir(&self, name: &EntryName, mode: u32)` (`mkdirat`).
    - `rmdir(&self, name: &EntryName)` (`unlinkat` + `REMOVEDIR`).
    - `unlink(&self, name: &EntryName)` (`unlinkat`).
    - `symlink(&self, target: impl AsRef<Path>, name: &EntryName)` (`symlinkat`).
    - `link_to(&self, name: &EntryName, dst_dir: &WriteDirFd, dst_name: &EntryName)` (`linkat`).
    - `rename_to(&self, name: &EntryName, dst_dir: &WriteDirFd, dst_name: &EntryName)` (`renameat`).
    - `#[cfg(target_os = "linux")] rename_noreplace_to(...)` (`renameat_with` + `NOREPLACE`).
    - `#[cfg(target_os = "linux")] rename_exchange_to(...)` (`renameat_with` + `EXCHANGE`).
    - `set_mode(&self, mode: u32)` (`fchmod`).
    - `sync(&self)` (`fsync`).

## Analyzer Integration (`tauten-analyzer`)

- **`startup.rs` (`CAPABILITY_MINTERS`, `TAU-S050`):**
  - `ReadDirFd::open`, `ReadDirFd::open_search`, `WriteDirFd::open`,
    `WriteDirFd::open_search` are startup-only root minters.
  - Child narrowing (`open_dir`, `open_dir_rel`), `as_read_dir`, `as_fd`, and
    all `*at` operations on a held `ReadDirFd` / `WriteDirFd` are NOT startup
    minters and NOT ambient.
- **`effects.rs` (`TAU-E001`):**
  - `ReadDirFd::as_fd` / `WriteDirFd::{as_fd, as_read_dir}` / `EntryName::*` /
    `DirStat::*` / `DirFdError::*` / `OpenBeneathFlags::*`: `0` effect.
  - `ReadDirFd` operations (including `open`, `open_search`, `open_dir`,
    `open_dir_rel`, `open_file`, `stat`, `lstat`, `read_link`, `read_dir`,
    `open_beneath`) and `WriteDirFd` read methods: `EFF_FS_READ`.
  - `WriteDirFd` root minters (`open`, `open_search`) and write methods
    (`create_file_new`, `mkdir`, `rmdir`, `unlink`, `symlink`, `link_to`,
    `rename_to`, `rename_noreplace_to`, `rename_exchange_to`, `set_mode`,
    `sync`): `EFF_FS_WRITE`.
  - `classify_capability_adt`: `ReadDirFd` -> `EFF_FS_READ`; `WriteDirFd` ->
    `EFF_FS_WRITE | EFF_FS_READ` (catches closure captures & `dyn` hiding via
    Lean-proved `tauten-analyzer-kernel`).

## Proof & Test Obligations

- No new Lean kernel logic is needed; capability capture & effect propagation
  reuse Lean-proved `tauten-analyzer-kernel` (`22` theorems, `19/19` claims).
- `#![forbid(unsafe_code)]` remains enforced on `crates/tauten`.
- Unix integration tests verify:
  1. **Planted rename test (`#261` Acceptance #3):** replacing the directory's
     path via `rename` after opening `ReadDirFd` / `WriteDirFd` does NOT
     redirect subsequent `open_file` / `lstat` / `create_file_new` / `read_dir`
     operations on the held descriptor.
  2. Single-component `EntryName` validation rejects `""`, `"."`, `".."`,
     `"a/b"`, `"/abs"`, and embedded `\0`, while accepting valid non-UTF-8
     Unix names.
  3. Raw `errno` preservation (`EEXIST`, `ENOENT`, `ELOOP`, `ENOTEMPTY`,
     `EISDIR`, `EINVAL` on FIFO).
  4. `0711` search-only directory traversal via `O_PATH` fallback (`open_dir` +
     `open_file` succeed; `read_dir` returns `EACCES`).
  5. Cross-directory `link_to`, `rename_to`, Linux `rename_noreplace_to`,
     `rename_exchange_to`, and `open_beneath` (`RESOLVE_BENEATH` blocks `..`
     and symlink escape with `EXDEV`/`ELOOP`).
  6. Analyzer tests verify `TAU-S050` on root minters outside startup, clean
     child `open_dir` / `*at` ops inside non-startup `fs.read`/`fs.write`
     components, and `TAU-E001` on pure components calling or capturing
     `ReadDirFd`/`WriteDirFd`.

## Decision Log

- **2026-12-31 (accepted under owner delegation):** Reconciled Gripsack's
  `RealFs`/`Files`/`Root` and Strop's `cap/files.rs` into one minimal Unix
  `ReadDirFd`/`WriteDirFd` surface keeping `#![forbid(unsafe_code)]` via
  `rustix` `fs` feature.
