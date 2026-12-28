# Durable Single-File Publication Mapping (`#13`)

Mapping two real single-file publication paths onto `tauten::durable::PublishStorage`
(`write_temp` -> `sync_temp` -> `rename` -> `sync_dir`):

## 1. Gripsack staged record publication (`gripsack-host` / `Protocol/Publication.lean`)

| Step | Gripsack operation | `PublishStorage` command | Durability promise |
|---|---|---|---|
| Stage bytes | Write staged manifest/generation record to sibling temp file | `write_temp(tmp, bytes)` | Volatile until `sync_temp`; partial write never touches live path |
| Flush payload | `File::sync_all()` on staged temp file | `sync_temp(tmp)` | Bytes durable on disk before visibility; prevents zero-length/short-prefix live file on power loss |
| Atomic switch | POSIX `rename(tmp, target)` | `rename(tmp, target)` | Live readers observe either old complete record or new complete record (never torn) |
| Persist directory entry | `fsync` parent directory fd | `sync_dir()` | Replacement order is durable across crash-restart |

**What does NOT fit a single-file trait:** multi-file generation directory activation
(symlink swap across a tree of installed binaries). Those stay local to `gripsack-host`;
single-file metadata/lock/state records fit `publish_atomic` directly.

## 2. Writfold atomic KB record write (`writfold-kb` / `writfold-runtime`)

| Step | Writfold operation | `PublishStorage` command | Durability promise |
|---|---|---|---|
| Stage JSON/TOML | Write serialized KB artifact to `.tmp` in target dir | `write_temp(tmp, bytes)` | No partial JSON visible to concurrent readers |
| Flush | `sync_all()` | `sync_temp(tmp)` | Payload durable before rename |
| Replace | `rename(tmp, final)` | `rename(tmp, final)` | Single atomic inode swap |
| Persist dir | `sync_dir()` | `sync_dir()` | Survives crash immediately after acknowledgement |

**What does NOT fit:** SQLite WAL transactions in `writfold-kb` (owned by SQLite's own
page cache / WAL durability engine).

## Scope decision (`#13` triage)

Both adopters' single-file atomic metadata/record writes fit the 4-command
`PublishStorage` boundary cleanly; multi-file tree swaps and SQLite stay local.
`FakeFs` (world-owned operation log + planned failure injection) plus
`SharedManualClock` (interior-mutable `&self` advance) are shipped in
`tauten::durable`, with conformance tests catching all three planted faults:
`publish-before-sync`, `missing-dir-sync`, and `failure-reported-as-success`.
Full multi-world crash-image `SimFs` / `DirLock` remains out of scope (`#17`).
