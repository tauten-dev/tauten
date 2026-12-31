//! Unforgeable narrow capabilities (`#214`, `#247`, `#248`, `#253`, Sovel `A50` / `A54` / `A62`).
//!
//! Instead of passing a universal `Authority` god-object across components,
//! `#[tauten::startup]` mints resource-scoped capabilities and passes only the
//! narrowest handle each component needs:
//! - [`ReadDir`] / [`WriteDir`]: rooted filesystem directories that reject
//!   `..` path traversal and absolute escapes, offer bounded reads, metadata &
//!   file identity, truly atomic writes, multi-file [`StagedWrite`] commits,
//!   and a real [`crate::durable::PublishStorage`] implementation.
//! - [`HttpEndpoint`]: origin-pinned HTTP capability with explicit redirect
//!   policy (`Sovel A54` — blocks cross-origin redirect / credential leaks).
//! - [`WallClock`] / [`MonotonicClock`]: distinct wall vs. monotonic clocks.
//! - [`Subprocess`]: explicit executable allowlist (or explicitly audited
//!   [`Subprocess::any`]) exposing a composable [`Subprocess::command`] builder.
//! - [`testing`]: deterministic fakes (`ManualClock`, `FakeEnv`) gated behind
//!   `#[cfg(any(test, feature = "test-support"))]` (`Sovel A50`).

use std::collections::{BTreeMap, BTreeSet};
use std::ffi::{OsStr, OsString};
use std::fmt;
use std::fs::{self, File, OpenOptions};
use std::io::{self, Read as _, Write as _};
use std::path::{Component, Path, PathBuf};
use std::process::{Command, Output};
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant, SystemTime};

#[cfg(unix)]
use std::os::unix::fs::{MetadataExt as _, OpenOptionsExt as _};

#[cfg(all(target_os = "linux", feature = "dir-fd"))]
pub use crate::dir_fd::OpenBeneathFlags;
#[cfg(all(unix, feature = "dir-fd"))]
pub use crate::dir_fd::{DirFdError, DirStat, EntryName, ReadDirFd, WriteDirFd};

use crate::durable::{PublishStorage, StorageError};

static STAGE_COUNTER: AtomicU64 = AtomicU64::new(0);

/// Error returned when a narrow capability rejects an out-of-scope or failed operation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CapError {
    /// Relative path attempted to escape the rooted directory (`..` or root).
    PathEscape(String),
    /// URL or redirect violated the endpoint's origin / redirect policy (`A54`).
    PolicyDenied(String),
    /// Program was not in the `Subprocess` allowlist.
    ProgramNotAllowed(String),
    /// File or stream exceeded the caller's explicit byte limit (`#247`).
    TooLarge { limit: u64, path: String },
    /// Underlying OS I/O error, preserving [`io::ErrorKind`] (`#247`).
    Io {
        kind: io::ErrorKind,
        message: String,
    },
}

impl CapError {
    /// Return the underlying [`io::ErrorKind`] when this error originated from OS I/O.
    pub const fn io_kind(&self) -> Option<io::ErrorKind> {
        match self {
            Self::Io { kind, .. } => Some(*kind),
            _ => None,
        }
    }
}

impl std::fmt::Display for CapError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::PathEscape(p) => write!(f, "path escapes capability root: {p}"),
            Self::PolicyDenied(msg) => write!(f, "capability policy denied: {msg}"),
            Self::ProgramNotAllowed(p) => write!(f, "subprocess program not allowed: {p}"),
            Self::TooLarge { limit, path } => {
                write!(f, "input `{path}` exceeds limit of {limit} bytes")
            }
            Self::Io { kind, message } => write!(f, "i/o error ({kind:?}): {message}"),
        }
    }
}

impl std::error::Error for CapError {}

impl From<io::Error> for CapError {
    fn from(e: io::Error) -> Self {
        Self::Io {
            kind: e.kind(),
            message: e.to_string(),
        }
    }
}

/// Opaque comparable file identity (`(dev, ino)` on Unix) for checking whether
/// two paths refer to the same underlying file (`#247`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FileId {
    #[cfg(unix)]
    dev: u64,
    #[cfg(unix)]
    ino: u64,
    #[cfg(not(unix))]
    _unsupported: (),
}

/// Compact metadata summary returned by [`ReadDir::metadata`] and [`WriteDir::metadata`] (`#247`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FileInfo {
    pub is_file: bool,
    pub is_dir: bool,
    pub is_symlink: bool,
    pub len: u64,
    /// Comparable underlying file identity on Unix (`None` on non-Unix).
    pub id: Option<FileId>,
}

fn file_info_from_meta(meta: &fs::Metadata) -> FileInfo {
    #[cfg(unix)]
    let id = Some(FileId {
        dev: meta.dev(),
        ino: meta.ino(),
    });
    #[cfg(not(unix))]
    let id = None;
    FileInfo {
        is_file: meta.is_file(),
        is_dir: meta.is_dir(),
        is_symlink: meta.file_type().is_symlink(),
        len: meta.len(),
        id,
    }
}

/// Read up to `max_bytes` from any [`io::Read`] stream (files, pipes, FIFOs,
/// `/dev/stdin`), returning [`CapError::TooLarge`] if more than `max_bytes` are
/// available (`#247`).
pub fn read_stream_bounded<R: io::Read>(
    reader: R,
    max_bytes: u64,
    label: impl Into<String>,
) -> Result<Vec<u8>, CapError> {
    let cap_plus_one = max_bytes.saturating_add(1);
    let mut buf = Vec::new();
    reader.take(cap_plus_one).read_to_end(&mut buf)?;
    if (buf.len() as u64) > max_bytes {
        return Err(CapError::TooLarge {
            limit: max_bytes,
            path: label.into(),
        });
    }
    Ok(buf)
}

fn has_trailing_dir_indicator(rel: &Path) -> bool {
    let s = rel.as_os_str().to_string_lossy();
    s.ends_with('/')
        || s.ends_with(std::path::MAIN_SEPARATOR)
        || matches!(rel.components().next_back(), Some(Component::CurDir))
}

/// True iff `path` is a real directory on disk (does NOT follow symlinks, `#255`).
fn is_real_dir(path: &Path) -> bool {
    fs::symlink_metadata(path).is_ok_and(|m| m.file_type().is_dir())
}

/// Parse `rel` into clean `Component::Normal` segments, rejecting empty paths,
/// absolute paths, Windows prefixes, and `..` parent traversals (`#255`).
fn clean_relative_segments(rel: &Path) -> Result<Vec<OsString>, CapError> {
    if rel.as_os_str().is_empty() {
        return Err(CapError::Io {
            kind: io::ErrorKind::InvalidInput,
            message: "empty relative path".into(),
        });
    }
    if rel.is_absolute() {
        return Err(CapError::PathEscape(rel.display().to_string()));
    }
    let mut segs = Vec::new();
    for comp in rel.components() {
        match comp {
            Component::Normal(seg) => segs.push(seg.to_os_string()),
            Component::CurDir => {}
            Component::ParentDir | Component::RootDir | Component::Prefix(_) => {
                return Err(CapError::PathEscape(rel.display().to_string()));
            }
        }
    }
    Ok(segs)
}

/// Resolve `rel` safely inside `root` (following the final target), rejecting
/// empty paths, absolute paths, prefixes, parent traversal (`..`), dangling
/// symlinks, and symlink escapes outside `root` (`#255`).
fn resolve_confined(root: &Path, rel: &Path) -> Result<PathBuf, CapError> {
    let segs = clean_relative_segments(rel)?;
    if segs.is_empty() {
        return Ok(root.to_path_buf());
    }

    let mut joined = root.to_path_buf();
    for s in &segs {
        joined.push(s);
    }
    // Use `symlink_metadata` (not `Path::exists`) so dangling symlinks are never
    // skipped and leaked as uncanonicalized paths (`#255`).
    match fs::symlink_metadata(&joined) {
        Ok(_) => {
            let canon = fs::canonicalize(&joined)?;
            if !canon.starts_with(root) {
                return Err(CapError::PathEscape(rel.display().to_string()));
            }
            return Ok(canon);
        }
        Err(e) if e.kind() == io::ErrorKind::NotFound => {}
        Err(e) => return Err(CapError::from(e)),
    }

    // Target entry does not exist on disk yet. Walk upward to the closest
    // existing on-disk ancestor via `symlink_metadata`, canonicalize it,
    // verify confinement inside `root`, and re-join the remaining suffix.
    for split in (0..segs.len()).rev() {
        let mut prefix = root.to_path_buf();
        for s in &segs[..split] {
            prefix.push(s);
        }
        match fs::symlink_metadata(&prefix) {
            Ok(_) => {
                let mut canon = fs::canonicalize(&prefix)?;
                if !canon.starts_with(root) {
                    return Err(CapError::PathEscape(rel.display().to_string()));
                }
                for s in &segs[split..] {
                    canon.push(s);
                }
                return Ok(canon);
            }
            Err(e) if e.kind() == io::ErrorKind::NotFound => continue,
            Err(e) => return Err(CapError::from(e)),
        }
    }
    Ok(joined)
}

/// Resolve and confine the **parent** of `rel` inside `root`, returning
/// `(confined_parent, final_entry_name)` without following a symlink at the
/// final component (`#255`).
///
/// Rejects empty paths (`InvalidInput`), `"."` and trailing `/` or `/.`
/// (`IsADirectory`), and any path escape in `rel` or its parent (`PathEscape`).
fn resolve_confined_entry(root: &Path, rel: &Path) -> Result<(PathBuf, OsString), CapError> {
    let segs = clean_relative_segments(rel)?;
    if segs.is_empty() || has_trailing_dir_indicator(rel) {
        return Err(CapError::Io {
            kind: io::ErrorKind::IsADirectory,
            message: format!("expected file entry path, not directory: {}", rel.display()),
        });
    }
    let (entry_name, parent_segs) = segs
        .split_last()
        .expect("non-empty segments guaranteed above");
    let parent = if parent_segs.is_empty() {
        root.to_path_buf()
    } else {
        let mut parent_rel = PathBuf::new();
        for s in parent_segs {
            parent_rel.push(s);
        }
        resolve_confined(root, &parent_rel)?
    };
    Ok((parent, entry_name.clone()))
}

fn ensure_confined_parent_dir(root: &Path, parent_dir: &Path) -> Result<PathBuf, CapError> {
    fs::create_dir_all(parent_dir)?;
    let canon = fs::canonicalize(parent_dir)?;
    if !canon.starts_with(root) {
        return Err(CapError::PathEscape(parent_dir.display().to_string()));
    }
    Ok(canon)
}

fn sync_dir_path(dir: &Path) -> Result<(), CapError> {
    #[cfg(unix)]
    {
        let d = File::open(dir)?;
        d.sync_all()?;
    }
    #[cfg(not(unix))]
    {
        let _ = dir;
    }
    Ok(())
}

/// A written and `fsync`'d temporary file staged for atomic publication (`#247`, `#248`).
///
/// Dropping a `StagedWrite` before [`StagedWrite::commit`] (or
/// [`WriteDir::commit_all`]) automatically removes the temporary file without
/// touching the target.
#[derive(Debug)]
pub struct StagedWrite {
    temp_path: PathBuf,
    target_path: PathBuf,
    parent_dir: PathBuf,
    committed: bool,
}

impl StagedWrite {
    /// Final target path inside the capability root.
    pub fn target(&self) -> &Path {
        &self.target_path
    }

    /// Set explicit permissions on the staged temporary file before
    /// [`StagedWrite::commit`] / [`WriteDir::commit_all`] (`#257`).
    ///
    /// Fails with `io::ErrorKind::InvalidInput` if already committed.
    pub fn set_permissions(&self, perms: fs::Permissions) -> Result<(), CapError> {
        if self.committed {
            return Err(CapError::Io {
                kind: io::ErrorKind::InvalidInput,
                message: "cannot set permissions on an already-committed StagedWrite".into(),
            });
        }
        fs::set_permissions(&self.temp_path, perms)?;
        Ok(())
    }

    /// Atomically publish this staged file (rename into place, then `fsync` parent directory).
    pub fn commit(mut self) -> Result<(), CapError> {
        self.rename_into_place()?;
        sync_dir_path(&self.parent_dir)?;
        self.committed = true;
        Ok(())
    }

    fn rename_into_place(&mut self) -> Result<(), CapError> {
        if is_real_dir(&self.target_path) {
            let _ = fs::remove_file(&self.temp_path);
            self.committed = true;
            return Err(CapError::Io {
                kind: io::ErrorKind::IsADirectory,
                message: format!(
                    "refusing to overwrite directory target: {}",
                    self.target_path.display()
                ),
            });
        }
        if let Err(e) = fs::rename(&self.temp_path, &self.target_path) {
            let _ = fs::remove_file(&self.temp_path);
            self.committed = true;
            return Err(CapError::from(e));
        }
        Ok(())
    }
}

impl Drop for StagedWrite {
    fn drop(&mut self) {
        if !self.committed {
            let _ = fs::remove_file(&self.temp_path);
        }
    }
}

/// Read-only capability scoped to one canonicalized root directory.
#[derive(Debug, Clone)]
pub struct ReadDir {
    root: PathBuf,
}

impl ReadDir {
    /// Mint a read-only directory capability. Intended for `#[tauten::startup]`.
    pub fn open(root: impl AsRef<Path>) -> Result<Self, CapError> {
        let canon = fs::canonicalize(root.as_ref())?;
        if !canon.is_dir() {
            return Err(CapError::Io {
                kind: io::ErrorKind::NotADirectory,
                message: format!("not a directory: {}", canon.display()),
            });
        }
        Ok(Self { root: canon })
    }

    /// Root path of this capability.
    pub fn root(&self) -> &Path {
        &self.root
    }

    /// Resolve `rel` inside `self.root`, rejecting `..`, absolute paths, and symlink escapes (`#247`).
    pub fn resolve(&self, rel: impl AsRef<Path>) -> Result<PathBuf, CapError> {
        resolve_confined(&self.root, rel.as_ref())
    }

    /// Return file type, length, and comparable [`FileId`] (following symlinks confined in `self.root`, `#247`).
    pub fn metadata(&self, rel: impl AsRef<Path>) -> Result<FileInfo, CapError> {
        let path = resolve_confined(&self.root, rel.as_ref())?;
        Ok(file_info_from_meta(&fs::metadata(path)?))
    }

    /// Return symlink metadata without following the final symlink (`#247`, `#255`).
    ///
    /// Confines the parent directory inside `self.root` and calls `lstat` on
    /// the final entry so existing, dangling, and escaping symlinks inside
    /// `self.root` all report `is_symlink = true`. Paths ending with `/` or `.`
    /// resolve as confined directories instead.
    pub fn symlink_metadata(&self, rel: impl AsRef<Path>) -> Result<FileInfo, CapError> {
        let rel = rel.as_ref();
        if rel.as_os_str().is_empty() {
            return Err(CapError::Io {
                kind: io::ErrorKind::InvalidInput,
                message: "empty relative path".into(),
            });
        }
        if has_trailing_dir_indicator(rel) {
            let path = resolve_confined(&self.root, rel)?;
            let meta = fs::metadata(&path)?;
            if !meta.is_dir() {
                return Err(CapError::Io {
                    kind: io::ErrorKind::NotADirectory,
                    message: format!("not a directory: {}", rel.display()),
                });
            }
            return Ok(file_info_from_meta(&meta));
        }
        let (parent, name) = resolve_confined_entry(&self.root, rel)?;
        Ok(file_info_from_meta(&fs::symlink_metadata(
            parent.join(name),
        )?))
    }

    /// Whether `rel` exists inside `self.root` (following confined symlinks, `#247`, `#255`).
    ///
    /// Returns `Ok(false)` for missing paths or dangling symlinks, and
    /// `Err(CapError::PathEscape)` if a symlink resolves outside `self.root`.
    pub fn exists(&self, rel: impl AsRef<Path>) -> Result<bool, CapError> {
        match resolve_confined(&self.root, rel.as_ref()) {
            Ok(path) => Ok(path.try_exists()?),
            Err(e) if e.io_kind() == Some(io::ErrorKind::NotFound) => Ok(false),
            Err(e) => Err(e),
        }
    }

    /// Read a file confined within `self.root`.
    pub fn read(&self, rel: impl AsRef<Path>) -> Result<Vec<u8>, CapError> {
        let path = resolve_confined(&self.root, rel.as_ref())?;
        Ok(fs::read(path)?)
    }

    /// Read a file (or pipe/FIFO) confined within `self.root`, refusing inputs
    /// larger than `max_bytes` with [`CapError::TooLarge`] (`#247`).
    pub fn read_bounded(&self, rel: impl AsRef<Path>, max_bytes: u64) -> Result<Vec<u8>, CapError> {
        let path = resolve_confined(&self.root, rel.as_ref())?;
        let file = File::open(&path)?;
        read_stream_bounded(file, max_bytes, rel.as_ref().display().to_string())
    }

    /// Read a UTF-8 file confined within `self.root`.
    pub fn read_to_string(&self, rel: impl AsRef<Path>) -> Result<String, CapError> {
        let path = resolve_confined(&self.root, rel.as_ref())?;
        Ok(fs::read_to_string(path)?)
    }

    /// Read a bounded UTF-8 file confined within `self.root` (`#247`).
    pub fn read_to_string_bounded(
        &self,
        rel: impl AsRef<Path>,
        max_bytes: u64,
    ) -> Result<String, CapError> {
        let bytes = self.read_bounded(rel, max_bytes)?;
        String::from_utf8(bytes).map_err(|e| CapError::Io {
            kind: io::ErrorKind::InvalidData,
            message: e.to_string(),
        })
    }

    /// Narrow this capability to a subdirectory inside `self.root`.
    pub fn sub_dir(&self, rel: impl AsRef<Path>) -> Result<Self, CapError> {
        let path = resolve_confined(&self.root, rel.as_ref())?;
        Self::open(path)
    }
}

/// Read-write capability scoped to one canonicalized root directory.
#[derive(Debug, Clone)]
pub struct WriteDir {
    root: PathBuf,
}

impl WriteDir {
    /// Mint a read-write directory capability, creating `root` if missing.
    /// Intended for `#[tauten::startup]`.
    pub fn open(root: impl AsRef<Path>) -> Result<Self, CapError> {
        fs::create_dir_all(root.as_ref())?;
        let canon = fs::canonicalize(root.as_ref())?;
        Ok(Self { root: canon })
    }

    /// Mint a read-write directory capability **only if `root` already exists
    /// and is a directory** (`#247`). Intended for `#[tauten::startup]`.
    pub fn open_existing(root: impl AsRef<Path>) -> Result<Self, CapError> {
        let canon = fs::canonicalize(root.as_ref())?;
        if !canon.is_dir() {
            return Err(CapError::Io {
                kind: io::ErrorKind::NotADirectory,
                message: format!("not a directory: {}", canon.display()),
            });
        }
        Ok(Self { root: canon })
    }

    /// Root path of this capability.
    pub fn root(&self) -> &Path {
        &self.root
    }

    /// Downgrade to a read-only [`ReadDir`] on the same root.
    pub fn as_read_dir(&self) -> ReadDir {
        ReadDir {
            root: self.root.clone(),
        }
    }

    /// Resolve `rel` inside `self.root`, rejecting path escapes (`#247`).
    pub fn resolve(&self, rel: impl AsRef<Path>) -> Result<PathBuf, CapError> {
        resolve_confined(&self.root, rel.as_ref())
    }

    /// Return metadata and comparable [`FileId`] for `rel` inside `self.root` (`#247`).
    pub fn metadata(&self, rel: impl AsRef<Path>) -> Result<FileInfo, CapError> {
        self.as_read_dir().metadata(rel)
    }

    /// Return symlink metadata without following the final symlink (`#247`).
    pub fn symlink_metadata(&self, rel: impl AsRef<Path>) -> Result<FileInfo, CapError> {
        self.as_read_dir().symlink_metadata(rel)
    }

    /// Whether `rel` exists inside `self.root` (`#247`).
    pub fn exists(&self, rel: impl AsRef<Path>) -> Result<bool, CapError> {
        self.as_read_dir().exists(rel)
    }

    /// Read a file confined within `self.root`.
    pub fn read(&self, rel: impl AsRef<Path>) -> Result<Vec<u8>, CapError> {
        let path = resolve_confined(&self.root, rel.as_ref())?;
        Ok(fs::read(path)?)
    }

    /// Read a bounded file confined within `self.root` (`#247`).
    pub fn read_bounded(&self, rel: impl AsRef<Path>, max_bytes: u64) -> Result<Vec<u8>, CapError> {
        self.as_read_dir().read_bounded(rel, max_bytes)
    }

    /// Read a bounded UTF-8 file confined within `self.root` (`#247`).
    pub fn read_to_string_bounded(
        &self,
        rel: impl AsRef<Path>,
        max_bytes: u64,
    ) -> Result<String, CapError> {
        self.as_read_dir().read_to_string_bounded(rel, max_bytes)
    }

    /// Stage `bytes` into a freshly created, `fsync`'d temporary file beside
    /// `rel` inside `self.root` (`#247`, `#248`, `#255`, `#257`).
    ///
    /// Confines the parent directory and replaces the final directory entry
    /// without following a symlink at the final component (so in-tree,
    /// dangling, escaping, and symlink-to-directory entries are atomically
    /// replaced while real directories are rejected with `IsADirectory`).
    ///
    /// When replacing an existing regular file (never following symlinks), the
    /// staged file is created with mode `0o600` on Unix and inherits the
    /// existing file's [`fs::Permissions`] before `sync_all` and `rename` so
    /// private files never leak wider permissions (`#257`). Brand-new files and
    /// symlink replacements use standard umask-respecting creation defaults.
    ///
    /// Call [`StagedWrite::commit`] for a single file or [`WriteDir::commit_all`]
    /// to stage and sync an entire batch before the first rename.
    pub fn stage(
        &self,
        rel: impl AsRef<Path>,
        bytes: impl AsRef<[u8]>,
    ) -> Result<StagedWrite, CapError> {
        self.stage_inner(rel.as_ref(), bytes.as_ref(), None)
    }

    /// Like [`WriteDir::stage`], but applies explicit `perms` to the staged
    /// file before `sync_all` and `rename` (`#257`).
    ///
    /// On Unix, the temporary file is created with mode `0o600` first so there
    /// is never a wider-permission exposure window while writing (even for a
    /// brand-new private file).
    pub fn stage_with_permissions(
        &self,
        rel: impl AsRef<Path>,
        bytes: impl AsRef<[u8]>,
        perms: fs::Permissions,
    ) -> Result<StagedWrite, CapError> {
        self.stage_inner(rel.as_ref(), bytes.as_ref(), Some(perms))
    }

    fn stage_inner(
        &self,
        rel: &Path,
        bytes: &[u8],
        explicit_perms: Option<fs::Permissions>,
    ) -> Result<StagedWrite, CapError> {
        let (parent_dir, entry_name) = resolve_confined_entry(&self.root, rel)?;
        let parent_dir = ensure_confined_parent_dir(&self.root, &parent_dir)?;
        let target = parent_dir.join(&entry_name);
        if is_real_dir(&target) {
            return Err(CapError::Io {
                kind: io::ErrorKind::IsADirectory,
                message: format!(
                    "refusing to overwrite directory target: {}",
                    target.display()
                ),
            });
        }

        // Preserve permissions of an existing regular file (via `lstat`, never
        // following symlinks so we never copy a symlink's `0777` mode, `#257`).
        let target_perms = match explicit_perms {
            Some(p) => Some(p),
            None => fs::symlink_metadata(&target)
                .ok()
                .filter(|m| m.file_type().is_file())
                .map(|m| m.permissions()),
        };

        let pid = std::process::id();
        let (mut file, temp_path) = {
            let mut created = None;
            for _ in 0..64 {
                let seq = STAGE_COUNTER.fetch_add(1, Ordering::Relaxed);
                let candidate = parent_dir.join(format!(".tauten-stage-{pid}-{seq}.tmp"));
                let mut opts = OpenOptions::new();
                opts.write(true).create_new(true);
                #[cfg(unix)]
                if target_perms.is_some() {
                    // Create privately first so private targets or explicit modes
                    // never have a world-readable window while writing (`#257`).
                    opts.mode(0o600);
                }
                match opts.open(&candidate) {
                    Ok(f) => {
                        created = Some((f, candidate));
                        break;
                    }
                    Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
                    Err(e) => return Err(CapError::from(e)),
                }
            }
            created.ok_or_else(|| CapError::Io {
                kind: io::ErrorKind::AlreadyExists,
                message: "exhausted unique staging filenames".into(),
            })?
        };

        let write_res = file.write_all(bytes).and_then(|()| {
            if let Some(perms) = target_perms {
                file.set_permissions(perms)?;
            }
            file.sync_all()
        });
        if let Err(e) = write_res {
            drop(file);
            let _ = fs::remove_file(&temp_path);
            return Err(CapError::from(e));
        }
        drop(file);

        Ok(StagedWrite {
            temp_path,
            target_path: target,
            parent_dir,
            committed: false,
        })
    }

    /// Commit a batch of already-staged, already-`fsync`'d writes (`#247`, `#255`):
    /// verifies targets (rejecting real directories via `lstat`), renames each
    /// temp file into place, and `fsync`s every touched parent directory.
    pub fn commit_all(mut staged: Vec<StagedWrite>) -> Result<(), CapError> {
        for s in &staged {
            if is_real_dir(&s.target_path) {
                return Err(CapError::Io {
                    kind: io::ErrorKind::IsADirectory,
                    message: format!(
                        "refusing to overwrite directory target: {}",
                        s.target_path.display()
                    ),
                });
            }
        }
        let mut dirs: BTreeSet<PathBuf> = BTreeSet::new();
        for s in &mut staged {
            s.rename_into_place()?;
            s.committed = true;
            dirs.insert(s.parent_dir.clone());
        }
        for d in dirs {
            sync_dir_path(&d)?;
        }
        Ok(())
    }

    /// Atomically write a file confined within `self.root` (`#248`, `#255`):
    /// creates a unique temporary file, writes all bytes, calls `sync_all`,
    /// renames over the final directory entry without following a final symlink
    /// (refusing real directory targets), and `fsync`s the parent directory.
    /// On any failure, the previous file contents remain intact and the
    /// temporary file is removed.
    pub fn write(&self, rel: impl AsRef<Path>, bytes: impl AsRef<[u8]>) -> Result<(), CapError> {
        self.stage(rel, bytes)?.commit()
    }

    /// Remove a regular file or symlink entry inside `self.root` without
    /// following a final symlink (`unlink(2)` semantics, `#255`).
    pub fn remove_file(&self, rel: impl AsRef<Path>) -> Result<(), CapError> {
        let (parent, name) = resolve_confined_entry(&self.root, rel.as_ref())?;
        fs::remove_file(parent.join(name))?;
        Ok(())
    }

    /// Narrow this capability to a subdirectory inside `self.root`.
    pub fn sub_dir(&self, rel: impl AsRef<Path>) -> Result<Self, CapError> {
        let path = resolve_confined(&self.root, rel.as_ref())?;
        Self::open(path)
    }
}

/// Real filesystem [`PublishStorage`] implementation over a confined [`WriteDir`] (`#247`, `#255`).
impl PublishStorage for WriteDir {
    fn write_temp(&self, temp_name: &str, bytes: &[u8]) -> Result<(), StorageError> {
        let (parent, name) = resolve_confined_entry(&self.root, Path::new(temp_name))
            .map_err(|e| StorageError::Io(e.to_string()))?;
        let parent = ensure_confined_parent_dir(&self.root, &parent)
            .map_err(|e| StorageError::Io(e.to_string()))?;
        let path = parent.join(name);
        let mut f = OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&path)
            .map_err(|e| StorageError::Io(e.to_string()))?;
        if let Err(e) = f.write_all(bytes) {
            drop(f);
            let _ = fs::remove_file(&path);
            return Err(StorageError::Io(e.to_string()));
        }
        Ok(())
    }

    fn sync_temp(&self, temp_name: &str) -> Result<(), StorageError> {
        let (parent, name) = resolve_confined_entry(&self.root, Path::new(temp_name))
            .map_err(|e| StorageError::Io(e.to_string()))?;
        let path = parent.join(name);
        let meta = fs::symlink_metadata(&path).map_err(|e| {
            if e.kind() == io::ErrorKind::NotFound {
                StorageError::NotFound(temp_name.to_owned())
            } else {
                StorageError::Io(e.to_string())
            }
        })?;
        if meta.file_type().is_symlink() {
            return Err(StorageError::Io(format!(
                "refusing to sync symlink temp target: {}",
                path.display()
            )));
        }
        let f = OpenOptions::new().read(true).open(&path).map_err(|e| {
            if e.kind() == io::ErrorKind::NotFound {
                StorageError::NotFound(temp_name.to_owned())
            } else {
                StorageError::Io(e.to_string())
            }
        })?;
        if let Err(e) = f.sync_all() {
            let _ = fs::remove_file(&path);
            return Err(StorageError::Io(e.to_string()));
        }
        Ok(())
    }

    fn rename(&self, temp_name: &str, target_name: &str) -> Result<(), StorageError> {
        let (from_parent, from_name) = resolve_confined_entry(&self.root, Path::new(temp_name))
            .map_err(|e| StorageError::Io(e.to_string()))?;
        let (to_parent, to_name) = resolve_confined_entry(&self.root, Path::new(target_name))
            .map_err(|e| StorageError::Io(e.to_string()))?;
        let to_parent = ensure_confined_parent_dir(&self.root, &to_parent)
            .map_err(|e| StorageError::Io(e.to_string()))?;
        let from = from_parent.join(from_name);
        let to = to_parent.join(to_name);
        if is_real_dir(&to) {
            let _ = fs::remove_file(&from);
            return Err(StorageError::Io(format!(
                "refusing to overwrite directory target: {}",
                to.display()
            )));
        }
        if let Err(e) = fs::rename(&from, &to) {
            let _ = fs::remove_file(&from);
            return Err(if e.kind() == io::ErrorKind::NotFound {
                StorageError::NotFound(temp_name.to_owned())
            } else {
                StorageError::Io(e.to_string())
            });
        }
        Ok(())
    }

    fn sync_dir(&self) -> Result<(), StorageError> {
        sync_dir_path(&self.root).map_err(|e| StorageError::Io(e.to_string()))
    }

    fn read(&self, name: &str) -> Result<Vec<u8>, StorageError> {
        let path = resolve_confined(&self.root, Path::new(name))
            .map_err(|e| StorageError::Io(e.to_string()))?;
        fs::read(&path).map_err(|e| {
            if e.kind() == io::ErrorKind::NotFound {
                StorageError::NotFound(name.to_owned())
            } else {
                StorageError::Io(e.to_string())
            }
        })
    }
}

enum ReadStreamInner {
    File(File),
    Stdin(io::Stdin),
    #[cfg(any(test, feature = "test-support"))]
    Memory(io::Cursor<Vec<u8>>),
}

/// Read-only capability over a single already-opened byte stream — regular
/// file, standard input (`-`), `/dev/stdin`, `/dev/fd/N` process substitution,
/// or named FIFO (`#255`).
///
/// Intended to be minted once in `#[tauten::startup]` via
/// [`ReadStream::open`], [`ReadStream::stdin`], or
/// [`ReadStream::open_or_stdin`]. Carries `fs.read` only (never `fs.write`).
pub struct ReadStream {
    inner: ReadStreamInner,
    label: String,
}

impl fmt::Debug for ReadStream {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ReadStream")
            .field("label", &self.label)
            .finish()
    }
}

impl ReadStream {
    /// Mint a single-input read stream from any path without calling
    /// `canonicalize` (supporting regular files, symlinks, named FIFOs,
    /// `/dev/stdin`, and `/dev/fd/N` process substitutions, `#255`).
    ///
    /// Rejects directories immediately with `io::ErrorKind::IsADirectory`.
    /// Intended for `#[tauten::startup]`.
    pub fn open(path: impl AsRef<Path>) -> Result<Self, CapError> {
        let path = path.as_ref();
        let file = File::open(path)?;
        if file.metadata()?.is_dir() {
            return Err(CapError::Io {
                kind: io::ErrorKind::IsADirectory,
                message: format!("cannot open directory as ReadStream: {}", path.display()),
            });
        }
        Ok(Self {
            inner: ReadStreamInner::File(file),
            label: path.display().to_string(),
        })
    }

    /// Mint a read stream over process standard input (`#255`).
    /// Intended for `#[tauten::startup]`.
    pub fn stdin() -> Self {
        Self {
            inner: ReadStreamInner::Stdin(io::stdin()),
            label: "<stdin>".into(),
        }
    }

    /// Mint a read stream from a CLI argument: `"-"` opens [`ReadStream::stdin`],
    /// and any other path opens [`ReadStream::open`] (`#255`).
    /// Intended for `#[tauten::startup]`.
    pub fn open_or_stdin(arg: impl AsRef<OsStr>) -> Result<Self, CapError> {
        let arg = arg.as_ref();
        if arg == OsStr::new("-") {
            Ok(Self::stdin())
        } else {
            Self::open(Path::new(arg))
        }
    }

    /// Deterministic in-memory stream for tests only (`TAU-S051` bans this in
    /// non-test production code).
    #[cfg(any(test, feature = "test-support"))]
    pub fn from_bytes(label: impl Into<String>, bytes: impl Into<Vec<u8>>) -> Self {
        Self {
            inner: ReadStreamInner::Memory(io::Cursor::new(bytes.into())),
            label: label.into(),
        }
    }

    /// Human-readable display label for diagnostics and [`CapError::TooLarge`].
    pub fn label(&self) -> &str {
        &self.label
    }

    /// Consume the stream and read at most `max_bytes`, failing with
    /// [`CapError::TooLarge`] if more bytes are available (`#255`).
    pub fn read_bounded(self, max_bytes: u64) -> Result<Vec<u8>, CapError> {
        let label = self.label.clone();
        read_stream_bounded(self, max_bytes, label)
    }

    /// Consume the stream and read at most `max_bytes` as UTF-8 (`#255`).
    pub fn read_to_string_bounded(self, max_bytes: u64) -> Result<String, CapError> {
        let bytes = self.read_bounded(max_bytes)?;
        String::from_utf8(bytes).map_err(|e| CapError::Io {
            kind: io::ErrorKind::InvalidData,
            message: e.to_string(),
        })
    }
}

impl io::Read for ReadStream {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        match &mut self.inner {
            ReadStreamInner::File(f) => f.read(buf),
            ReadStreamInner::Stdin(s) => s.read(buf),
            #[cfg(any(test, feature = "test-support"))]
            ReadStreamInner::Memory(c) => c.read(buf),
        }
    }
}

/// Redirect handling policy for [`HttpEndpoint`] (`Sovel A54`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RedirectPolicy {
    /// Never follow HTTP redirects.
    Deny,
    /// Follow redirects only when `(scheme, host, port)` matches the endpoint origin.
    SameOriginOnly,
    /// Follow up to `max_hops` redirects only within the same origin, stripping
    /// sensitive headers on any redirect.
    SameOriginMaxHops(u8),
}

/// Origin-pinned HTTP capability (`Sovel A54`).
///
/// Binds requests to one validated `(scheme, host, port)` origin and an explicit
/// [`RedirectPolicy`] so callers cannot pivot to internal metadata IPs or leak
/// credentials across cross-origin redirects.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HttpEndpoint {
    scheme: String,
    host: String,
    port: u16,
    redirect_policy: RedirectPolicy,
}

impl HttpEndpoint {
    /// Mint an origin-pinned HTTP capability. Intended for `#[tauten::startup]`.
    pub fn new(
        scheme: impl Into<String>,
        host: impl Into<String>,
        port: u16,
        redirect_policy: RedirectPolicy,
    ) -> Result<Self, CapError> {
        let scheme = scheme.into().to_ascii_lowercase();
        if scheme != "https" && scheme != "http" {
            return Err(CapError::PolicyDenied(format!(
                "unsupported scheme `{scheme}` (expected http or https)"
            )));
        }
        let host = host.into().trim().to_ascii_lowercase();
        if host.is_empty()
            || host.contains('/')
            || host.contains('@')
            || host.contains(char::is_whitespace)
        {
            return Err(CapError::PolicyDenied(format!("invalid host `{host}`")));
        }
        Ok(Self {
            scheme,
            host,
            port,
            redirect_policy,
        })
    }

    pub fn origin(&self) -> String {
        format!("{}://{}:{}", self.scheme, self.host, self.port)
    }

    pub fn redirect_policy(&self) -> RedirectPolicy {
        self.redirect_policy
    }

    /// Build a confined URL for a relative request path (`must start with '/'`).
    pub fn url_for(&self, path: &str) -> Result<String, CapError> {
        if !path.starts_with('/') || path.starts_with("//") || path.contains("://") {
            return Err(CapError::PolicyDenied(format!(
                "request path `{path}` must be origin-relative"
            )));
        }
        Ok(format!("{}{}", self.origin(), path))
    }

    /// Validate whether a redirect `Location` target is permitted under this
    /// endpoint's [`RedirectPolicy`] (`Sovel A54`).
    pub fn check_redirect(&self, location: &str, hop: u8) -> Result<String, CapError> {
        match self.redirect_policy {
            RedirectPolicy::Deny => Err(CapError::PolicyDenied(
                "redirects are denied by endpoint policy".into(),
            )),
            RedirectPolicy::SameOriginOnly => self.check_same_origin_target(location),
            RedirectPolicy::SameOriginMaxHops(max) => {
                if hop >= max {
                    return Err(CapError::PolicyDenied(format!(
                        "redirect hop limit ({max}) exceeded"
                    )));
                }
                self.check_same_origin_target(location)
            }
        }
    }

    fn check_same_origin_target(&self, location: &str) -> Result<String, CapError> {
        if location.starts_with('/') && !location.starts_with("//") {
            return self.url_for(location);
        }
        let expected_prefix = format!("{}/", self.origin());
        if location == self.origin() || location.starts_with(&expected_prefix) {
            return Ok(location.to_owned());
        }
        // Also allow default port omission (`https://host/path` when port == 443).
        let default_port = if self.scheme == "https" { 443 } else { 80 };
        if self.port == default_port {
            let short = format!("{}://{}", self.scheme, self.host);
            if location == short || location.starts_with(&format!("{short}/")) {
                return Ok(location.to_owned());
            }
        }
        Err(CapError::PolicyDenied(format!(
            "cross-origin redirect `{location}` denied for origin `{}`",
            self.origin()
        )))
    }
}

/// System wall-clock capability (for timestamps, never elapsed duration).
#[derive(Debug, Clone, Copy)]
pub struct WallClock {
    _private: (),
}

impl WallClock {
    /// Mint a wall-clock capability. Intended for `#[tauten::startup]`.
    pub const fn system() -> Self {
        Self { _private: () }
    }

    pub fn now(&self) -> SystemTime {
        SystemTime::now()
    }
}

/// System monotonic-clock capability (for elapsed timeouts/metrics).
#[derive(Debug, Clone, Copy)]
pub struct MonotonicClock {
    _private: (),
}

impl MonotonicClock {
    /// Mint a monotonic-clock capability. Intended for `#[tauten::startup]`.
    pub const fn system() -> Self {
        Self { _private: () }
    }

    pub fn now(&self) -> Instant {
        Instant::now()
    }

    pub fn elapsed_since(&self, start: Instant) -> Duration {
        start.elapsed()
    }
}

#[derive(Debug, Clone)]
enum ProgramPolicy {
    Allowlist(BTreeSet<OsString>),
    Any,
}

/// Subprocess execution capability restricted to an explicit executable
/// allowlist (or an explicitly reviewed [`Subprocess::any`] grant minted in
/// `#[tauten::startup]`, `#253`).
#[derive(Debug, Clone)]
pub struct Subprocess {
    policy: ProgramPolicy,
}

impl Subprocess {
    /// Mint a subprocess capability restricted to `allowed_programs`.
    /// Intended for `#[tauten::startup]`.
    pub fn allow<I, S>(allowed_programs: I) -> Self
    where
        I: IntoIterator<Item = S>,
        S: Into<OsString>,
    {
        Self {
            policy: ProgramPolicy::Allowlist(
                allowed_programs.into_iter().map(Into::into).collect(),
            ),
        }
    }

    /// Mint an unrestricted subprocess capability for programs named by user
    /// configuration (e.g., language servers or formatters, `#253`).
    ///
    /// Intended for `#[tauten::startup]` so the wide grant is explicit in review.
    pub const fn any() -> Self {
        Self {
            policy: ProgramPolicy::Any,
        }
    }

    /// Returns `true` if `program` is authorized by this capability.
    pub fn is_allowed(&self, program: impl AsRef<OsStr>) -> bool {
        match &self.policy {
            ProgramPolicy::Any => true,
            ProgramPolicy::Allowlist(set) => set.contains(program.as_ref()),
        }
    }

    /// Authorize `program` and return a configured [`Command`] builder (`#253`),
    /// allowing the caller to configure piped stdio, working directory,
    /// environment, process groups, cancellation, `OsStr` arguments, or
    /// `tokio::process::Command::from(...)`.
    pub fn command(&self, program: impl AsRef<OsStr>) -> Result<Command, CapError> {
        let prog = program.as_ref();
        if !self.is_allowed(prog) {
            return Err(CapError::ProgramNotAllowed(
                prog.to_string_lossy().into_owned(),
            ));
        }
        Ok(Command::new(prog))
    }

    /// Execute an authorized program with `OsStr` arguments (`#253`).
    pub fn run_os<I, S>(&self, program: impl AsRef<OsStr>, args: I) -> Result<Output, CapError>
    where
        I: IntoIterator<Item = S>,
        S: AsRef<OsStr>,
    {
        Ok(self.command(program)?.args(args).output()?)
    }

    /// Execute an allowlisted program directly (no shell interpolation).
    pub fn run(&self, program: &str, args: &[&str]) -> Result<Output, CapError> {
        self.run_os(program, args)
    }
}

#[cfg(all(feature = "entropy", any(test, feature = "test-support")))]
fn splitmix64_next(state: &AtomicU64) -> u64 {
    let prev = state.fetch_add(0x9e37_79b9_7f4a_7c15, Ordering::Relaxed);
    let mut z = prev.wrapping_add(0x9e37_79b9_7f4a_7c15);
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

#[cfg(all(feature = "entropy", any(test, feature = "test-support")))]
fn fill_from_splitmix64(state: &AtomicU64, mut buf: &mut [u8]) {
    while !buf.is_empty() {
        let word = splitmix64_next(state).to_le_bytes();
        let n = buf.len().min(word.len());
        buf[..n].copy_from_slice(&word[..n]);
        buf = &mut buf[n..];
    }
}

#[cfg(all(feature = "entropy", any(test, feature = "test-support")))]
#[derive(Clone, Copy)]
enum EntropyInner {
    System,
    Seeded(&'static AtomicU64),
}

/// Kernel random-bytes capability (`#259`, enabled by feature `entropy`).
///
/// Intended to be minted once in `#[tauten::startup]` via [`Entropy::system`]
/// (zero-syscall constructor; `TAU-S050` forbids minting outside startup).
/// Calling [`Entropy::fill`] / [`Entropy::u64`] retries `EINTR` and short reads
/// via `getrandom`, builds for static musl, and never panics.
#[cfg(feature = "entropy")]
#[derive(Clone, Copy)]
pub struct Entropy {
    #[cfg(not(any(test, feature = "test-support")))]
    _private: (),
    #[cfg(any(test, feature = "test-support"))]
    inner: EntropyInner,
}

#[cfg(feature = "entropy")]
impl fmt::Debug for Entropy {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Entropy").finish_non_exhaustive()
    }
}

#[cfg(feature = "entropy")]
impl Entropy {
    /// Mint a kernel entropy capability. Intended for `#[tauten::startup]`.
    pub const fn system() -> Self {
        #[cfg(not(any(test, feature = "test-support")))]
        {
            Self { _private: () }
        }
        #[cfg(any(test, feature = "test-support"))]
        {
            Self {
                inner: EntropyInner::System,
            }
        }
    }

    /// Deterministic seeded [`Entropy`] for tests only (`TAU-S051` bans this in
    /// non-test production code). Allows code under test to accept a single
    /// `Entropy` type in both production and tests (`#259`).
    #[cfg(any(test, feature = "test-support"))]
    pub fn seeded(seed: u64) -> Self {
        let state = Box::leak(Box::new(AtomicU64::new(seed)));
        Self {
            inner: EntropyInner::Seeded(state),
        }
    }

    /// Fill all of `buf` with kernel random bytes, or return an error.
    /// A short fill is never reported as success (`#259`).
    pub fn fill(&self, buf: &mut [u8]) -> Result<(), CapError> {
        #[cfg(any(test, feature = "test-support"))]
        if let EntropyInner::Seeded(state) = self.inner {
            fill_from_splitmix64(state, buf);
            return Ok(());
        }
        getrandom::fill(buf).map_err(|err| {
            let io_err = io::Error::from(err);
            CapError::Io {
                kind: io_err.kind(),
                message: err.to_string(),
            }
        })
    }

    /// Draw a random `u64` from the kernel entropy source (`#259`).
    pub fn u64(&self) -> Result<u64, CapError> {
        let mut bytes = [0u8; 8];
        self.fill(&mut bytes)?;
        Ok(u64::from_le_bytes(bytes))
    }
}

/// Immutable, startup-captured snapshot of the process environment (`#260`).
///
/// Cheap to clone (`Arc` slice), preserves arbitrary non-UTF-8 variable names
/// and values, and **redacts all values in [`fmt::Debug`]** so secrets/tokens
/// are never leaked in logs. Reading from a held `Environment` is effect-free
/// (`0` effects in `TAU-E001`), so pure components may accept and capture `&Environment`.
#[derive(Clone, PartialEq, Eq)]
pub struct Environment {
    vars: Arc<[(OsString, OsString)]>,
}

impl fmt::Debug for Environment {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let keys: Vec<&OsStr> = self.vars.iter().map(|(k, _)| k.as_os_str()).collect();
        f.debug_struct("Environment")
            .field("keys", &keys)
            .field("values", &"<redacted>")
            .finish()
    }
}

impl Environment {
    /// Capture the current process environment once. Intended for `#[tauten::startup]`.
    pub fn snapshot() -> Self {
        Self::from_entries(std::env::vars_os())
    }

    fn from_entries<I, K, V>(pairs: I) -> Self
    where
        I: IntoIterator<Item = (K, V)>,
        K: Into<OsString>,
        V: Into<OsString>,
    {
        let mut map = BTreeMap::new();
        for (k, v) in pairs {
            // First occurrence wins to match POSIX `getenv(3)` (glibc/musl)
            // and `std::env::var_os` when `execve` supplies duplicate keys (#268).
            map.entry(k.into()).or_insert_with(|| v.into());
        }
        let vec: Vec<(OsString, OsString)> = map.into_iter().collect();
        Self {
            vars: Arc::from(vec),
        }
    }

    /// Build a deterministic [`Environment`] in tests only (`TAU-S051` bans
    /// this in non-test production code, `#260`). Accepts `&str` or non-UTF-8 `OsString`.
    #[cfg(any(test, feature = "test-support"))]
    pub fn from_pairs<I, K, V>(pairs: I) -> Self
    where
        I: IntoIterator<Item = (K, V)>,
        K: Into<OsString>,
        V: Into<OsString>,
    {
        Self::from_entries(pairs)
    }

    /// Look up `name` in the snapshot, preserving non-UTF-8 bytes (`#260`).
    pub fn var(&self, name: impl AsRef<OsStr>) -> Option<&OsStr> {
        let needle = name.as_ref();
        self.vars
            .binary_search_by(|(k, _)| k.as_os_str().cmp(needle))
            .ok()
            .map(|idx| self.vars[idx].1.as_os_str())
    }

    /// Look up `name` as UTF-8, returning `None` if absent or non-UTF-8 (`#260`).
    pub fn var_str(&self, name: impl AsRef<OsStr>) -> Option<&str> {
        self.var(name).and_then(OsStr::to_str)
    }

    /// Iterate all `(name, value)` entries in deterministic key order.
    pub fn iter(&self) -> impl ExactSizeIterator<Item = (&OsStr, &OsStr)> {
        self.vars
            .iter()
            .map(|(k, v)| (k.as_os_str(), v.as_os_str()))
    }

    /// Number of variables captured in this snapshot.
    pub fn len(&self) -> usize {
        self.vars.len()
    }

    /// Returns `true` if the snapshot contains no variables.
    pub fn is_empty(&self) -> bool {
        self.vars.is_empty()
    }
}

#[cfg(all(feature = "identity", any(test, feature = "test-support")))]
#[derive(Debug, Clone, Copy)]
enum IdentityInner {
    System,
    Fake {
        pid: u32,
        #[cfg(unix)]
        parent_pid: u32,
        #[cfg(unix)]
        uid: u32,
        #[cfg(unix)]
        effective_uid: u32,
        #[cfg(unix)]
        gid: u32,
        #[cfg(unix)]
        effective_gid: u32,
    },
}

/// Read-only process identity capability (`#260`, enabled by feature `identity`).
///
/// Intended to be minted once in `#[tauten::startup]` via [`Identity::system`]
/// (zero-syscall constructor; `TAU-S050` forbids minting outside startup).
/// Methods query the OS anew so privilege changes (e.g. `seteuid`) are observed.
#[cfg(feature = "identity")]
#[derive(Debug, Clone, Copy)]
pub struct Identity {
    #[cfg(not(any(test, feature = "test-support")))]
    _private: (),
    #[cfg(any(test, feature = "test-support"))]
    inner: IdentityInner,
}

#[cfg(feature = "identity")]
impl Identity {
    /// Mint a process identity capability. Intended for `#[tauten::startup]`.
    pub const fn system() -> Self {
        #[cfg(not(any(test, feature = "test-support")))]
        {
            Self { _private: () }
        }
        #[cfg(any(test, feature = "test-support"))]
        {
            Self {
                inner: IdentityInner::System,
            }
        }
    }

    /// Deterministic fake Unix identity for tests only (`TAU-S051` bans this in
    /// non-test production code, `#260`).
    #[cfg(all(unix, any(test, feature = "test-support")))]
    pub const fn fake_unix(
        pid: u32,
        parent_pid: u32,
        uid: u32,
        effective_uid: u32,
        gid: u32,
        effective_gid: u32,
    ) -> Self {
        Self {
            inner: IdentityInner::Fake {
                pid,
                parent_pid,
                uid,
                effective_uid,
                gid,
                effective_gid,
            },
        }
    }

    /// Current process ID (`getpid`).
    pub fn pid(&self) -> u32 {
        #[cfg(any(test, feature = "test-support"))]
        if let IdentityInner::Fake { pid, .. } = self.inner {
            return pid;
        }
        std::process::id()
    }

    /// Parent process ID (`getppid`).
    #[cfg(unix)]
    pub fn parent_pid(&self) -> u32 {
        #[cfg(any(test, feature = "test-support"))]
        if let IdentityInner::Fake { parent_pid, .. } = self.inner {
            return parent_pid;
        }
        std::os::unix::process::parent_id()
    }

    /// Real user ID (`getuid`).
    #[cfg(unix)]
    pub fn uid(&self) -> u32 {
        #[cfg(any(test, feature = "test-support"))]
        if let IdentityInner::Fake { uid, .. } = self.inner {
            return uid;
        }
        rustix::process::getuid().as_raw()
    }

    /// Effective user ID (`geteuid`), queried anew on each call.
    #[cfg(unix)]
    pub fn effective_uid(&self) -> u32 {
        #[cfg(any(test, feature = "test-support"))]
        if let IdentityInner::Fake { effective_uid, .. } = self.inner {
            return effective_uid;
        }
        rustix::process::geteuid().as_raw()
    }

    /// Real group ID (`getgid`).
    #[cfg(unix)]
    pub fn gid(&self) -> u32 {
        #[cfg(any(test, feature = "test-support"))]
        if let IdentityInner::Fake { gid, .. } = self.inner {
            return gid;
        }
        rustix::process::getgid().as_raw()
    }

    /// Effective group ID (`getegid`), queried anew on each call.
    #[cfg(unix)]
    pub fn effective_gid(&self) -> u32 {
        #[cfg(any(test, feature = "test-support"))]
        if let IdentityInner::Fake { effective_gid, .. } = self.inner {
            return effective_gid;
        }
        rustix::process::getegid().as_raw()
    }
}

/// Deterministic test fakes gated behind `#[cfg(any(test, feature = "test-support"))]`
/// (`Sovel A50`: impossible to forge in production builds, and additionally
/// banned in non-test MIR by `TAU-S051`).
#[cfg(any(test, feature = "test-support"))]
pub mod testing {
    use std::collections::BTreeMap;
    use std::time::{Duration, SystemTime, UNIX_EPOCH};

    /// Deterministic manual wall clock for unit/integration tests only.
    #[derive(Debug, Clone)]
    pub struct ManualClock {
        now: SystemTime,
    }

    impl ManualClock {
        pub fn at(unix_secs: u64) -> Self {
            Self {
                now: UNIX_EPOCH + Duration::from_secs(unix_secs),
            }
        }

        pub fn now(&self) -> SystemTime {
            self.now
        }

        pub fn advance(&mut self, delta: Duration) {
            self.now += delta;
        }
    }

    /// Deterministic in-memory environment table for tests only.
    ///
    /// Prefer [`super::Environment::from_pairs`] in new code so production and
    /// tests accept the same [`super::Environment`] type (`#260`).
    #[derive(Debug, Clone, Default)]
    pub struct FakeEnv {
        vars: BTreeMap<String, String>,
    }

    impl FakeEnv {
        pub fn from_pairs<I, K, V>(pairs: I) -> Self
        where
            I: IntoIterator<Item = (K, V)>,
            K: Into<String>,
            V: Into<String>,
        {
            Self {
                vars: pairs
                    .into_iter()
                    .map(|(k, v)| (k.into(), v.into()))
                    .collect(),
            }
        }

        pub fn get(&self, key: &str) -> Option<&str> {
            self.vars.get(key).map(String::as_str)
        }
    }

    /// Stack-allocated, zero-heap deterministic entropy source for unit and
    /// property tests (`#259`, enabled by feature `entropy`).
    #[cfg(feature = "entropy")]
    #[derive(Debug)]
    pub struct DeterministicEntropy {
        state: super::AtomicU64,
    }

    #[cfg(feature = "entropy")]
    impl DeterministicEntropy {
        pub const fn new(seed: u64) -> Self {
            Self {
                state: super::AtomicU64::new(seed),
            }
        }

        pub fn fill(&self, buf: &mut [u8]) -> Result<(), super::CapError> {
            super::fill_from_splitmix64(&self.state, buf);
            Ok(())
        }

        pub fn u64(&self) -> Result<u64, super::CapError> {
            let mut bytes = [0u8; 8];
            self.fill(&mut bytes)?;
            Ok(u64::from_le_bytes(bytes))
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::durable::publish_atomic;

    #[test]
    fn dir_capabilities_reject_path_escape_and_preserve_error_kind() {
        let base = std::env::temp_dir().join(format!("tauten-cap-test-{}", std::process::id()));
        let _ = fs::remove_dir_all(&base);
        // open_existing fails with NotFound when directory does not exist (#247).
        let missing = WriteDir::open_existing(&base).unwrap_err();
        assert_eq!(missing.io_kind(), Some(io::ErrorKind::NotFound));

        let wd = WriteDir::open(&base).unwrap();
        assert!(WriteDir::open_existing(&base).is_ok());

        wd.write("sub/ok.txt", b"hello").unwrap();
        let rd = wd.as_read_dir();
        assert_eq!(rd.read_to_string("sub/ok.txt").unwrap(), "hello");
        assert!(rd.exists("sub/ok.txt").unwrap());
        assert!(!rd.exists("sub/nope.txt").unwrap());
        assert!(rd.resolve("sub/ok.txt").unwrap().ends_with("sub/ok.txt"));

        // Metadata & FileId identity (#247).
        let info1 = rd.metadata("sub/ok.txt").unwrap();
        let info2 = rd.metadata("./sub/ok.txt").unwrap();
        assert!(info1.is_file && !info1.is_dir);
        assert_eq!(info1.len, 5);
        #[cfg(unix)]
        assert_eq!(info1.id, info2.id);

        // Bounded read passes at exact limit and rejects limit - 1 with TooLarge (#247).
        assert_eq!(rd.read_bounded("sub/ok.txt", 5).unwrap(), b"hello");
        assert!(matches!(
            rd.read_bounded("sub/ok.txt", 4),
            Err(CapError::TooLarge { limit: 4, .. })
        ));
        assert!(matches!(
            read_stream_bounded(&b"abcdef"[..], 3, "stdin"),
            Err(CapError::TooLarge { limit: 3, .. })
        ));

        // Missing file preserves ErrorKind::NotFound.
        let err = rd.read("sub/nope.txt").unwrap_err();
        assert_eq!(err.io_kind(), Some(io::ErrorKind::NotFound));

        assert!(matches!(
            rd.read("../etc/passwd"),
            Err(CapError::PathEscape(_))
        ));
        assert!(matches!(
            wd.write("/tmp/escape.txt", b"x"),
            Err(CapError::PathEscape(_))
        ));
        let _ = fs::remove_dir_all(&base);
    }

    #[test]
    fn write_dir_atomic_and_staged_batch_and_publish_storage() {
        let base = std::env::temp_dir().join(format!("tauten-atomic-test-{}", std::process::id()));
        let _ = fs::remove_dir_all(&base);
        let wd = WriteDir::open(&base).unwrap();

        // Atomic write replaces contents cleanly; directory target fails and preserves state (#248).
        wd.write("state.json", b"v1").unwrap();
        wd.write("state.json", b"v2").unwrap();
        assert_eq!(wd.read("state.json").unwrap(), b"v2");

        fs::create_dir_all(base.join("a_dir")).unwrap();
        let dir_err = wd.write("a_dir", b"nope").unwrap_err();
        assert_eq!(dir_err.io_kind(), Some(io::ErrorKind::IsADirectory));
        // No leaked .tauten-stage-*.tmp files!
        let leaked = fs::read_dir(&base)
            .unwrap()
            .filter_map(Result::ok)
            .any(|e| {
                e.file_name()
                    .to_string_lossy()
                    .starts_with(".tauten-stage-")
            });
        assert!(!leaked, "failed atomic write must clean up temp file");

        // Multi-file staged publish: dropping uncommitted StagedWrite cleans up temp & keeps old file (#247).
        {
            let _aborted = wd.stage("state.json", b"v3-aborted").unwrap();
        }
        assert_eq!(wd.read("state.json").unwrap(), b"v2");

        let s1 = wd.stage("batch/a.txt", b"alpha").unwrap();
        let s2 = wd.stage("batch/b.txt", b"beta").unwrap();
        WriteDir::commit_all(vec![s1, s2]).unwrap();
        assert_eq!(wd.read("batch/a.txt").unwrap(), b"alpha");
        assert_eq!(wd.read("batch/b.txt").unwrap(), b"beta");

        // Real PublishStorage impl over WriteDir (#247).
        publish_atomic(&wd, "durable.tmp", "durable.json", b"{\"ok\":true}").unwrap();
        assert_eq!(
            PublishStorage::read(&wd, "durable.json").unwrap(),
            b"{\"ok\":true}"
        );
        let _ = fs::remove_dir_all(&base);
    }

    #[test]
    fn http_endpoint_enforces_same_origin_redirect_policy() {
        let ep = HttpEndpoint::new(
            "https",
            "api.example.com",
            443,
            RedirectPolicy::SameOriginMaxHops(2),
        )
        .unwrap();
        assert_eq!(
            ep.url_for("/v1/items").unwrap(),
            "https://api.example.com:443/v1/items"
        );
        assert!(ep.url_for("//evil.com/x").is_err());
        assert!(ep.check_redirect("/v1/next", 0).is_ok());
        assert!(
            ep.check_redirect("https://api.example.com/v1/next", 1)
                .is_ok()
        );
        assert!(matches!(
            ep.check_redirect("http://169.254.169.254/latest/meta-data", 0),
            Err(CapError::PolicyDenied(_))
        ));
        assert!(matches!(
            ep.check_redirect("/v1/too-far", 2),
            Err(CapError::PolicyDenied(_))
        ));
    }

    #[test]
    fn subprocess_allowlist_command_builder_and_any() {
        let sp = Subprocess::allow(["git"]);
        assert!(sp.is_allowed("git"));
        assert!(sp.command("git").is_ok());
        assert!(matches!(
            sp.command("sh"),
            Err(CapError::ProgramNotAllowed(_))
        ));
        assert!(matches!(
            sp.run("sh", &["-c", "echo hi"]),
            Err(CapError::ProgramNotAllowed(_))
        ));

        let wide = Subprocess::any();
        assert!(wide.is_allowed("rust-analyzer"));
        assert!(wide.command(OsStr::new("rust-analyzer")).is_ok());
    }

    #[test]
    fn test_fakes_work_under_cfg_test() {
        let mut clock = testing::ManualClock::at(1_700_000_000);
        let t0 = clock.now();
        clock.advance(Duration::from_secs(60));
        assert_eq!(
            clock.now().duration_since(t0).unwrap(),
            Duration::from_secs(60)
        );

        let env = testing::FakeEnv::from_pairs([("MODE", "test")]);
        assert_eq!(env.get("MODE"), Some("test"));
    }

    #[cfg(unix)]
    #[test]
    fn symlinks_at_final_component_are_replaced_and_lstat_preserved() {
        use std::os::unix::fs::symlink;

        let outer =
            std::env::temp_dir().join(format!("tauten-symlink-test-{}", std::process::id()));
        let _ = fs::remove_dir_all(&outer);
        let root_dir = outer.join("in");
        let outside_dir = outer.join("outside_dir");
        fs::create_dir_all(&outside_dir).unwrap();
        let outside_file = outer.join("outside.svg");
        fs::write(&outside_file, b"outside-original").unwrap();

        let wd = WriteDir::open(&root_dir).unwrap();
        wd.write("sub/real.svg", b"inner-original").unwrap();

        // 1. Existing in-tree symlink, dangling symlink, escaping symlink, and symlink-to-dir.
        symlink("sub/real.svg", root_dir.join("inner.svg")).unwrap();
        symlink("../outside.svg", root_dir.join("out.svg")).unwrap();
        symlink("missing/target.svg", root_dir.join("dangling.svg")).unwrap();
        symlink("../outside_dir", root_dir.join("dir_link")).unwrap();

        let rd = wd.as_read_dir();
        // `symlink_metadata` MUST NOT follow the final symlink (#255.1).
        assert!(rd.symlink_metadata("inner.svg").unwrap().is_symlink);
        assert!(rd.symlink_metadata("out.svg").unwrap().is_symlink);
        assert!(rd.symlink_metadata("dangling.svg").unwrap().is_symlink);
        assert!(rd.symlink_metadata("dir_link").unwrap().is_symlink);
        // Trailing slash forces confined directory resolution and rejects outside escape.
        assert!(matches!(
            rd.symlink_metadata("dir_link/"),
            Err(CapError::PathEscape(_))
        ));
        assert!(rd.symlink_metadata(".").unwrap().is_dir);

        // `resolve` / `exists` on dangling / escaping symlinks never leak outside root.
        assert_eq!(
            rd.resolve("dangling.svg").unwrap_err().io_kind(),
            Some(io::ErrorKind::NotFound)
        );
        assert!(!rd.exists("dangling.svg").unwrap());
        assert!(matches!(rd.exists("out.svg"), Err(CapError::PathEscape(_))));
        // Empty path rejected with InvalidInput; directory indicators rejected on file entry ops.
        assert_eq!(
            rd.resolve("").unwrap_err().io_kind(),
            Some(io::ErrorKind::InvalidInput)
        );
        assert_eq!(
            wd.write("", b"x").unwrap_err().io_kind(),
            Some(io::ErrorKind::InvalidInput)
        );
        assert_eq!(
            wd.write(".", b"x").unwrap_err().io_kind(),
            Some(io::ErrorKind::IsADirectory)
        );
        assert_eq!(
            wd.write("foo/", b"x").unwrap_err().io_kind(),
            Some(io::ErrorKind::IsADirectory)
        );

        // 2. `write` / `stage` replace each symlink entry atomically without touching its target (#255.2).
        wd.write("inner.svg", b"new-inner").unwrap();
        assert!(!rd.symlink_metadata("inner.svg").unwrap().is_symlink);
        assert_eq!(rd.read("inner.svg").unwrap(), b"new-inner");
        assert_eq!(rd.read("sub/real.svg").unwrap(), b"inner-original");

        wd.write("out.svg", b"new-out").unwrap();
        assert!(!rd.symlink_metadata("out.svg").unwrap().is_symlink);
        assert_eq!(rd.read("out.svg").unwrap(), b"new-out");
        assert_eq!(fs::read(&outside_file).unwrap(), b"outside-original");

        wd.write("dangling.svg", b"new-dangling").unwrap();
        assert!(!rd.symlink_metadata("dangling.svg").unwrap().is_symlink);
        assert_eq!(rd.read("dangling.svg").unwrap(), b"new-dangling");

        // Symlink-to-outside-dir is replaced as a directory entry (NOT rejected as IsADirectory).
        wd.write("dir_link", b"replaced-dir-link").unwrap();
        assert!(!rd.symlink_metadata("dir_link").unwrap().is_symlink);
        assert_eq!(rd.read("dir_link").unwrap(), b"replaced-dir-link");
        assert!(outside_dir.is_dir());

        // 3. `PublishStorage::rename` also replaces a symlink entry cleanly.
        symlink("../outside.svg", root_dir.join("pub.svg")).unwrap();
        publish_atomic(&wd, "pub.tmp", "pub.svg", b"published").unwrap();
        assert!(!rd.symlink_metadata("pub.svg").unwrap().is_symlink);
        assert_eq!(fs::read(&outside_file).unwrap(), b"outside-original");

        // 4. `WriteDir::remove_file` unlinks a symlink without touching its target.
        symlink("../outside.svg", root_dir.join("rm_link")).unwrap();
        wd.remove_file("rm_link").unwrap();
        assert!(!root_dir.join("rm_link").exists());
        assert_eq!(fs::read(&outside_file).unwrap(), b"outside-original");

        let _ = fs::remove_dir_all(&outer);
    }

    #[test]
    fn read_stream_handles_files_memory_and_unix_pipes() {
        // Test fake `from_bytes` + bounded read.
        let mem = ReadStream::from_bytes("<mem>", b"hello stream".to_vec());
        assert_eq!(mem.label(), "<mem>");
        assert_eq!(mem.read_to_string_bounded(12).unwrap(), "hello stream");
        let big = ReadStream::from_bytes("<big>", b"abcdef".to_vec());
        assert!(matches!(
            big.read_bounded(3),
            Err(CapError::TooLarge { limit: 3, .. })
        ));

        let base = std::env::temp_dir().join(format!("tauten-stream-test-{}", std::process::id()));
        let _ = fs::remove_dir_all(&base);
        fs::create_dir_all(&base).unwrap();

        // Rejects directory with IsADirectory.
        assert_eq!(
            ReadStream::open(&base).unwrap_err().io_kind(),
            Some(io::ErrorKind::IsADirectory)
        );

        // Regular file via `open_or_stdin`.
        let fpath = base.join("input.txt");
        fs::write(&fpath, b"file-data").unwrap();
        let s = ReadStream::open_or_stdin(&fpath).unwrap();
        assert_eq!(s.read_to_string_bounded(64).unwrap(), "file-data");

        // Named FIFO + anonymous pipe via `/dev/fd` on Unix (#255.3).
        #[cfg(unix)]
        {
            let fifo = base.join("test.fifo");
            let mk = Command::new("mkfifo").arg(&fifo).status();
            if mk.is_ok_and(|st| st.success()) {
                let writer_path = fifo.clone();
                let handle = std::thread::spawn(move || {
                    let mut wf = OpenOptions::new().write(true).open(&writer_path).unwrap();
                    wf.write_all(b"fifo-payload").unwrap();
                });
                let rs = ReadStream::open(&fifo).unwrap();
                assert_eq!(rs.read_to_string_bounded(64).unwrap(), "fifo-payload");
                handle.join().unwrap();
            }

            // Anonymous pipe opened via `/dev/fd/<n>` (same kernel mechanism as `/dev/stdin` and `<(cmd)`).
            #[cfg(target_os = "linux")]
            {
                use std::os::fd::AsRawFd as _;
                let (reader_end, mut writer_end) = io::pipe().unwrap();
                let fd_path = format!("/dev/fd/{}", reader_end.as_raw_fd());
                let handle = std::thread::spawn(move || {
                    writer_end.write_all(b"anon-pipe-data").unwrap();
                    drop(writer_end);
                });
                let rs = ReadStream::open(&fd_path).unwrap();
                drop(reader_end);
                assert_eq!(rs.read_to_string_bounded(64).unwrap(), "anon-pipe-data");
                handle.join().unwrap();
            }
        }

        let _ = fs::remove_dir_all(&base);
    }

    #[cfg(unix)]
    #[test]
    fn staged_write_preserves_existing_permissions_and_supports_explicit_mode() {
        use std::os::unix::fs::{PermissionsExt as _, symlink};

        let base = std::env::temp_dir().join(format!("tauten-perms-test-{}", std::process::id()));
        let _ = fs::remove_dir_all(&base);
        let wd = WriteDir::open(&base).unwrap();

        // 1. Existing 0o600 private file keeps 0o600 after WriteDir::write (#257).
        let secret = base.join("secret.md");
        fs::write(&secret, b"old-secret").unwrap();
        fs::set_permissions(&secret, fs::Permissions::from_mode(0o600)).unwrap();
        wd.write("secret.md", b"new-secret").unwrap();
        let mode = fs::symlink_metadata(&secret).unwrap().permissions().mode() & 0o777;
        assert_eq!(mode, 0o600, "0600 file must preserve its mode");
        assert_eq!(wd.read("secret.md").unwrap(), b"new-secret");

        // 2. Existing 0o755 executable file keeps 0o755 after WriteDir::write (#257).
        let script = base.join("run.sh");
        fs::write(&script, b"#!/bin/sh\necho old\n").unwrap();
        fs::set_permissions(&script, fs::Permissions::from_mode(0o755)).unwrap();
        wd.write("run.sh", b"#!/bin/sh\necho new\n").unwrap();
        let mode = fs::symlink_metadata(&script).unwrap().permissions().mode() & 0o777;
        assert_eq!(mode, 0o755, "0755 file must preserve executable bits");

        // 3. Replacing a symlink must NOT copy symlink's 0o777 mode (#257).
        symlink("secret.md", base.join("link.md")).unwrap();
        wd.write("link.md", b"plain").unwrap();
        let link_meta = fs::symlink_metadata(base.join("link.md")).unwrap();
        assert!(!link_meta.file_type().is_symlink());
        assert_ne!(link_meta.permissions().mode() & 0o777, 0o777);

        // 4. `stage_with_permissions` creates a brand-new 0o600 file cleanly (#257).
        wd.stage_with_permissions("brand_new.key", b"k", fs::Permissions::from_mode(0o600))
            .unwrap()
            .commit()
            .unwrap();
        let new_mode = fs::symlink_metadata(base.join("brand_new.key"))
            .unwrap()
            .permissions()
            .mode()
            & 0o777;
        assert_eq!(new_mode, 0o600);

        // 5. `StagedWrite::set_permissions` applies explicit mode before commit (#257).
        let staged = wd.stage("tool.sh", b"#!/bin/sh\n").unwrap();
        staged
            .set_permissions(fs::Permissions::from_mode(0o755))
            .unwrap();
        staged.commit().unwrap();
        let tool_mode = fs::symlink_metadata(base.join("tool.sh"))
            .unwrap()
            .permissions()
            .mode()
            & 0o777;
        assert_eq!(tool_mode, 0o755);

        let _ = fs::remove_dir_all(&base);
    }

    #[test]
    fn entropy_environment_and_identity_capabilities_work() {
        // 1. Entropy: system + seeded + DeterministicEntropy (#259, feature = "entropy").
        #[cfg(feature = "entropy")]
        {
            let sys_ent = Entropy::system();
            let mut buf = [0u8; 32];
            sys_ent.fill(&mut buf).unwrap();
            assert_ne!(buf, [0u8; 32]);
            let _ = sys_ent.u64().unwrap();
            // Empty slice succeeds immediately.
            sys_ent.fill(&mut []).unwrap();

            let e1 = Entropy::seeded(42);
            let e2 = Entropy::seeded(42);
            assert_eq!(e1.u64().unwrap(), e2.u64().unwrap());

            let det1 = testing::DeterministicEntropy::new(99);
            let det2 = testing::DeterministicEntropy::new(99);
            let mut b1 = [0u8; 20];
            let mut b2 = [0u8; 20];
            det1.fill(&mut b1).unwrap();
            det2.fill(&mut b2).unwrap();
            assert_eq!(b1, b2);
        }

        // 2. Environment: snapshot, from_pairs (first entry wins like getenv, #268),
        //    redacted Debug, non-UTF-8 (#260).
        let snap = Environment::snapshot();
        for (k, _) in std::env::vars_os() {
            assert_eq!(snap.var(&k), std::env::var_os(&k).as_deref());
        }
        let env = Environment::from_pairs([
            ("API_TOKEN", "super-secret-value-123"),
            ("MODE", "first"),
            ("MODE", "second"),
        ]);
        assert_eq!(env.len(), 2);
        assert!(!env.is_empty());
        assert_eq!(env.var_str("MODE"), Some("first"));
        assert_eq!(
            env.var("API_TOKEN"),
            Some(OsStr::new("super-secret-value-123"))
        );
        let dbg = format!("{env:?}");
        assert!(dbg.contains("API_TOKEN"));
        assert!(
            !dbg.contains("super-secret-value-123"),
            "Environment Debug must never print values: {dbg}"
        );
        #[cfg(unix)]
        {
            use std::os::unix::ffi::OsStringExt as _;
            let raw_k = OsString::from_vec(vec![b'K', 0xff]);
            let raw_v = OsString::from_vec(vec![b'V', 0xfe]);
            let non_utf8 = Environment::from_pairs([(raw_k.clone(), raw_v.clone())]);
            assert_eq!(non_utf8.var(&raw_k), Some(raw_v.as_os_str()));
            assert_eq!(non_utf8.var_str(&raw_k), None);
        }

        // 3. Identity: system + fake_unix (#260, feature = "identity").
        #[cfg(feature = "identity")]
        {
            let id = Identity::system();
            assert_eq!(id.pid(), std::process::id());
            #[cfg(unix)]
            {
                let _ = (
                    id.parent_pid(),
                    id.uid(),
                    id.effective_uid(),
                    id.gid(),
                    id.effective_gid(),
                );
                let fake = Identity::fake_unix(123, 1, 1000, 0, 1000, 0);
                assert_eq!(fake.pid(), 123);
                assert_eq!(fake.parent_pid(), 1);
                assert_eq!(fake.uid(), 1000);
                assert_eq!(fake.effective_uid(), 0);
                assert_eq!(fake.gid(), 1000);
                assert_eq!(fake.effective_gid(), 0);
            }
        }
    }
}
