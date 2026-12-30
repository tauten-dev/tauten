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

use std::collections::BTreeSet;
use std::ffi::{OsStr, OsString};
use std::fs::{self, File, OpenOptions};
use std::io::{self, Read as _, Write as _};
use std::path::{Component, Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant, SystemTime};

#[cfg(unix)]
use std::os::unix::fs::MetadataExt as _;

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

/// Resolve `rel` safely inside `root`, rejecting absolute paths, prefixes,
/// parent traversal (`..`), and symlink escapes outside `root`.
fn resolve_confined(root: &Path, rel: &Path) -> Result<PathBuf, CapError> {
    if rel.is_absolute() {
        return Err(CapError::PathEscape(rel.display().to_string()));
    }
    let mut clean = PathBuf::new();
    for comp in rel.components() {
        match comp {
            Component::Normal(seg) => clean.push(seg),
            Component::CurDir => {}
            Component::ParentDir | Component::RootDir | Component::Prefix(_) => {
                return Err(CapError::PathEscape(rel.display().to_string()));
            }
        }
    }
    let joined = root.join(&clean);
    if joined.exists() {
        let canon = fs::canonicalize(&joined)?;
        if !canon.starts_with(root) {
            return Err(CapError::PathEscape(rel.display().to_string()));
        }
        return Ok(canon);
    }
    // For new files, ensure the closest existing ancestor stays inside `root`.
    let mut anc = joined.parent();
    while let Some(p) = anc {
        if p.exists() {
            let canon = fs::canonicalize(p)?;
            if !canon.starts_with(root) {
                return Err(CapError::PathEscape(rel.display().to_string()));
            }
            break;
        }
        anc = p.parent();
    }
    Ok(joined)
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

    /// Atomically publish this staged file (rename into place, then `fsync` parent directory).
    pub fn commit(mut self) -> Result<(), CapError> {
        self.rename_into_place()?;
        sync_dir_path(&self.parent_dir)?;
        self.committed = true;
        Ok(())
    }

    fn rename_into_place(&mut self) -> Result<(), CapError> {
        if self.target_path.is_dir() {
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

    /// Return symlink metadata without following the final symlink (`#247`).
    pub fn symlink_metadata(&self, rel: impl AsRef<Path>) -> Result<FileInfo, CapError> {
        let path = resolve_confined(&self.root, rel.as_ref())?;
        Ok(file_info_from_meta(&fs::symlink_metadata(path)?))
    }

    /// Whether `rel` exists inside `self.root` (`#247`).
    pub fn exists(&self, rel: impl AsRef<Path>) -> Result<bool, CapError> {
        let path = resolve_confined(&self.root, rel.as_ref())?;
        Ok(path.try_exists()?)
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
    /// `rel` inside `self.root` (`#247`, `#248`).
    ///
    /// Call [`StagedWrite::commit`] for a single file or [`WriteDir::commit_all`]
    /// to stage and sync an entire batch before the first rename.
    pub fn stage(
        &self,
        rel: impl AsRef<Path>,
        bytes: impl AsRef<[u8]>,
    ) -> Result<StagedWrite, CapError> {
        let target = resolve_confined(&self.root, rel.as_ref())?;
        if target.is_dir() {
            return Err(CapError::Io {
                kind: io::ErrorKind::IsADirectory,
                message: format!(
                    "refusing to overwrite directory target: {}",
                    target.display()
                ),
            });
        }
        let parent_dir = target
            .parent()
            .ok_or_else(|| CapError::PathEscape(rel.as_ref().display().to_string()))?
            .to_path_buf();
        fs::create_dir_all(&parent_dir)?;

        let pid = std::process::id();
        let (mut file, temp_path) = {
            let mut created = None;
            for _ in 0..64 {
                let seq = STAGE_COUNTER.fetch_add(1, Ordering::Relaxed);
                let candidate = parent_dir.join(format!(".tauten-stage-{pid}-{seq}.tmp"));
                match OpenOptions::new()
                    .write(true)
                    .create_new(true)
                    .open(&candidate)
                {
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

        if let Err(e) = file
            .write_all(bytes.as_ref())
            .and_then(|()| file.sync_all())
        {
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

    /// Commit a batch of already-staged, already-`fsync`'d writes (`#247`):
    /// verifies targets, renames each temp file into place, and `fsync`s every
    /// touched parent directory.
    pub fn commit_all(mut staged: Vec<StagedWrite>) -> Result<(), CapError> {
        for s in &staged {
            if s.target_path.is_dir() {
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

    /// Atomically write a file confined within `self.root` (`#248`):
    /// creates a unique temporary file, writes all bytes, calls `sync_all`,
    /// renames into place (refusing directory targets), and `fsync`s the parent
    /// directory. On any failure, the previous file contents remain intact and
    /// the temporary file is removed.
    pub fn write(&self, rel: impl AsRef<Path>, bytes: impl AsRef<[u8]>) -> Result<(), CapError> {
        self.stage(rel, bytes)?.commit()
    }

    /// Narrow this capability to a subdirectory inside `self.root`.
    pub fn sub_dir(&self, rel: impl AsRef<Path>) -> Result<Self, CapError> {
        let path = resolve_confined(&self.root, rel.as_ref())?;
        Self::open(path)
    }
}

/// Real filesystem [`PublishStorage`] implementation over a confined [`WriteDir`] (`#247`).
impl PublishStorage for WriteDir {
    fn write_temp(&self, temp_name: &str, bytes: &[u8]) -> Result<(), StorageError> {
        let path = resolve_confined(&self.root, Path::new(temp_name))
            .map_err(|e| StorageError::Io(e.to_string()))?;
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent).map_err(|e| StorageError::Io(e.to_string()))?;
        }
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
        let path = resolve_confined(&self.root, Path::new(temp_name))
            .map_err(|e| StorageError::Io(e.to_string()))?;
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
        let from = resolve_confined(&self.root, Path::new(temp_name))
            .map_err(|e| StorageError::Io(e.to_string()))?;
        let to = resolve_confined(&self.root, Path::new(target_name))
            .map_err(|e| StorageError::Io(e.to_string()))?;
        if to.is_dir() {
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
}
