//! Descriptor-held Unix directory capabilities (`#261`).
//!
//! Unlike path-anchored [`crate::cap::ReadDir`] / [`crate::cap::WriteDir`],
//! [`ReadDirFd`] and [`WriteDirFd`] pin an open directory file descriptor
//! (`OwnedFd`) and execute every operation via `*at` syscalls (`openat`,
//! `statat`, `readlinkat`, `mkdirat`, `unlinkat`, `linkat`, `symlinkat`,
//! `renameat`, `renameat_with`, `openat2`, `fstat`, `fchmod`, `fsync`).
//!
//! Because operations are relative to the held descriptor rather than a path:
//! - Renaming or replacing the directory's path after opening never redirects
//!   subsequent operations on the held capability.
//! - Single-component [`EntryName`] validation prevents `..`, `/`, and NUL
//!   injection at compile/construction time while supporting arbitrary
//!   non-UTF-8 Unix filenames.
//! - Raw OS `errno` codes (`EXDEV`, `EEXIST`, `EACCES`, `ELOOP`, `ENOTEMPTY`,
//!   `EISDIR`, `ENOTDIR`, `ENOSYS`, `ENOENT`) are preserved through [`DirFdError`].
//! - Implemented entirely in safe Rust via `rustix::fs` (preserving
//!   `#![forbid(unsafe_code)]` on `crates/tauten`).

use std::ffi::{OsStr, OsString};
use std::fmt;
use std::fs::File;
use std::io;
#[cfg(target_os = "linux")]
use std::os::fd::AsRawFd as _;
use std::os::fd::{AsFd, BorrowedFd, OwnedFd};
use std::os::unix::ffi::{OsStrExt as _, OsStringExt as _};
use std::path::{Component, Path, PathBuf};
use std::sync::Arc;

use rustix::fs::{AtFlags, FileType, Mode, OFlags};
use rustix::io::Errno;

#[cfg(target_os = "linux")]
use rustix::fs::{RenameFlags, ResolveFlags};

const DIR_READ_FLAGS: OFlags = OFlags::RDONLY
    .union(OFlags::DIRECTORY)
    .union(OFlags::CLOEXEC);

#[cfg(target_os = "linux")]
const DIR_SEARCH_FLAGS: OFlags = OFlags::PATH.union(OFlags::DIRECTORY).union(OFlags::CLOEXEC);

#[cfg(not(target_os = "linux"))]
const DIR_SEARCH_FLAGS: OFlags = DIR_READ_FLAGS;

/// Error returned by [`ReadDirFd`] and [`WriteDirFd`] operations (`#261`).
///
/// Preserves the exact underlying [`io::Error`] (and its [`raw_os_error`](Self::raw_os_error))
/// so callers can branch on `EXDEV`, `EEXIST`, `EACCES`, `ELOOP`, `ENOTEMPTY`,
/// `EISDIR`, `ENOTDIR`, `ENOSYS`, or `ENOENT`.
#[derive(Debug)]
#[non_exhaustive]
pub enum DirFdError {
    /// Entry name was empty, `.`, `..`, or contained `/` or `\0`.
    InvalidEntryName(String),
    /// Relative path attempted to escape via leading `/` or `..`.
    PathEscape(String),
    /// Underlying OS error with original `errno` preserved.
    Io(io::Error),
}

impl DirFdError {
    /// Return the raw OS error code (`errno`) if this error originated from a syscall.
    pub fn raw_os_error(&self) -> Option<i32> {
        match self {
            Self::Io(e) => e.raw_os_error(),
            Self::InvalidEntryName(_) | Self::PathEscape(_) => None,
        }
    }

    /// Return the [`io::ErrorKind`] if this error originated from a syscall.
    pub fn io_kind(&self) -> Option<io::ErrorKind> {
        match self {
            Self::Io(e) => Some(e.kind()),
            Self::InvalidEntryName(_) | Self::PathEscape(_) => None,
        }
    }
}

impl fmt::Display for DirFdError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidEntryName(msg) => write!(f, "invalid directory entry name: {msg}"),
            Self::PathEscape(msg) => write!(f, "relative path escapes held directory: {msg}"),
            Self::Io(e) => write!(f, "{e}"),
        }
    }
}

impl std::error::Error for DirFdError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Io(e) => Some(e),
            Self::InvalidEntryName(_) | Self::PathEscape(_) => None,
        }
    }
}

impl From<io::Error> for DirFdError {
    fn from(err: io::Error) -> Self {
        Self::Io(err)
    }
}

impl From<Errno> for DirFdError {
    fn from(err: Errno) -> Self {
        Self::Io(io::Error::from(err))
    }
}

impl From<DirFdError> for io::Error {
    fn from(err: DirFdError) -> Self {
        match err {
            DirFdError::Io(e) => e,
            DirFdError::InvalidEntryName(msg) => io::Error::new(io::ErrorKind::InvalidInput, msg),
            DirFdError::PathEscape(msg) => io::Error::new(io::ErrorKind::PermissionDenied, msg),
        }
    }
}

/// Validated single-component Unix directory entry name (`#261`).
///
/// Guarantees at construction time that the name is non-empty, is neither `.`
/// nor `..`, and contains neither `/` nor `\0`, while preserving arbitrary
/// non-UTF-8 Unix byte sequences.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct EntryName(OsString);

impl EntryName {
    /// Validate and construct a single-component [`EntryName`].
    pub fn new(raw: impl Into<OsString>) -> Result<Self, DirFdError> {
        let os = raw.into();
        let bytes = os.as_bytes();
        if bytes.is_empty() {
            return Err(DirFdError::InvalidEntryName("entry name is empty".into()));
        }
        if bytes == b"." || bytes == b".." {
            return Err(DirFdError::InvalidEntryName(format!(
                "`{}` is not a valid single entry name",
                os.to_string_lossy()
            )));
        }
        if bytes.contains(&b'/') {
            return Err(DirFdError::InvalidEntryName(format!(
                "`{}` contains path separator `/`",
                os.to_string_lossy()
            )));
        }
        if bytes.contains(&0) {
            return Err(DirFdError::InvalidEntryName(
                "entry name contains NUL byte".into(),
            ));
        }
        Ok(Self(os))
    }

    pub fn as_os_str(&self) -> &OsStr {
        self.0.as_os_str()
    }

    pub fn as_bytes(&self) -> &[u8] {
        self.0.as_bytes()
    }

    pub fn into_os_string(self) -> OsString {
        self.0
    }
}

impl AsRef<OsStr> for EntryName {
    fn as_ref(&self) -> &OsStr {
        self.as_os_str()
    }
}

impl AsRef<Path> for EntryName {
    fn as_ref(&self) -> &Path {
        Path::new(self.as_os_str())
    }
}

impl TryFrom<&str> for EntryName {
    type Error = DirFdError;
    fn try_from(value: &str) -> Result<Self, Self::Error> {
        Self::new(value)
    }
}

impl TryFrom<String> for EntryName {
    type Error = DirFdError;
    fn try_from(value: String) -> Result<Self, Self::Error> {
        Self::new(value)
    }
}

impl TryFrom<&OsStr> for EntryName {
    type Error = DirFdError;
    fn try_from(value: &OsStr) -> Result<Self, Self::Error> {
        Self::new(value.to_os_string())
    }
}

impl TryFrom<OsString> for EntryName {
    type Error = DirFdError;
    fn try_from(value: OsString) -> Result<Self, Self::Error> {
        Self::new(value)
    }
}

impl fmt::Display for EntryName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.0.to_string_lossy())
    }
}

/// Compact Unix `stat` / `lstat` summary returned by [`ReadDirFd::stat`] and
/// [`ReadDirFd::lstat`] (`#261`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DirStat {
    pub dev: u64,
    pub ino: u64,
    pub mode: u32,
    pub len: u64,
    pub nlink: u64,
    pub mtime: i64,
    pub blocks: u64,
    pub is_file: bool,
    pub is_dir: bool,
    pub is_symlink: bool,
}

impl DirStat {
    /// `fstat(2)` any open file or directory descriptor (`&File`, `&OwnedFd`,
    /// `&ReadDirFd`, `&WriteDirFd`) (`#268`).
    pub fn from_fd(fd: impl AsFd) -> Result<Self, DirFdError> {
        Ok(dir_stat_from_raw(rustix::fs::fstat(fd)?))
    }
}

fn dir_stat_from_raw(st: rustix::fs::Stat) -> DirStat {
    let ft = FileType::from_raw_mode(st.st_mode);
    DirStat {
        dev: st.st_dev as u64,
        ino: st.st_ino as u64,
        mode: st.st_mode as u32,
        len: u64::try_from(st.st_size).unwrap_or(0),
        nlink: st.st_nlink as u64,
        mtime: st.st_mtime as i64,
        blocks: u64::try_from(st.st_blocks).unwrap_or(0),
        is_file: ft.is_file(),
        is_dir: ft.is_dir(),
        is_symlink: ft.is_symlink(),
    }
}

/// Options for Linux `openat2(2)` via [`ReadDirFd::open_beneath`] (`#261`).
///
/// Always enforces `RESOLVE_BENEATH` so resolution can never escape the held
/// directory descriptor.
#[cfg(target_os = "linux")]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct OpenBeneathFlags {
    pub write: bool,
    pub create: bool,
    pub exclusive: bool,
    pub directory: bool,
    pub no_follow: bool,
    pub no_symlinks: bool,
    pub no_xdev: bool,
    pub mode: u32,
}

#[cfg(target_os = "linux")]
impl OpenBeneathFlags {
    /// Open a file read-only beneath the held directory (`O_RDONLY | O_CLOEXEC`, `RESOLVE_BENEATH`).
    pub const fn read_file() -> Self {
        Self {
            write: false,
            create: false,
            exclusive: false,
            directory: false,
            no_follow: true,
            no_symlinks: false,
            no_xdev: false,
            mode: 0,
        }
    }

    /// Open a subdirectory read-only beneath the held directory (`O_RDONLY | O_DIRECTORY | O_CLOEXEC`, `RESOLVE_BENEATH`).
    pub const fn read_dir() -> Self {
        Self {
            write: false,
            create: false,
            exclusive: false,
            directory: true,
            no_follow: true,
            no_symlinks: false,
            no_xdev: false,
            mode: 0,
        }
    }

    /// Create a brand-new file exclusively beneath the held directory (`O_RDWR | O_CREAT | O_EXCL | O_NOFOLLOW | O_CLOEXEC`, `RESOLVE_BENEATH`).
    pub const fn create_new(mode: u32) -> Self {
        Self {
            write: true,
            create: true,
            exclusive: true,
            directory: false,
            no_follow: true,
            no_symlinks: false,
            no_xdev: false,
            mode,
        }
    }

    /// Forbid crossing any symlink during path resolution (`RESOLVE_NO_SYMLINKS`).
    pub const fn no_symlinks(mut self, enabled: bool) -> Self {
        self.no_symlinks = enabled;
        self
    }

    /// Forbid crossing mount points during path resolution (`RESOLVE_NO_XDEV`).
    pub const fn no_xdev(mut self, enabled: bool) -> Self {
        self.no_xdev = enabled;
        self
    }
}

fn open_dir_path_with_fallback(path: &Path) -> Result<OwnedFd, DirFdError> {
    match rustix::fs::open(path, DIR_READ_FLAGS, Mode::empty()) {
        Ok(fd) => Ok(fd),
        #[cfg(target_os = "linux")]
        Err(Errno::ACCESS) => Ok(rustix::fs::open(path, DIR_SEARCH_FLAGS, Mode::empty())?),
        Err(err) => Err(err.into()),
    }
}

fn open_dir_at_with_fallback(parent: &OwnedFd, name: &EntryName) -> Result<OwnedFd, DirFdError> {
    match rustix::fs::openat(
        parent,
        name.as_os_str(),
        DIR_READ_FLAGS | OFlags::NOFOLLOW,
        Mode::empty(),
    ) {
        Ok(fd) => Ok(fd),
        #[cfg(target_os = "linux")]
        Err(Errno::ACCESS) => Ok(rustix::fs::openat(
            parent,
            name.as_os_str(),
            DIR_SEARCH_FLAGS | OFlags::NOFOLLOW,
            Mode::empty(),
        )?),
        Err(err) => Err(err.into()),
    }
}

fn parse_rel_components(rel: &Path) -> Result<Vec<EntryName>, DirFdError> {
    let mut parts = Vec::new();
    for comp in rel.components() {
        match comp {
            Component::CurDir => {}
            Component::Normal(seg) => parts.push(EntryName::new(seg.to_os_string())?),
            Component::ParentDir | Component::RootDir | Component::Prefix(_) => {
                return Err(DirFdError::PathEscape(rel.display().to_string()));
            }
        }
    }
    Ok(parts)
}

/// Validate a relative path for explicit symlink-following operations (`#270`):
/// rejects empty paths and absolute paths (leading `/` would make `openat`
/// ignore the held directory descriptor). Relative `..` segments are permitted
/// here because symlink-following traversal explicitly allows crossing links.
fn validate_following_rel(rel: &Path) -> Result<&Path, DirFdError> {
    if rel.as_os_str().is_empty() {
        return Err(DirFdError::InvalidEntryName("path is empty".into()));
    }
    if rel.is_absolute() {
        return Err(DirFdError::PathEscape(rel.display().to_string()));
    }
    Ok(rel)
}

/// Descriptor-held read-only Unix directory capability (`#261`).
///
/// Root minting via [`ReadDirFd::open`] or [`ReadDirFd::open_search`] is
/// restricted to `#[tauten::startup]` (`TAU-S050`). Narrowing a held handle
/// via [`ReadDirFd::open_dir`] or [`ReadDirFd::open_dir_rel`] and performing
/// `*at` read operations on it are non-ambient (`fs.read` effect only).
#[derive(Debug, Clone)]
pub struct ReadDirFd(Arc<OwnedFd>);

impl AsFd for ReadDirFd {
    fn as_fd(&self) -> BorrowedFd<'_> {
        self.0.as_fd()
    }
}

impl ReadDirFd {
    /// Mint a descriptor-held read-only directory capability at `path`.
    ///
    /// Opens with `O_RDONLY | O_DIRECTORY | O_CLOEXEC`. On Linux, if listing
    /// permission is denied (`EACCES`), falls back to `O_PATH | O_DIRECTORY |
    /// O_CLOEXEC` so search-only (`0711`) directories can still be traversed.
    ///
    /// Must only be called inside `#[tauten::startup]` (`TAU-S050`).
    pub fn open(path: impl AsRef<Path>) -> Result<Self, DirFdError> {
        Ok(Self(Arc::new(open_dir_path_with_fallback(path.as_ref())?)))
    }

    /// Mint a search-only descriptor handle (`O_PATH | O_DIRECTORY | O_CLOEXEC`
    /// on Linux; `O_RDONLY | O_DIRECTORY | O_CLOEXEC` on non-Linux Unix) for a
    /// root anchor directory that is traversed by name rather than listed.
    ///
    /// Must only be called inside `#[tauten::startup]` (`TAU-S050`).
    pub fn open_search(path: impl AsRef<Path>) -> Result<Self, DirFdError> {
        let fd = rustix::fs::open(path.as_ref(), DIR_SEARCH_FLAGS, Mode::empty())?;
        Ok(Self(Arc::new(fd)))
    }

    /// Narrow to an immediate child directory without following symlinks (`O_NOFOLLOW`).
    ///
    /// On Linux, falls back to `O_PATH` if the child is search-only (`0711`, `EACCES`).
    pub fn open_dir(&self, name: &EntryName) -> Result<Self, DirFdError> {
        Ok(Self(Arc::new(open_dir_at_with_fallback(&self.0, name)?)))
    }

    /// Narrow through a validated multi-segment relative path (no leading `/`
    /// or `..`), opening each segment with `O_NOFOLLOW` and `0711` search fallback.
    pub fn open_dir_rel(&self, rel: impl AsRef<Path>) -> Result<Self, DirFdError> {
        let parts = parse_rel_components(rel.as_ref())?;
        if parts.is_empty() {
            return Ok(self.clone());
        }
        let mut cur = self.clone();
        for part in parts {
            cur = cur.open_dir(&part)?;
        }
        Ok(cur)
    }

    /// Open a regular file entry read-only without following symlinks (`O_NOFOLLOW`),
    /// returning both the open [`File`] and the [`DirStat`] from the `fstat(2)`
    /// already performed to reject directories (`EISDIR`) and FIFOs/special files
    /// (`EINVAL`) (`#268`).
    pub fn open_file_with_stat(&self, name: &EntryName) -> Result<(File, DirStat), DirFdError> {
        let fd = rustix::fs::openat(
            &self.0,
            name.as_os_str(),
            OFlags::RDONLY | OFlags::NOFOLLOW | OFlags::NONBLOCK | OFlags::CLOEXEC,
            Mode::empty(),
        )?;
        let stat = DirStat::from_fd(&fd)?;
        if stat.is_file {
            Ok((File::from(fd), stat))
        } else if stat.is_dir {
            Err(Errno::ISDIR.into())
        } else {
            Err(Errno::INVAL.into())
        }
    }

    /// Open a regular file entry read-only without following symlinks (`O_NOFOLLOW`).
    ///
    /// Opens with `O_NONBLOCK` and verifies `fstat` is a regular file so a FIFO
    /// or device node at `name` fails immediately with `EINVAL` (and a directory
    /// fails with `EISDIR`) instead of blocking.
    pub fn open_file(&self, name: &EntryName) -> Result<File, DirFdError> {
        self.open_file_with_stat(name).map(|(file, _)| file)
    }

    /// Open a regular file relative to this held directory, explicitly
    /// following symbolic links in intermediate and final components (`#270`).
    ///
    /// Rejects empty or absolute paths (so `openat` never ignores the held
    /// descriptor), and verifies `fstat` is a regular file (`EISDIR` for
    /// directories, `EINVAL` for FIFOs/special files).
    pub fn open_file_with_stat_following(
        &self,
        rel: impl AsRef<Path>,
    ) -> Result<(File, DirStat), DirFdError> {
        let rel = validate_following_rel(rel.as_ref())?;
        let fd = rustix::fs::openat(
            &self.0,
            rel,
            OFlags::RDONLY | OFlags::NONBLOCK | OFlags::CLOEXEC,
            Mode::empty(),
        )?;
        let stat = DirStat::from_fd(&fd)?;
        if stat.is_file {
            Ok((File::from(fd), stat))
        } else if stat.is_dir {
            Err(Errno::ISDIR.into())
        } else {
            Err(Errno::INVAL.into())
        }
    }

    /// Open a regular file relative to this held directory, explicitly
    /// following symbolic links (`#270`).
    pub fn open_file_following(&self, rel: impl AsRef<Path>) -> Result<File, DirFdError> {
        self.open_file_with_stat_following(rel)
            .map(|(file, _)| file)
    }

    /// Open a directory relative to this held directory, explicitly following
    /// symbolic links (`#270`). On Linux, falls back to `O_PATH` on `EACCES`
    /// for search-only (`0711`) directories.
    pub fn open_dir_following(&self, rel: impl AsRef<Path>) -> Result<Self, DirFdError> {
        let rel = validate_following_rel(rel.as_ref())?;
        let fd = match rustix::fs::openat(&self.0, rel, DIR_READ_FLAGS, Mode::empty()) {
            Ok(fd) => fd,
            #[cfg(target_os = "linux")]
            Err(Errno::ACCESS) => {
                rustix::fs::openat(&self.0, rel, DIR_SEARCH_FLAGS, Mode::empty())?
            }
            Err(err) => return Err(err.into()),
        };
        Ok(Self(Arc::new(fd)))
    }

    /// `fstatat(2)` a relative path, explicitly following symbolic links (`#270`).
    pub fn stat_following(&self, rel: impl AsRef<Path>) -> Result<DirStat, DirFdError> {
        let rel = validate_following_rel(rel.as_ref())?;
        let st = rustix::fs::statat(&self.0, rel, AtFlags::empty())?;
        Ok(dir_stat_from_raw(st))
    }

    /// Resolve a relative path (crossing symbolic links) to the kernel's
    /// canonical absolute path for the opened object via `/proc/self/fd/<fd>`,
    /// verifying by `(st_dev, st_ino)` that the resolved path still names the
    /// exact object opened and returning `ENOENT` if it was removed or
    /// replaced in between (`#270`).
    #[cfg(target_os = "linux")]
    pub fn resolve(&self, rel: impl AsRef<Path>) -> Result<PathBuf, DirFdError> {
        let rel = validate_following_rel(rel.as_ref())?;
        let opened =
            rustix::fs::openat(&self.0, rel, OFlags::PATH | OFlags::CLOEXEC, Mode::empty())?;
        let held = rustix::fs::fstat(&opened)?;
        let proc_link = format!("/proc/self/fd/{}", opened.as_raw_fd());
        let raw_target = rustix::fs::readlink(&proc_link, Vec::new())?;
        let target = PathBuf::from(OsString::from_vec(raw_target.into_bytes()));
        let named = rustix::fs::lstat(&target)?;
        if (named.st_dev, named.st_ino) != (held.st_dev, held.st_ino) {
            return Err(Errno::NOENT.into());
        }
        Ok(target)
    }

    /// Open an immediate entry read-only without following symlinks, returning
    /// the raw [`OwnedFd`] without regular-file filtering.
    pub fn open_file_raw(&self, name: &EntryName) -> Result<OwnedFd, DirFdError> {
        Ok(rustix::fs::openat(
            &self.0,
            name.as_os_str(),
            OFlags::RDONLY | OFlags::NOFOLLOW | OFlags::CLOEXEC,
            Mode::empty(),
        )?)
    }

    /// `fstat(2)` the held directory descriptor itself.
    pub fn stat(&self) -> Result<DirStat, DirFdError> {
        Ok(dir_stat_from_raw(rustix::fs::fstat(&self.0)?))
    }

    /// `fstatat(2)` an immediate entry without following symlinks (`AT_SYMLINK_NOFOLLOW`).
    pub fn lstat(&self, name: &EntryName) -> Result<DirStat, DirFdError> {
        let st = rustix::fs::statat(&self.0, name.as_os_str(), AtFlags::SYMLINK_NOFOLLOW)?;
        Ok(dir_stat_from_raw(st))
    }

    /// `readlinkat(2)` an immediate symbolic link entry.
    pub fn read_link(&self, name: &EntryName) -> Result<PathBuf, DirFdError> {
        let target = rustix::fs::readlinkat(&self.0, name.as_os_str(), Vec::new())?;
        Ok(PathBuf::from(OsString::from_vec(target.into_bytes())))
    }

    /// List immediate entries of the held directory (sorted, excluding `.` and `..`).
    ///
    /// On Linux, an `O_PATH` search-only handle returns `EACCES` rather than `EBADF`.
    pub fn read_dir(&self) -> Result<Vec<EntryName>, DirFdError> {
        let map_err = |err: Errno| -> DirFdError {
            match err {
                Errno::BADF => Errno::ACCESS.into(),
                other => other.into(),
            }
        };
        let mut entries = Vec::new();
        for entry in rustix::fs::Dir::read_from(&self.0).map_err(map_err)? {
            let entry = entry.map_err(map_err)?;
            let bytes = entry.file_name().to_bytes();
            if bytes == b"." || bytes == b".." {
                continue;
            }
            entries.push(EntryName::new(OsString::from_vec(bytes.to_vec()))?);
        }
        entries.sort();
        Ok(entries)
    }

    /// Linux `openat2(2)` strictly confined beneath this directory (`RESOLVE_BENEATH`).
    ///
    /// Because `ReadDirFd` is read-only, setting `opts.write` or `opts.create`
    /// is rejected with `EACCES` (use [`WriteDirFd::open_beneath`] for writable opens).
    #[cfg(target_os = "linux")]
    pub fn open_beneath(
        &self,
        rel: impl AsRef<Path>,
        opts: OpenBeneathFlags,
    ) -> Result<OwnedFd, DirFdError> {
        if opts.write || opts.create || opts.exclusive {
            return Err(Errno::ACCESS.into());
        }
        open_beneath_inner(&self.0, rel.as_ref(), opts)
    }
}

#[cfg(target_os = "linux")]
fn open_beneath_inner(
    dir: &OwnedFd,
    rel: &Path,
    opts: OpenBeneathFlags,
) -> Result<OwnedFd, DirFdError> {
    let mut oflags = OFlags::CLOEXEC;
    if opts.write {
        oflags |= OFlags::RDWR;
    } else {
        oflags |= OFlags::RDONLY;
    }
    if opts.create {
        oflags |= OFlags::CREATE;
    }
    if opts.exclusive {
        oflags |= OFlags::EXCL;
    }
    if opts.directory {
        oflags |= OFlags::DIRECTORY;
    }
    if opts.no_follow {
        oflags |= OFlags::NOFOLLOW;
    }
    let mut resolve = ResolveFlags::BENEATH;
    if opts.no_symlinks {
        resolve |= ResolveFlags::NO_SYMLINKS;
    }
    if opts.no_xdev {
        resolve |= ResolveFlags::NO_XDEV;
    }
    let mode = if opts.create {
        Mode::from_raw_mode(opts.mode)
    } else {
        Mode::empty()
    };
    Ok(rustix::fs::openat2(dir, rel, oflags, mode, resolve)?)
}

/// Descriptor-held read/write Unix directory capability (`#261`).
///
/// Root minting via [`WriteDirFd::open`] or [`WriteDirFd::open_search`] is
/// restricted to `#[tauten::startup]` (`TAU-S050`). Narrowing a held handle
/// via [`WriteDirFd::open_dir`], [`WriteDirFd::open_dir_rel`], or
/// [`WriteDirFd::as_read_dir`] and performing `*at` mutations on it are
/// non-ambient.
#[derive(Debug, Clone)]
pub struct WriteDirFd(ReadDirFd);

impl AsFd for WriteDirFd {
    fn as_fd(&self) -> BorrowedFd<'_> {
        self.0.as_fd()
    }
}

impl WriteDirFd {
    /// Mint a descriptor-held read/write directory capability at `path`.
    ///
    /// Must only be called inside `#[tauten::startup]` (`TAU-S050`).
    pub fn open(path: impl AsRef<Path>) -> Result<Self, DirFdError> {
        Ok(Self(ReadDirFd::open(path)?))
    }

    /// Mint a search-only writable root anchor (`O_PATH` on Linux).
    ///
    /// Must only be called inside `#[tauten::startup]` (`TAU-S050`).
    pub fn open_search(path: impl AsRef<Path>) -> Result<Self, DirFdError> {
        Ok(Self(ReadDirFd::open_search(path)?))
    }

    /// Attenuate this write handle into a read-only [`ReadDirFd`] (`0` effect, no syscall).
    pub fn as_read_dir(&self) -> ReadDirFd {
        self.0.clone()
    }

    /// Narrow to an immediate child directory without following symlinks (`O_NOFOLLOW`).
    pub fn open_dir(&self, name: &EntryName) -> Result<Self, DirFdError> {
        Ok(Self(self.0.open_dir(name)?))
    }

    /// Narrow through a validated multi-segment relative path (no leading `/` or `..`).
    pub fn open_dir_rel(&self, rel: impl AsRef<Path>) -> Result<Self, DirFdError> {
        Ok(Self(self.0.open_dir_rel(rel)?))
    }

    pub fn open_file_with_stat(&self, name: &EntryName) -> Result<(File, DirStat), DirFdError> {
        self.0.open_file_with_stat(name)
    }

    pub fn open_file(&self, name: &EntryName) -> Result<File, DirFdError> {
        self.0.open_file(name)
    }

    /// Open a regular file relative to this held directory, explicitly
    /// following symbolic links (`#270`), returning both the file and its stat.
    pub fn open_file_with_stat_following(
        &self,
        rel: impl AsRef<Path>,
    ) -> Result<(File, DirStat), DirFdError> {
        self.0.open_file_with_stat_following(rel)
    }

    /// Open a regular file relative to this held directory, explicitly
    /// following symbolic links (`#270`).
    pub fn open_file_following(&self, rel: impl AsRef<Path>) -> Result<File, DirFdError> {
        self.0.open_file_following(rel)
    }

    /// Open a writable directory relative to this held directory, explicitly
    /// following symbolic links (`#270`).
    pub fn open_dir_following(&self, rel: impl AsRef<Path>) -> Result<Self, DirFdError> {
        Ok(Self(self.0.open_dir_following(rel)?))
    }

    /// `fstatat(2)` a relative path, explicitly following symbolic links (`#270`).
    pub fn stat_following(&self, rel: impl AsRef<Path>) -> Result<DirStat, DirFdError> {
        self.0.stat_following(rel)
    }

    /// Resolve a relative path (crossing symbolic links) to the kernel's
    /// canonical path for the opened object (`#270`).
    #[cfg(target_os = "linux")]
    pub fn resolve(&self, rel: impl AsRef<Path>) -> Result<PathBuf, DirFdError> {
        self.0.resolve(rel)
    }

    /// Create a relative directory path and any missing parent directories
    /// beneath this held directory (`#270`).
    ///
    /// Rejects absolute paths and `..` components with [`DirFdError::PathEscape`].
    /// Existing ancestor directories succeed even when their parent cannot be
    /// written to (`EROFS`, `EACCES`). Existing non-directory components fail
    /// with `ENOTDIR`.
    pub fn create_dir_all(&self, rel: impl AsRef<Path>, mode: u32) -> Result<(), DirFdError> {
        let parts = parse_rel_components(rel.as_ref())?;
        let mut made = PathBuf::new();
        for part in parts {
            made.push(part.as_os_str());
            match rustix::fs::mkdirat(&self.0.0, &made, Mode::from_raw_mode(mode)) {
                Ok(()) => {}
                Err(Errno::EXIST) => {
                    if !self.0.stat_following(&made).is_ok_and(|st| st.is_dir) {
                        return Err(Errno::NOTDIR.into());
                    }
                }
                Err(err) => {
                    if !self.0.stat_following(&made).is_ok_and(|st| st.is_dir) {
                        return Err(err.into());
                    }
                }
            }
        }
        Ok(())
    }

    pub fn open_file_raw(&self, name: &EntryName) -> Result<OwnedFd, DirFdError> {
        self.0.open_file_raw(name)
    }

    pub fn stat(&self) -> Result<DirStat, DirFdError> {
        self.0.stat()
    }

    pub fn lstat(&self, name: &EntryName) -> Result<DirStat, DirFdError> {
        self.0.lstat(name)
    }

    pub fn read_link(&self, name: &EntryName) -> Result<PathBuf, DirFdError> {
        self.0.read_link(name)
    }

    pub fn read_dir(&self) -> Result<Vec<EntryName>, DirFdError> {
        self.0.read_dir()
    }

    /// Linux `openat2(2)` strictly confined beneath this writable directory (`RESOLVE_BENEATH`).
    #[cfg(target_os = "linux")]
    pub fn open_beneath(
        &self,
        rel: impl AsRef<Path>,
        opts: OpenBeneathFlags,
    ) -> Result<OwnedFd, DirFdError> {
        open_beneath_inner(&self.0.0, rel.as_ref(), opts)
    }

    /// Exclusively create a new regular file (`O_RDWR | O_CREAT | O_EXCL | O_NOFOLLOW | O_CLOEXEC`).
    ///
    /// Fails with `EEXIST` if `name` already exists (even as a dangling symlink).
    pub fn create_file_new(&self, name: &EntryName, mode: u32) -> Result<File, DirFdError> {
        let fd = rustix::fs::openat(
            &self.0.0,
            name.as_os_str(),
            OFlags::RDWR | OFlags::CREATE | OFlags::EXCL | OFlags::NOFOLLOW | OFlags::CLOEXEC,
            Mode::from_raw_mode(mode),
        )?;
        Ok(File::from(fd))
    }

    /// Create an immediate subdirectory (`mkdirat(2)`).
    pub fn mkdir(&self, name: &EntryName, mode: u32) -> Result<(), DirFdError> {
        Ok(rustix::fs::mkdirat(
            &self.0.0,
            name.as_os_str(),
            Mode::from_raw_mode(mode),
        )?)
    }

    /// Remove an immediate empty subdirectory (`unlinkat(2)` with `AT_REMOVEDIR`).
    pub fn rmdir(&self, name: &EntryName) -> Result<(), DirFdError> {
        Ok(rustix::fs::unlinkat(
            &self.0.0,
            name.as_os_str(),
            AtFlags::REMOVEDIR,
        )?)
    }

    /// Unlink an immediate file or symlink (`unlinkat(2)`).
    pub fn unlink(&self, name: &EntryName) -> Result<(), DirFdError> {
        Ok(rustix::fs::unlinkat(
            &self.0.0,
            name.as_os_str(),
            AtFlags::empty(),
        )?)
    }

    /// Create a symbolic link at `name` pointing to `target` (`symlinkat(2)`).
    pub fn symlink(&self, target: impl AsRef<Path>, name: &EntryName) -> Result<(), DirFdError> {
        Ok(rustix::fs::symlinkat(
            target.as_ref(),
            &self.0.0,
            name.as_os_str(),
        )?)
    }

    /// Create a hard link from `name` in `self` to `dst_name` in `dst_dir` (`linkat(2)`).
    pub fn link_to(
        &self,
        name: &EntryName,
        dst_dir: &WriteDirFd,
        dst_name: &EntryName,
    ) -> Result<(), DirFdError> {
        Ok(rustix::fs::linkat(
            &self.0.0,
            name.as_os_str(),
            &dst_dir.0.0,
            dst_name.as_os_str(),
            AtFlags::empty(),
        )?)
    }

    /// Atomically rename `name` in `self` to `dst_name` in `dst_dir` (`renameat(2)`).
    pub fn rename_to(
        &self,
        name: &EntryName,
        dst_dir: &WriteDirFd,
        dst_name: &EntryName,
    ) -> Result<(), DirFdError> {
        Ok(rustix::fs::renameat(
            &self.0.0,
            name.as_os_str(),
            &dst_dir.0.0,
            dst_name.as_os_str(),
        )?)
    }

    /// Linux `renameat2(2)` with `RENAME_NOREPLACE` (fails with `EEXIST` if `dst_name` exists).
    #[cfg(target_os = "linux")]
    pub fn rename_noreplace_to(
        &self,
        name: &EntryName,
        dst_dir: &WriteDirFd,
        dst_name: &EntryName,
    ) -> Result<(), DirFdError> {
        Ok(rustix::fs::renameat_with(
            &self.0.0,
            name.as_os_str(),
            &dst_dir.0.0,
            dst_name.as_os_str(),
            RenameFlags::NOREPLACE,
        )?)
    }

    /// Linux `renameat2(2)` with `RENAME_EXCHANGE` (atomically swaps two existing entries).
    #[cfg(target_os = "linux")]
    pub fn rename_exchange_to(
        &self,
        name: &EntryName,
        dst_dir: &WriteDirFd,
        dst_name: &EntryName,
    ) -> Result<(), DirFdError> {
        Ok(rustix::fs::renameat_with(
            &self.0.0,
            name.as_os_str(),
            &dst_dir.0.0,
            dst_name.as_os_str(),
            RenameFlags::EXCHANGE,
        )?)
    }

    /// Change the permission bits of the held directory itself (`fchmod(2)`).
    pub fn set_mode(&self, mode: u32) -> Result<(), DirFdError> {
        Ok(rustix::fs::fchmod(&self.0.0, Mode::from_raw_mode(mode))?)
    }

    /// Flush directory metadata changes to disk (`fsync(2)`).
    pub fn sync(&self) -> Result<(), DirFdError> {
        Ok(rustix::fs::fsync(&self.0.0)?)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;
    use std::io::{Read as _, Write as _};
    use std::process::Command;

    fn fresh_dir(tag: &str) -> PathBuf {
        let p = std::env::temp_dir().join(format!("tauten-dirfd-{tag}-{}", std::process::id()));
        let _ = fs::remove_dir_all(&p);
        fs::create_dir_all(&p).unwrap();
        p
    }

    #[test]
    fn entry_name_rejects_traversal_separators_and_nul_and_accepts_non_utf8() {
        for bad in ["", ".", "..", "a/b", "/abs", "a/", "/"] {
            assert!(
                matches!(EntryName::new(bad), Err(DirFdError::InvalidEntryName(_))),
                "expected InvalidEntryName for `{bad}`"
            );
        }
        assert!(matches!(
            EntryName::new(OsString::from_vec(b"bad\0name".to_vec())),
            Err(DirFdError::InvalidEntryName(_))
        ));

        let ok = EntryName::new("notes.txt").unwrap();
        assert_eq!(ok.as_os_str(), OsStr::new("notes.txt"));
        assert_eq!(ok.to_string(), "notes.txt");

        let non_utf8 = EntryName::new(OsString::from_vec(vec![b'f', 0xff, b'x'])).unwrap();
        assert_eq!(non_utf8.as_bytes(), &[b'f', 0xff, b'x']);
    }

    #[test]
    fn replacing_directory_path_after_open_does_not_redirect_held_descriptor() {
        // #261 Acceptance #3: planted rename test proving true descriptor pinning.
        let base = fresh_dir("pinned");
        let target = base.join("held");
        let moved = base.join("moved");
        fs::create_dir(&target).unwrap();
        fs::write(target.join("secret.txt"), b"original-inode").unwrap();

        let rd = ReadDirFd::open(&target).unwrap();
        let wd = WriteDirFd::open(&target).unwrap();

        // Replace `held` on disk with a brand-new directory containing decoy content!
        fs::rename(&target, &moved).unwrap();
        fs::create_dir(&target).unwrap();
        fs::write(target.join("secret.txt"), b"decoy-content").unwrap();

        // Operations on the held descriptors MUST still see `original-inode` and
        // write into `moved`, NEVER into the decoy directory at `held`.
        let secret = EntryName::new("secret.txt").unwrap();
        let mut buf = String::new();
        rd.open_file(&secret)
            .unwrap()
            .read_to_string(&mut buf)
            .unwrap();
        assert_eq!(buf, "original-inode");
        assert_eq!(rd.read_dir().unwrap(), vec![secret.clone()]);

        let created = EntryName::new("created.txt").unwrap();
        let mut f = wd.create_file_new(&created, 0o600).unwrap();
        f.write_all(b"written-to-pinned").unwrap();
        wd.sync().unwrap();

        assert!(moved.join("created.txt").is_file());
        assert!(
            !target.join("created.txt").exists(),
            "held WriteDirFd must not follow the replaced path"
        );

        let _ = fs::remove_dir_all(&base);
    }

    #[test]
    fn dir_fd_ops_preserve_raw_errno_and_support_cross_dir_rename_link_and_open_beneath() {
        let base = fresh_dir("ops");
        let a_path = base.join("a");
        let b_path = base.join("b");
        fs::create_dir(&a_path).unwrap();
        fs::create_dir(&b_path).unwrap();

        let dir_a = WriteDirFd::open(&a_path).unwrap();
        let dir_b = WriteDirFd::open(&b_path).unwrap();

        let f1 = EntryName::new("one.txt").unwrap();
        let f2 = EntryName::new("two.txt").unwrap();
        let sub = EntryName::new("sub").unwrap();
        let link = EntryName::new("sym").unwrap();

        // 1. Exclusive create + EEXIST raw errno preservation + DirStat::from_fd / open_file_with_stat (#268).
        let mut handle = dir_a.create_file_new(&f1, 0o640).unwrap();
        handle.write_all(b"hello").unwrap();
        let st_from_handle = DirStat::from_fd(&handle).unwrap();
        assert!(st_from_handle.is_file && st_from_handle.len == 5);
        drop(handle);

        let (mut opened, st_opened) = dir_a.open_file_with_stat(&f1).unwrap();
        assert_eq!(st_opened.ino, st_from_handle.ino);
        assert_eq!(st_opened.len, 5);
        let mut read_back = String::new();
        opened.read_to_string(&mut read_back).unwrap();
        assert_eq!(read_back, "hello");
        drop(opened);

        let eexist = dir_a.create_file_new(&f1, 0o640).unwrap_err();
        assert_eq!(eexist.raw_os_error(), Some(Errno::EXIST.raw_os_error()));
        assert_eq!(eexist.io_kind(), Some(io::ErrorKind::AlreadyExists));

        // 2. Hard link across two held WriteDirFds shares inode.
        dir_a.link_to(&f1, &dir_b, &f2).unwrap();
        let st_a = dir_a.lstat(&f1).unwrap();
        let st_b = dir_b.lstat(&f2).unwrap();
        assert!(st_a.is_file);
        assert_eq!((st_a.dev, st_a.ino), (st_b.dev, st_b.ino));

        // 3. Symlink + lstat + read_link + O_NOFOLLOW ELOOP on open_file.
        dir_a.symlink("one.txt", &link).unwrap();
        assert!(dir_a.lstat(&link).unwrap().is_symlink);
        assert_eq!(dir_a.read_link(&link).unwrap(), PathBuf::from("one.txt"));
        let eloop = dir_a.open_file(&link).unwrap_err();
        assert_eq!(eloop.raw_os_error(), Some(Errno::LOOP.raw_os_error()));

        // 4. Subdirectory narrowing + non-empty rmdir ENOTEMPTY + cleanup.
        dir_a.mkdir(&sub, 0o700).unwrap();
        let child = dir_a.open_dir(&sub).unwrap();
        child.create_file_new(&f1, 0o600).unwrap();
        let non_empty = dir_a.rmdir(&sub).unwrap_err();
        assert_eq!(
            non_empty.raw_os_error(),
            Some(Errno::NOTEMPTY.raw_os_error())
        );
        child.unlink(&f1).unwrap();
        dir_a.rmdir(&sub).unwrap();

        // 5. Relative path escape rejected before any syscall.
        assert!(matches!(
            dir_a.open_dir_rel("../b"),
            Err(DirFdError::PathEscape(_))
        ));
        assert!(matches!(
            dir_a.open_dir_rel("/etc"),
            Err(DirFdError::PathEscape(_))
        ));

        // 6. open_file rejects directories with EISDIR and FIFOs with EINVAL (non-blocking).
        dir_a.mkdir(&sub, 0o700).unwrap();
        let isdir = dir_a.open_file(&sub).unwrap_err();
        assert_eq!(isdir.raw_os_error(), Some(Errno::ISDIR.raw_os_error()));
        let fifo_path = a_path.join("pipe.fifo");
        if Command::new("mkfifo")
            .arg(&fifo_path)
            .status()
            .is_ok_and(|s| s.success())
        {
            let fifo_name = EntryName::new("pipe.fifo").unwrap();
            let fifo_err = dir_a.open_file(&fifo_name).unwrap_err();
            assert_eq!(fifo_err.raw_os_error(), Some(Errno::INVAL.raw_os_error()));
            dir_a.unlink(&fifo_name).unwrap();
        }
        dir_a.rmdir(&sub).unwrap();

        // 7. Linux-specific renameat2 (NOREPLACE & EXCHANGE) + openat2 (RESOLVE_BENEATH).
        #[cfg(target_os = "linux")]
        {
            let norep = dir_a.rename_noreplace_to(&f1, &dir_b, &f2).unwrap_err();
            assert_eq!(norep.raw_os_error(), Some(Errno::EXIST.raw_os_error()));

            let f3 = EntryName::new("three.txt").unwrap();
            let mut h3 = dir_b.create_file_new(&f3, 0o600).unwrap();
            h3.write_all(b"world").unwrap();
            drop(h3);

            dir_a.rename_exchange_to(&f1, &dir_b, &f3).unwrap();
            let mut s1 = String::new();
            dir_a
                .open_file(&f1)
                .unwrap()
                .read_to_string(&mut s1)
                .unwrap();
            assert_eq!(s1, "world");

            // RESOLVE_BENEATH blocks `..` escape with EXDEV.
            let esc = dir_a
                .as_read_dir()
                .open_beneath("../b/two.txt", OpenBeneathFlags::read_file())
                .unwrap_err();
            assert_eq!(esc.raw_os_error(), Some(Errno::XDEV.raw_os_error()));

            // ReadDirFd::open_beneath refuses write/create flags with EACCES.
            let ro_deny = dir_a
                .as_read_dir()
                .open_beneath("new.txt", OpenBeneathFlags::create_new(0o600))
                .unwrap_err();
            assert_eq!(ro_deny.raw_os_error(), Some(Errno::ACCESS.raw_os_error()));
        }

        // 8. O_PATH search-only handle can traverse children (`open_dir` + `open_file`),
        //    while `read_dir()` maps EBADF to EACCES on Linux.
        let search_root = ReadDirFd::open_search(&base).unwrap();
        let via_search = search_root.open_dir(&EntryName::new("b").unwrap()).unwrap();
        assert!(via_search.lstat(&f2).unwrap().is_file);
        #[cfg(target_os = "linux")]
        {
            let list_err = search_root.read_dir().unwrap_err();
            assert_eq!(list_err.raw_os_error(), Some(Errno::ACCESS.raw_os_error()));
        }

        let _ = fs::remove_dir_all(&base);
    }

    #[test]
    fn following_methods_resolve_and_create_dir_all_handle_symlinks_and_readonly_ancestors() {
        let base = fresh_dir("following");
        let wd = WriteDirFd::open(&base).unwrap();
        let rd = wd.as_read_dir();

        // Build `real/file`, `real/odd (deleted)`, `dir -> real`, `link -> dir/file`, `dangling -> nowhere`.
        wd.create_dir_all("real", 0o700).unwrap();
        fs::write(base.join("real/file"), b"hello-link").unwrap();
        fs::write(base.join("real/odd (deleted)"), b"odd").unwrap();
        wd.symlink("real", &EntryName::new("dir").unwrap()).unwrap();
        wd.symlink("dir/file", &EntryName::new("link").unwrap())
            .unwrap();
        wd.symlink("nowhere", &EntryName::new("dangling").unwrap())
            .unwrap();

        // 1. Absolute paths are rejected so `openat` never silently ignores the held root.
        assert!(matches!(
            rd.open_file_following("/etc/hosts"),
            Err(DirFdError::PathEscape(_))
        ));
        assert!(matches!(
            rd.open_dir_following("/tmp"),
            Err(DirFdError::PathEscape(_))
        ));
        assert!(matches!(
            rd.stat_following("/tmp"),
            Err(DirFdError::PathEscape(_))
        ));
        assert!(matches!(
            wd.create_dir_all("/tmp/nope", 0o700),
            Err(DirFdError::PathEscape(_))
        ));
        assert!(matches!(
            wd.create_dir_all("../escape", 0o700),
            Err(DirFdError::PathEscape(_))
        ));

        // 2. Explicit `*_following` methods cross symlinks cleanly.
        let (mut f, st) = rd.open_file_with_stat_following("link").unwrap();
        assert!(st.is_file && st.len == 10);
        let mut content = String::new();
        f.read_to_string(&mut content).unwrap();
        assert_eq!(content, "hello-link");

        let followed_dir = rd.open_dir_following("dir").unwrap();
        assert!(
            followed_dir
                .lstat(&EntryName::new("file").unwrap())
                .unwrap()
                .is_file
        );
        assert!(rd.stat_following("dir").unwrap().is_dir);
        assert!(rd.stat_following("link").unwrap().is_file);
        assert_eq!(
            rd.stat_following("dangling").unwrap_err().io_kind(),
            Some(io::ErrorKind::NotFound)
        );

        // 3. Linux `resolve` returns canonical path matching `canonicalize` (including `odd (deleted)`).
        #[cfg(target_os = "linux")]
        {
            for rel in [
                "real/file",
                "dir/file",
                "link",
                "dir/../link",
                "dir",
                "real/odd (deleted)",
            ] {
                assert_eq!(
                    rd.resolve(rel).unwrap(),
                    base.join(rel).canonicalize().unwrap(),
                    "resolve mismatch for `{rel}`"
                );
            }
            assert_eq!(
                rd.resolve("dangling").unwrap_err().io_kind(),
                Some(io::ErrorKind::NotFound)
            );
            assert_eq!(
                rd.resolve("absent").unwrap_err().io_kind(),
                Some(io::ErrorKind::NotFound)
            );
        }

        // 4. `create_dir_all` creates nested dirs, fails with ENOTDIR through a regular file,
        //    and succeeds when an existing ancestor directory is read-only (0o555, EACCES, #270 #3).
        wd.create_dir_all("a/b/c", 0o700).unwrap();
        wd.create_dir_all("a/b/c", 0o700).unwrap();
        assert!(rd.stat_following("a/b/c").unwrap().is_dir);
        assert_eq!(
            wd.create_dir_all("real/file/below", 0o700)
                .unwrap_err()
                .raw_os_error(),
            Some(Errno::NOTDIR.raw_os_error())
        );

        // Read-only ancestor test: `ro/rw` exists, `ro` is 0o555, `create_dir_all("ro/rw/leaf")` succeeds!
        wd.create_dir_all("ro/rw", 0o700).unwrap();
        let ro_dir = wd.open_dir(&EntryName::new("ro").unwrap()).unwrap();
        ro_dir.set_mode(0o555).unwrap();
        let ro_res = wd.create_dir_all("ro/rw/leaf", 0o700);
        // Restore writable mode before asserting/cleaning up so tempdir removal succeeds.
        ro_dir.set_mode(0o700).unwrap();
        ro_res.unwrap();
        assert!(rd.stat_following("ro/rw/leaf").unwrap().is_dir);

        let _ = fs::remove_dir_all(&base);
    }
}
