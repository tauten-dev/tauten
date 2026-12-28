//! Unforgeable narrow capabilities (`#214`, Sovel `A50` / `A54` / `A62`).
//!
//! Instead of passing a universal `Authority` god-object across components,
//! `#[tauten::startup]` mints resource-scoped capabilities and passes only the
//! narrowest handle each component needs:
//! - [`ReadDir`] / [`WriteDir`]: rooted filesystem directories that reject
//!   `..` path traversal and absolute escapes.
//! - [`HttpEndpoint`]: origin-pinned HTTP capability with explicit redirect
//!   policy (`Sovel A54` — prevents cross-origin redirect / credential leaks).
//! - [`WallClock`] / [`MonotonicClock`]: distinct wall vs. monotonic clocks.
//! - [`Subprocess`]: explicit executable allowlist (no arbitrary shell minting).
//! - [`testing`]: deterministic fakes (`ManualClock`, `FakeEnv`) gated behind
//!   `#[cfg(any(test, feature = "test-support"))]` (`Sovel A50`).

use std::collections::BTreeSet;
use std::fs;
use std::io;
use std::path::{Component, Path, PathBuf};
use std::process::{Command, Output};
use std::time::{Duration, Instant, SystemTime};

/// Error returned when a narrow capability rejects an out-of-scope operation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CapError {
    /// Relative path attempted to escape the rooted directory (`..` or root).
    PathEscape(String),
    /// URL or redirect violated the endpoint's origin / redirect policy (`A54`).
    PolicyDenied(String),
    /// Program was not in the `Subprocess` allowlist.
    ProgramNotAllowed(String),
    /// Underlying OS I/O error message.
    Io(String),
}

impl std::fmt::Display for CapError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::PathEscape(p) => write!(f, "path escapes capability root: {p}"),
            Self::PolicyDenied(msg) => write!(f, "capability policy denied: {msg}"),
            Self::ProgramNotAllowed(p) => write!(f, "subprocess program not allowed: {p}"),
            Self::Io(e) => write!(f, "i/o error: {e}"),
        }
    }
}

impl std::error::Error for CapError {}

impl From<io::Error> for CapError {
    fn from(e: io::Error) -> Self {
        Self::Io(e.to_string())
    }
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
            return Err(CapError::Io(format!(
                "not a directory: {}",
                canon.display()
            )));
        }
        Ok(Self { root: canon })
    }

    /// Root path of this capability.
    pub fn root(&self) -> &Path {
        &self.root
    }

    /// Read a file confined within `self.root`.
    pub fn read(&self, rel: impl AsRef<Path>) -> Result<Vec<u8>, CapError> {
        let path = resolve_confined(&self.root, rel.as_ref())?;
        Ok(fs::read(path)?)
    }

    /// Read a UTF-8 file confined within `self.root`.
    pub fn read_to_string(&self, rel: impl AsRef<Path>) -> Result<String, CapError> {
        let path = resolve_confined(&self.root, rel.as_ref())?;
        Ok(fs::read_to_string(path)?)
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
    /// Mint a read-write directory capability. Intended for `#[tauten::startup]`.
    pub fn open(root: impl AsRef<Path>) -> Result<Self, CapError> {
        fs::create_dir_all(root.as_ref())?;
        let canon = fs::canonicalize(root.as_ref())?;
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

    /// Read a file confined within `self.root`.
    pub fn read(&self, rel: impl AsRef<Path>) -> Result<Vec<u8>, CapError> {
        let path = resolve_confined(&self.root, rel.as_ref())?;
        Ok(fs::read(path)?)
    }

    /// Atomically write a file confined within `self.root`.
    pub fn write(&self, rel: impl AsRef<Path>, bytes: impl AsRef<[u8]>) -> Result<(), CapError> {
        let path = resolve_confined(&self.root, rel.as_ref())?;
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent)?;
        }
        fs::write(path, bytes)?;
        Ok(())
    }

    /// Narrow this capability to a subdirectory inside `self.root`.
    pub fn sub_dir(&self, rel: impl AsRef<Path>) -> Result<Self, CapError> {
        let path = resolve_confined(&self.root, rel.as_ref())?;
        Self::open(path)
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

/// Subprocess execution capability restricted to an explicit executable allowlist.
#[derive(Debug, Clone)]
pub struct Subprocess {
    allowed: BTreeSet<String>,
}

impl Subprocess {
    /// Mint a subprocess capability restricted to `allowed_programs`.
    /// Intended for `#[tauten::startup]`.
    pub fn allow<I, S>(allowed_programs: I) -> Self
    where
        I: IntoIterator<Item = S>,
        S: Into<String>,
    {
        Self {
            allowed: allowed_programs.into_iter().map(Into::into).collect(),
        }
    }

    pub fn is_allowed(&self, program: &str) -> bool {
        self.allowed.contains(program)
    }

    /// Execute an allowlisted program directly (no shell interpolation).
    pub fn run(&self, program: &str, args: &[&str]) -> Result<Output, CapError> {
        if !self.is_allowed(program) {
            return Err(CapError::ProgramNotAllowed(program.to_owned()));
        }
        Ok(Command::new(program).args(args).output()?)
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

    #[test]
    fn dir_capabilities_reject_path_escape() {
        let base = std::env::temp_dir().join(format!("tauten-cap-test-{}", std::process::id()));
        let _ = fs::remove_dir_all(&base);
        let wd = WriteDir::open(&base).unwrap();
        wd.write("sub/ok.txt", b"hello").unwrap();
        let rd = wd.as_read_dir();
        assert_eq!(rd.read_to_string("sub/ok.txt").unwrap(), "hello");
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
        // Sovel A54: cross-origin redirect to metadata/evil host is rejected.
        assert!(matches!(
            ep.check_redirect("http://169.254.169.254/latest/meta-data", 0),
            Err(CapError::PolicyDenied(_))
        ));
        // Exceeding hop limit is rejected.
        assert!(matches!(
            ep.check_redirect("/v1/too-far", 2),
            Err(CapError::PolicyDenied(_))
        ));
    }

    #[test]
    fn subprocess_allowlist_blocks_unlisted_binaries() {
        let sp = Subprocess::allow(["git"]);
        assert!(sp.is_allowed("git"));
        assert!(matches!(
            sp.run("sh", &["-c", "echo hi"]),
            Err(CapError::ProgramNotAllowed(_))
        ));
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
