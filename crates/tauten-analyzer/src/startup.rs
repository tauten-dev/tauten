//! Narrow startup boundary (`#[tauten::startup]`), per-component & ratcheted
//! `strict_ambient` (`#214`, `#242`, `#243`), and anti-forging checks.
//!
//! - `TAU-S051` (`Sovel A50`): bans test/mock capability constructors
//!   (`ManualClock::at`, `Env::from_pairs`, `Mock*`, `test_support::*`,
//!   `tauten::cap::testing::*`, `tauten::durable::FakeFs::new`) in non-test production code.
//! - `TAU-S050` (`Sovel A54/A62`): ensures narrow capabilities (and ambient
//!   stdlib/tokio authority under global or per-component `strict_ambient`,
//!   optionally ratcheted via Lean-proved `tauten_analyzer_kernel::ratchet_check`)
//!   are only minted inside `#[tauten::startup]` / declared `entry` items.

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io;
use std::path::Path;

use serde::{Deserialize, Serialize};
use tauten_analyzer_kernel::{RatchetVerdict, ratchet_check};
use tauten_facts::{CrateFacts, SourceSpan};

use crate::config::V2Config;
use crate::effects::{
    is_ambient_rng_callee, is_open_fs_handle_op, is_path_io_method, is_pure_fs_value_or_builder,
    is_pure_net_value_type, is_pure_syscall_crate_value, is_readonly_process_identity_method,
    match_extern_rule, strip_inherent_impl_wrapper,
};
use crate::structure::is_production_unit;
use crate::{ClaimBasis, Diagnostic, Severity};

/// Known test/mock capability constructors forbidden in production (`A50`).
const TEST_MOCK_PATTERNS: &[&str] = &[
    "::ManualClock::",
    "::MockClock::",
    "::FakeClock::",
    "::FakeEnv::",
    "::Env::from_pairs",
    "tauten::cap::Environment::from_pairs",
    "tauten::cap::Entropy::seeded",
    "::DeterministicEntropy::",
    "tauten::cap::Identity::fake_unix",
    "::InMemoryFs::",
    "tauten::cap::ReadStream::from_bytes",
    "::test_support::",
    "tauten::cap::testing::",
    // Public in every build of the library, unlike the ones above (`#361`).
    "tauten::durable::FakeFs::new",
    "<tauten::durable::FakeFs as std::default::Default>::default",
    "tauten::durable::SharedManualClock::at_secs",
];

/// Capability minting constructors that belong exclusively in `#[tauten::startup]`.
const CAPABILITY_MINTERS: &[&str] = &[
    "tauten::cap::ReadDir::open",
    "tauten::cap::ReadDirFd::open",
    "tauten::cap::ReadDirFd::open_search",
    "tauten::dir_fd::ReadDirFd::open",
    "tauten::dir_fd::ReadDirFd::open_search",
    "tauten::cap::ReadStream::open",
    "tauten::cap::ReadStream::stdin",
    "tauten::cap::ReadStream::open_or_stdin",
    "tauten::cap::WriteDir::open",
    "tauten::cap::WriteDir::open_existing",
    "tauten::cap::WriteDirFd::open",
    "tauten::cap::WriteDirFd::open_search",
    "tauten::dir_fd::WriteDirFd::open",
    "tauten::dir_fd::WriteDirFd::open_search",
    "tauten::cap::HttpEndpoint::new",
    "tauten::cap::WallClock::system",
    "tauten::cap::MonotonicClock::system",
    "tauten::cap::Subprocess::allow",
    "tauten::cap::Subprocess::any",
    "tauten::cap::Entropy::system",
    "tauten::cap::Environment::snapshot",
    "tauten::cap::Identity::system",
];

/// Raw ambient authority entrypoints checked when `strict_ambient` is active (`#243`).
const AMBIENT_PREFIXES: &[&str] = &[
    "std::fs::",
    "tokio::fs::",
    "std::net::",
    "tokio::net::",
    "std::env::var",
    "std::env::vars",
    "std::env::args",
    "std::process::Command::new",
    "tokio::process::Command::new",
    "std::time::SystemTime::now",
    "std::time::Instant::now",
];

/// One ambient authority call site observed outside `#[tauten::startup]` (`#243`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AmbientSite {
    pub item: String,
    pub component: Option<String>,
    pub callee: String,
    pub suggested_cap: String,
    pub enforced: bool,
    pub span: SourceSpan,
}

/// Summary report of ambient authority and startup boundary findings (`#243`).
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct StartupReport {
    pub startup_entries: Vec<String>,
    pub ambient_sites: Vec<AmbientSite>,
    /// Per-item count of ambient sites inside `strict_ambient`-enforced scopes.
    pub enforced_ambient_by_item: BTreeMap<String, u32>,
}

/// Shrink-only baseline of ambient authority counts per item (`tauten-startup-ratchet.toml`).
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct StartupRatchet {
    pub ambient: BTreeMap<String, u32>,
}

impl StartupRatchet {
    pub fn load_file(path: &Path) -> io::Result<Self> {
        let text = fs::read_to_string(path)?;
        toml::from_str(&text).map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))
    }

    pub fn write_file(&self, path: &Path) -> io::Result<()> {
        if let Some(parent) = path.parent()
            && !parent.as_os_str().is_empty()
        {
            fs::create_dir_all(parent)?;
        }
        let text = toml::to_string_pretty(self)
            .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))?;
        fs::write(path, text)
    }

    /// Return any entries that grew or were newly added relative to `previous` (`#252`).
    pub fn check_shrink_from(&self, previous: &Self) -> Vec<String> {
        crate::check_ratchet_map_shrink("ambient", &previous.ambient, &self.ambient)
    }
}

fn has_startup_attr(attrs: &[String]) -> bool {
    attrs
        .iter()
        .any(|a| a == "tauten::startup" || a == "startup" || a.ends_with("::startup"))
}

fn is_test_mock_call(callee: &str) -> bool {
    TEST_MOCK_PATTERNS.iter().any(|pat| callee.contains(pat))
}

fn is_capability_minter(callee: &str) -> bool {
    CAPABILITY_MINTERS.contains(&callee)
}

fn is_ambient_std_os_call(callee: &str) -> bool {
    if !callee.starts_with("std::os::") {
        return false;
    }
    if callee.starts_with("std::os::unix::fs::")
        || callee.starts_with("std::os::windows::fs::")
        || callee.starts_with("std::os::wasi::fs::")
    {
        let method = callee.rsplit("::").next().unwrap_or(callee);
        return matches!(
            method,
            "symlink"
                | "chown"
                | "lchown"
                | "chroot"
                | "symlink_file"
                | "symlink_dir"
                | "junction_point"
                | "link"
                | "symlink_path"
                | "rename"
        );
    }
    if callee.starts_with("std::os::unix::net::") {
        let method = callee.rsplit("::").next().unwrap_or(callee);
        return method.starts_with("connect")
            || method.starts_with("bind")
            || method == "pair"
            || method.starts_with("send_to");
    }
    callee == "std::os::unix::process::parent_id"
}

fn is_ambient_syscall_crate_call(callee: &str) -> bool {
    let norm = strip_inherent_impl_wrapper(callee);
    let callee = norm.as_ref();
    if is_pure_syscall_crate_value(callee) {
        return false;
    }
    // Explicit ambient markers emitted by `extract.rs` for `CWD` / `AT_FDCWD`
    // and absolute literal paths passed to `*at` calls (`#258.1`).
    if matches!(
        callee,
        "rustix::fs::CWD"
            | "rustix::fs::cwd::cwd"
            | "rustix::fs::cwd"
            | "rustix::fs::at_absolute_path"
    ) {
        return true;
    }
    let lower = callee.to_ascii_lowercase();
    let method = lower.rsplit("::").next().unwrap_or(&lower);
    // Descriptor-relative `*at` calls and fd-only calls operate on an already-held
    // directory/file descriptor (a capability, not an ambient source, `#251`, `#258.1`).
    // Ambient `openat(CWD, ...)` and `openat(dir, "/abs", ...)` are caught via
    // `rustix::fs::CWD` / `rustix::fs::at_absolute_path` emitted by `tauten-driver`.
    let is_fd_or_dirfd_fs = |m: &str| {
        matches!(
            m,
            "fsync"
                | "fdatasync"
                | "fstat"
                | "fstatfs"
                | "fstatvfs"
                | "ftruncate"
                | "fchmod"
                | "fchown"
                | "futimens"
                | "seek"
                | "tell"
                | "flock"
                | "fallocate"
                | "fadvise"
                | "read_from"
                | "new"
                | "next"
                | "fgetxattr"
                | "fsetxattr"
                | "flistxattr"
                | "fremovexattr"
                | "openat"
                | "openat2"
                | "statat"
                | "statx"
                | "mkdirat"
                | "unlinkat"
                | "renameat"
                | "renameat_with"
                | "linkat"
                | "symlinkat"
                | "readlinkat"
                | "chmodat"
                | "chownat"
                | "utimensat"
                | "accessat"
                | "faccessat"
                | "mknodat"
                | "mkfifoat"
                | "fstatat"
                | "fchmodat"
                | "fchownat"
        ) || m.starts_with("fcntl_")
    };

    if let Some(rest) = callee.strip_prefix("rustix::") {
        let sub = rest.split("::").next().unwrap_or(rest);
        return match sub {
            "fs" => !is_fd_or_dirfd_fs(method),
            "mount" | "time" | "process" | "system" | "rand" | "pty" => true,
            "net" => {
                method.starts_with("socket")
                    || method.starts_with("connect")
                    || method.starts_with("bind")
            }
            "thread" => method.contains("sleep"),
            // `rustix::io`, `pipe`, `event` operate on already-open fds (non-ambient per #251).
            _ => false,
        };
    }

    if let Some(rest) = callee.strip_prefix("nix::") {
        if rest.starts_with("time::")
            || rest.starts_with("sys::time::")
            || rest.starts_with("mount::")
            || rest.starts_with("pty::")
        {
            return true;
        }
        if rest.starts_with("sys::socket::") {
            return method.starts_with("socket")
                || method.starts_with("connect")
                || method.starts_with("bind");
        }
        if rest.starts_with("fcntl::") || rest.starts_with("sys::stat::") {
            return !is_fd_or_dirfd_fs(method) && !matches!(method, "fcntl" | "flock");
        }
        if rest.starts_with("unistd::") {
            return !is_fd_or_dirfd_fs(method)
                && !matches!(
                    method,
                    "read"
                        | "pread"
                        | "write"
                        | "pwrite"
                        | "lseek"
                        | "lseek64"
                        | "dup"
                        | "dup2"
                        | "dup3"
                        | "pipe"
                        | "pipe2"
                        | "close"
                        | "fchdir"
                        | "fpathconf"
                        | "isatty"
                );
        }
    }
    false
}

/// Returns `true` for raw ambient I/O / clock / env / process calls (`#243`,
/// `#249`, `#251`, `#256`, `#258`), explicitly excluding:
/// - pure `std::net` / `core::net` value types (`IpAddr`, `SocketAddr`, `#243`),
/// - pure `std::fs` / `tokio::fs` value accessors and unexecuted builders
///   (`Metadata::*`, `FileType::*`, `Permissions::*`, `OpenOptions::read`, `#251`),
/// - operations on already-open `File` / `DirEntry` / `ReadDir` / fd / dirfd `*at` handles (`#251`, `#258`).
pub fn is_ambient_authority(callee: &str) -> bool {
    let norm = strip_inherent_impl_wrapper(callee);
    let callee = norm.as_ref();
    if is_pure_net_value_type(callee)
        || is_pure_fs_value_or_builder(callee)
        || is_open_fs_handle_op(callee)
    {
        return false;
    }
    if is_path_io_method(callee)
        || is_ambient_std_os_call(callee)
        || is_ambient_syscall_crate_call(callee)
        || is_ambient_rng_callee(callee)
    {
        return true;
    }
    AMBIENT_PREFIXES.iter().any(|p| callee.starts_with(p))
}

/// Like [`is_ambient_authority`], consulting `[effects.extern]` rules in `config` (`#256`).
pub fn is_ambient_authority_with_config(callee: &str, config: &V2Config) -> bool {
    if let Some((_, rule)) = match_extern_rule(callee, config) {
        return rule.is_ambient();
    }
    is_ambient_authority(callee)
}

/// Suggest the concrete `tauten::cap` replacement for an ambient call (`#244`, `#249`, `#255`, `#256`, `#258`).
pub fn suggest_capability_for(callee: &str) -> &'static str {
    if matches!(
        callee,
        "rustix::fs::CWD" | "rustix::fs::cwd::cwd" | "rustix::fs::cwd"
    ) {
        return "open the root directory once in `#[tauten::startup]` and pass `BorrowedFd` (or `tauten::cap::{ReadDir, WriteDir}`)";
    }
    if callee == "rustix::fs::at_absolute_path" {
        return "pass a relative path under the held directory descriptor instead of an absolute `/...` path";
    }
    if is_ambient_rng_callee(callee) || callee.starts_with("rustix::rand::") {
        return "tauten::cap::Entropy (minted via Entropy::system() in #[tauten::startup])";
    }
    let method = callee.rsplit("::").next().unwrap_or(callee);
    if is_readonly_process_identity_method(method)
        || callee == "std::os::unix::process::parent_id"
        || callee == "std::process::id"
    {
        return "tauten::cap::Identity (minted via Identity::system() in #[tauten::startup])";
    }
    if is_path_io_method(callee) {
        "tauten::cap::ReadDir (exists/metadata/resolve)"
    } else if callee == "std::fs::File::open" || callee.ends_with("::File::open") {
        "tauten::cap::ReadDir or tauten::cap::ReadStream (open/open_or_stdin)"
    } else if callee.starts_with("std::fs::")
        || callee.starts_with("tokio::fs::")
        || callee.starts_with("std::os::unix::fs::")
        || callee.starts_with("std::os::windows::fs::")
        || callee.starts_with("rustix::fs::")
        || callee.starts_with("nix::fcntl::")
        || callee.starts_with("nix::sys::stat::")
    {
        let lower = callee.to_ascii_lowercase();
        if lower.contains("write")
            || lower.contains("create")
            || lower.contains("remove")
            || lower.contains("unlink")
            || lower.contains("mkdir")
            || lower.contains("rmdir")
            || lower.contains("rename")
            || lower.contains("copy")
            || lower.contains("truncate")
            || lower.contains("symlink")
            || lower.contains("chown")
            || lower.contains("chmod")
            || lower.contains("openoptions")
        {
            "tauten::cap::WriteDir (or tauten::durable::publish_atomic)"
        } else {
            "tauten::cap::ReadDir (or tauten::cap::ReadStream)"
        }
    } else if callee.starts_with("std::net::")
        || callee.starts_with("tokio::net::")
        || callee.starts_with("std::os::unix::net::")
        || callee.starts_with("rustix::net::")
        || callee.starts_with("nix::sys::socket::")
    {
        "tauten::cap::HttpEndpoint"
    } else if callee.starts_with("std::time::SystemTime")
        || callee.starts_with("rustix::time::")
        || callee.starts_with("nix::time::")
    {
        "tauten::cap::WallClock (and SharedManualClock in tests)"
    } else if callee.starts_with("std::time::Instant") {
        "tauten::cap::MonotonicClock"
    } else if callee.starts_with("std::process::")
        || callee.starts_with("tokio::process::")
        || callee.starts_with("rustix::process::")
        || callee.starts_with("nix::unistd::")
        || callee.starts_with("std::os::unix::process::")
    {
        "tauten::cap::Subprocess (or read process info in #[tauten::startup])"
    } else if callee.starts_with("std::env::var") || callee.starts_with("std::env::vars") {
        "tauten::cap::Environment::snapshot() minted in `#[tauten::startup]`"
    } else if callee.starts_with("std::env::") {
        "read config/env once in `#[tauten::startup]` (or `tauten::cap::Environment::snapshot()`)"
    } else {
        "tauten::cap::{ReadDir, ReadStream, WriteDir, HttpEndpoint, WallClock, Subprocess, Entropy, Environment, Identity}"
    }
}

/// Like [`suggest_capability_for`], honoring custom `[effects.extern]` `suggest` hints (`#256`).
pub fn suggest_capability_for_with_config<'a>(callee: &str, config: &'a V2Config) -> Cow<'a, str> {
    if let Some((_, rule)) = match_extern_rule(callee, config)
        && let Some(s) = rule.suggest()
    {
        return Cow::Borrowed(s);
    }
    Cow::Borrowed(suggest_capability_for(callee))
}

/// Compute a shrink-only `StartupRatchet` from the current `StartupReport`.
pub fn compute_startup_ratchet(report: &StartupReport) -> StartupRatchet {
    let mut ratchet = StartupRatchet::default();
    for (item, &count) in &report.enforced_ambient_by_item {
        if count > 0 {
            ratchet.ambient.insert(item.clone(), count);
        }
    }
    ratchet
}

/// Run `TAU-S050` and `TAU-S051` checks over the Fact Graph (`#214`, `#242`, `#243`).
pub fn analyze_startup(
    crates: &[CrateFacts],
    config: &V2Config,
    repo_root: Option<&Path>,
) -> (StartupReport, Vec<Diagnostic>) {
    let mut startup_entries: BTreeSet<String> = config.startup.entry.iter().cloned().collect();
    for c in crates {
        for item in &c.items {
            if has_startup_attr(&item.attrs) {
                startup_entries.insert(item.def_path.clone());
            }
        }
    }

    let any_comp_strict = config
        .components
        .values()
        .any(|c| c.strict_ambient == Some(true));
    let enforce_boundary = config.startup.enabled || !startup_entries.is_empty() || any_comp_strict;

    let mut diagnostics = Vec::new();
    let mut ambient_sites = Vec::new();
    let mut enforced_sites_by_item: BTreeMap<String, Vec<AmbientSite>> = BTreeMap::new();
    // Calls of the compilations before this one. Variants come last, and add only
    // the calls that no other compilation has.
    let mut seen_calls: BTreeSet<(&str, &str, &SourceSpan)> = BTreeSet::new();

    for c in crates {
        // Never flag internal implementations inside the `tauten` capability crate itself.
        let is_tauten_cap_crate = c.crate_name == "tauten";
        for item in &c.items {
            if item.is_test {
                continue;
            }
            let in_startup = startup_entries.contains(&item.def_path)
                || startup_entries
                    .iter()
                    .any(|e| item.def_path.starts_with(&format!("{e}::")));

            let comp_name = config.match_component(&item.module_path);
            let comp_strict = comp_name
                .and_then(|n| config.components.get(n))
                .and_then(|c| c.strict_ambient);
            let item_strict_ambient = comp_strict.unwrap_or(config.startup.strict_ambient);

            for call in &item.calls {
                let is_new = seen_calls.insert((&item.def_path, &call.callee, &call.span));
                if c.is_variant && !is_new {
                    continue;
                }
                // TAU-S051: forged/mock capability constructors in non-test code (A50).
                // A test harness holds tests, and production code that its own library or
                // binary has too.
                if config.startup.deny_test_mocks_in_prod
                    && is_production_unit(&c.unit_kind)
                    && is_test_mock_call(&call.callee)
                {
                    diagnostics.push(Diagnostic {
                        rule: "TAU-S051".into(),
                        severity: Severity::Error,
                        claim_basis: ClaimBasis::CompilerMir,
                        item: item.def_path.clone(),
                        span: call.span.clone(),
                        message: format!(
                            "test/mock capability constructor `{}` called from production item `{}`",
                            call.callee, item.def_path
                        ),
                        detail: Some(
                            "gate mock/fake capability constructors behind `#[cfg(test)]` so production code cannot forge capabilities (Sovel A50)"
                                .into(),
                        ),
                        help: Some(
                            "move fake/mock capability construction under `#[cfg(test)]` and accept the real capability interface in production"
                                .into(),
                        ),
                    });
                }

                // TAU-S050: capability minting / ambient authority outside #[tauten::startup].
                if !in_startup && !is_tauten_cap_crate {
                    if enforce_boundary && is_capability_minter(&call.callee) {
                        diagnostics.push(Diagnostic {
                            rule: "TAU-S050".into(),
                            severity: Severity::Error,
                            claim_basis: ClaimBasis::CompilerMir,
                            item: item.def_path.clone(),
                            span: call.span.clone(),
                            message: format!(
                                "capability minter `{}` called outside `#[tauten::startup]` boundary",
                                call.callee
                            ),
                            detail: Some(
                                "mint narrow capabilities once in `#[tauten::startup]` and pass them explicitly to components"
                                    .into(),
                            ),
                            help: Some(
                                "annotate the entrypoint with `#[tauten::startup]`, mint the capability there, and thread `&ReadDir` / `&WriteDir` / `&WallClock` down"
                                    .into(),
                            ),
                        });
                    } else if let Some(ambient) = call
                        .catalog_paths()
                        .find(|path| is_ambient_authority_with_config(path, config))
                    {
                        let enforced = enforce_boundary && item_strict_ambient;
                        let site = AmbientSite {
                            item: item.def_path.clone(),
                            component: comp_name.map(str::to_owned),
                            callee: call.callee.clone(),
                            suggested_cap: suggest_capability_for_with_config(ambient, config)
                                .into_owned(),
                            enforced,
                            span: call.span.clone(),
                        };
                        if enforced {
                            enforced_sites_by_item
                                .entry(item.def_path.clone())
                                .or_default()
                                .push(site.clone());
                        }
                        ambient_sites.push(site);
                    }
                }
            }
        }
    }

    let enforced_ambient_by_item: BTreeMap<String, u32> = enforced_sites_by_item
        .iter()
        .map(|(k, v)| (k.clone(), v.len().min(u32::MAX as usize) as u32))
        .collect();

    // Load optional shrink-only startup ratchet and judge via Lean-proved `ratchet_check`.
    let ratchet: Option<StartupRatchet> = match (&config.startup.ratchet_file, repo_root) {
        (Some(rel), Some(root)) => {
            let path = root.join(rel);
            match StartupRatchet::load_file(&path) {
                Ok(r) => Some(r),
                Err(e) if e.kind() == io::ErrorKind::NotFound => None,
                Err(e) => {
                    diagnostics.push(Diagnostic {
                        rule: "TAU-S050".into(),
                        severity: Severity::Error,
                        claim_basis: ClaimBasis::CompilerMir,
                        item: rel.clone(),
                        span: SourceSpan::default(),
                        message: format!("invalid startup ratchet file `{}`: {e}", path.display()),
                        detail: Some(
                            "regenerate with `cargo tauten startup --write-ratchet`".into(),
                        ),
                        help: None,
                    });
                    None
                }
            }
        }
        _ => None,
    };

    match &ratchet {
        None => {
            // Unratcheted mode: emit one diagnostic per enforced ambient site (backwards-compatible).
            for sites in enforced_sites_by_item.values() {
                for site in sites {
                    diagnostics.push(Diagnostic {
                        rule: "TAU-S050".into(),
                        severity: Severity::Error,
                        claim_basis: ClaimBasis::CompilerMir,
                        item: site.item.clone(),
                        span: site.span.clone(),
                        message: format!(
                            "ambient authority `{}` called outside `#[tauten::startup]` boundary",
                            site.callee
                        ),
                        detail: Some(
                            "accept a narrow capability (`ReadDir`, `WriteDir`, `HttpEndpoint`, `WallClock`, `Subprocess`) minted at startup"
                                .into(),
                        ),
                        help: Some(format!(
                            "replace `{}` with `{}` minted in `#[tauten::startup]`",
                            site.callee, site.suggested_cap
                        )),
                    });
                }
            }
        }
        Some(baseline) => {
            let mut all_items: BTreeSet<&str> = BTreeSet::new();
            for k in enforced_ambient_by_item.keys() {
                all_items.insert(k.as_str());
            }
            for k in baseline.ambient.keys() {
                all_items.insert(k.as_str());
            }

            for item_path in all_items {
                let actual = enforced_ambient_by_item
                    .get(item_path)
                    .copied()
                    .unwrap_or(0);
                let recorded = baseline.ambient.get(item_path).copied();
                match ratchet_check(actual, 0, recorded) {
                    RatchetVerdict::Clean | RatchetVerdict::Ratcheted => {}
                    RatchetVerdict::ExceededLimit => {
                        if let Some(sites) = enforced_sites_by_item.get(item_path) {
                            let first = &sites[0];
                            diagnostics.push(Diagnostic {
                                rule: "TAU-S050".into(),
                                severity: Severity::Error,
                                claim_basis: ClaimBasis::ProvedUnderAssumptions,
                                item: item_path.to_owned(),
                                span: first.span.clone(),
                                message: format!(
                                    "ambient authority `{}` called outside `#[tauten::startup]` boundary ({actual} site(s))",
                                    first.callee
                                ),
                                detail: Some(
                                    "new ambient authority is forbidden outside `#[tauten::startup]`".into(),
                                ),
                                help: Some(format!(
                                    "replace `{}` with `{}` minted in `#[tauten::startup]`",
                                    first.callee, first.suggested_cap
                                )),
                            });
                        }
                    }
                    RatchetVerdict::Regressed => {
                        let rec = recorded.unwrap_or(0);
                        let first = enforced_sites_by_item
                            .get(item_path)
                            .and_then(|v| v.first());
                        let callee = first.map(|s| s.callee.as_str()).unwrap_or("ambient call");
                        let suggested = first
                            .map(|s| s.suggested_cap.as_str())
                            .unwrap_or("tauten::cap::*");
                        diagnostics.push(Diagnostic {
                            rule: "TAU-S050".into(),
                            severity: Severity::Error,
                            claim_basis: ClaimBasis::ProvedUnderAssumptions,
                            item: item_path.to_owned(),
                            span: first.map(|s| s.span.clone()).unwrap_or_default(),
                            message: format!(
                                "ambient authority in `{item_path}` grew from ratchet {rec} to {actual} (sample: `{callee}`)"
                            ),
                            detail: Some(
                                "startup ambient ratchet counts may only shrink; pass a narrow capability instead"
                                    .into(),
                            ),
                            help: Some(format!(
                                "replace `{callee}` with `{suggested}` minted in `#[tauten::startup]`"
                            )),
                        });
                    }
                    RatchetVerdict::StaleBaseline => {
                        let rec = recorded.unwrap_or(0);
                        let span = enforced_sites_by_item
                            .get(item_path)
                            .and_then(|v| v.first())
                            .map(|s| s.span.clone())
                            .unwrap_or_default();
                        diagnostics.push(Diagnostic {
                            rule: "TAU-S050".into(),
                            severity: Severity::Error,
                            claim_basis: ClaimBasis::ProvedUnderAssumptions,
                            item: item_path.to_owned(),
                            span,
                            message: format!(
                                "startup ratchet entry for `{item_path}` is stale (recorded {rec}, now {actual})"
                            ),
                            detail: Some(
                                "shrink or remove the entry via `cargo tauten startup --write-ratchet` to lock in progress"
                                    .into(),
                            ),
                            help: Some(
                                "run `cargo tauten startup --write-ratchet` to tighten the baseline"
                                    .into(),
                            ),
                        });
                    }
                }
            }
        }
    }

    (
        StartupReport {
            startup_entries: startup_entries.into_iter().collect(),
            ambient_sites,
            enforced_ambient_by_item,
        },
        diagnostics,
    )
}
