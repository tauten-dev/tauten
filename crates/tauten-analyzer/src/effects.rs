//! Compiler-resolved effect & capability propagation over the Fact Graph (`#212`).
//!
//! Collects direct effect bits from MIR calls, unsafe sites, closure/coroutine
//! captures (`Sovel A55/A68`), and `dyn Trait` coercions, then delegates
//! fixed-point propagation and component budget checking to the Lean-proved
//! `tauten-analyzer-kernel`.

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

use serde::{Deserialize, Serialize};
use tauten_analyzer_kernel::{Edge, budget_clean, propagate, violations};
use tauten_facts::{CallKind, CrateFacts, ItemFacts, UnsafeKind, transitive_adt_graph};

use crate::config::{ComponentConfig, ExternEffectRule, V2Config, match_callee_pattern};
use crate::{ClaimBasis, Diagnostic, Severity};

pub const EFF_FS_READ: u32 = 1 << 0;
pub const EFF_FS_WRITE: u32 = 1 << 1;
pub const EFF_NET: u32 = 1 << 2;
pub const EFF_CLOCK: u32 = 1 << 3;
pub const EFF_ENV: u32 = 1 << 4;
pub const EFF_PROCESS: u32 = 1 << 5;
pub const EFF_UNSAFE: u32 = 1 << 6;
pub const EFF_FFI: u32 = 1 << 7;
pub const EFF_ALL: u32 =
    EFF_FS_READ | EFF_FS_WRITE | EFF_NET | EFF_CLOCK | EFF_ENV | EFF_PROCESS | EFF_UNSAFE | EFF_FFI;

const ALL_EFFECTS: &[(u32, &str)] = &[
    (EFF_FS_READ, "fs.read"),
    (EFF_FS_WRITE, "fs.write"),
    (EFF_NET, "net"),
    (EFF_CLOCK, "clock"),
    (EFF_ENV, "env"),
    (EFF_PROCESS, "process"),
    (EFF_UNSAFE, "unsafe"),
    (EFF_FFI, "ffi"),
];

/// Convert a bitmask to sorted human-readable effect names.
pub fn mask_to_names(mask: u32) -> Vec<String> {
    ALL_EFFECTS
        .iter()
        .filter(|(bit, _)| (mask & bit) != 0)
        .map(|(_, name)| (*name).to_owned())
        .collect()
}

/// Parse one effect name into its bitmask, returning `None` for unknown names (`#256`).
pub fn parse_effect_name(raw: &str) -> Option<u32> {
    match raw.trim().to_ascii_lowercase().as_str() {
        "all" | "*" => Some(EFF_ALL),
        "fs" => Some(EFF_FS_READ | EFF_FS_WRITE),
        "fs.read" | "fs_read" => Some(EFF_FS_READ),
        "fs.write" | "fs_write" => Some(EFF_FS_WRITE),
        "net" | "network" | "http" => Some(EFF_NET),
        "clock" | "time" => Some(EFF_CLOCK),
        "env" => Some(EFF_ENV),
        "process" | "subprocess" | "exec" => Some(EFF_PROCESS),
        "unsafe" => Some(EFF_UNSAFE),
        "ffi" => Some(EFF_FFI | EFF_UNSAFE),
        _ => None,
    }
}

/// Parse an effect name list + `allow_unsafe` into a budget bitmask.
pub fn budget_mask_for(comp: &ComponentConfig) -> u32 {
    let mut mask = 0u32;
    for raw in &comp.effects {
        if let Some(bits) = parse_effect_name(raw) {
            mask |= bits;
        }
    }
    if comp.allow_unsafe {
        mask |= EFF_UNSAFE;
    }
    mask
}

/// Summary of inferred effects per item and per component.
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct EffectsReport {
    /// Total graph nodes (items + synthetic `dyn::<Trait>` nodes).
    pub nodes: usize,
    /// Total propagation edges (calls + closure captures + dyn coercions).
    pub edges: usize,
    /// Whether the Lean-proved `budget_clean` verdict passed.
    pub budget_clean: bool,
    /// Per-component aggregated inferred effect names (sorted).
    pub by_component: BTreeMap<String, Vec<String>>,
    /// Per-crate aggregated inferred effect names (sorted).
    pub by_crate: BTreeMap<String, Vec<String>>,
    /// Per-item propagated effect mask (only non-test items with non-zero effects).
    pub item_effects: BTreeMap<String, Vec<String>>,
    /// Informational TCB visibility (`#256`): external crates called by pure
    /// (`effects = []`, `allow_unsafe = false`) components that have neither
    /// built-in effect classification nor an explicit `[effects.extern]` rule.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub unmodeled_external_in_pure: BTreeMap<String, Vec<String>>,
    /// Propagated raw bitmask for every workspace item `def_path` (used by audit).
    #[serde(skip)]
    pub item_masks: BTreeMap<String, u32>,
    /// Direct raw bitmask for every workspace item `def_path`.
    #[serde(skip)]
    pub direct_masks: BTreeMap<String, u32>,
}

/// Snapshot lockfile format for `tauten-v2 effects --lock`.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct EffectsLock {
    pub format_version: u32,
    pub by_crate: BTreeMap<String, Vec<String>>,
    pub by_component: BTreeMap<String, Vec<String>>,
}

impl EffectsReport {
    pub fn to_lock(&self) -> EffectsLock {
        EffectsLock {
            format_version: 1,
            by_crate: self.by_crate.clone(),
            by_component: self.by_component.clone(),
        }
    }
}

/// Returns `true` for pure network address/parser value types in `core::net` /
/// `std::net` (`IpAddr`, `Ipv4Addr`, `Ipv6Addr`, `SocketAddr*`, `AddrParseError`)
/// that perform zero socket/DNS/network I/O (`#243`).
pub fn is_pure_net_value_type(callee: &str) -> bool {
    if callee.starts_with("core::net::") {
        return true;
    }
    if let Some(rest) = callee.strip_prefix("std::net::") {
        let head = rest.split("::").next().unwrap_or(rest);
        return matches!(
            head,
            "ip_addr"
                | "socket_addr"
                | "parser"
                | "IpAddr"
                | "Ipv4Addr"
                | "Ipv6Addr"
                | "SocketAddr"
                | "SocketAddrV4"
                | "SocketAddrV6"
                | "AddrParseError"
        );
    }
    false
}

/// Extract `(type_name, method_name)` for inherent calls under `std::fs::` or
/// `tokio::fs::`, handling both `std::fs::File::metadata` and
/// `tokio::fs::file::File::metadata`.
fn fs_inherent_type_method(callee: &str) -> Option<(&str, &str)> {
    let rest = callee
        .strip_prefix("std::fs::")
        .or_else(|| callee.strip_prefix("tokio::fs::"))?;
    let (prefix, method) = rest.rsplit_once("::")?;
    let ty = prefix.rsplit("::").next().unwrap_or(prefix);
    Some((ty, method))
}

/// Returns `true` for pure filesystem value accessors and unexecuted option
/// builders under `std::fs::` / `tokio::fs::` that perform zero syscalls (`#251`).
pub fn is_pure_fs_value_or_builder(callee: &str) -> bool {
    let Some((ty, method)) = fs_inherent_type_method(callee) else {
        return false;
    };
    match ty {
        "Metadata" | "FileType" | "Permissions" | "FileTimes" => true,
        "DirEntry" => matches!(method, "path" | "file_name"),
        "OpenOptions" => method != "open",
        "DirBuilder" => method != "create",
        "File" => method == "options",
        _ => false,
    }
}

/// Returns `true` for operations on already-open filesystem handles (`File`,
/// `DirEntry`, `ReadDir`) that perform I/O on an existing handle rather than
/// opening a new ambient path (`#251`).
///
/// These retain their `fs.read` / `fs.write` effect bits in [`classify_callee`]
/// (so pure components still cannot call `File::sync_all`), while being excluded
/// from `strict_ambient` (`TAU-S050`) so code operating on a capability-opened
/// handle is not falsely flagged as ambient authority.
pub fn is_open_fs_handle_op(callee: &str) -> bool {
    let Some((ty, method)) = fs_inherent_type_method(callee) else {
        return false;
    };
    match ty {
        "File" => !matches!(
            method,
            "open" | "create" | "create_new" | "open_buffered" | "options"
        ),
        "DirEntry" => !matches!(method, "path" | "file_name"),
        "ReadDir" => true,
        _ => false,
    }
}

/// Returns `true` for `std::path::Path` methods that perform real filesystem
/// syscalls (`#249`). Pure lexical methods (`join`, `parent`, `file_name`,
/// `extension`, `display`, etc.) return `false`.
pub fn is_path_io_method(callee: &str) -> bool {
    let Some(method) = callee.strip_prefix("std::path::Path::") else {
        return false;
    };
    matches!(
        method,
        "exists"
            | "try_exists"
            | "is_file"
            | "is_dir"
            | "is_symlink"
            | "metadata"
            | "symlink_metadata"
            | "read_dir"
            | "read_link"
            | "canonicalize"
    )
}

/// Split a resolved trait-impl callee `<SelfTy as TraitPath>::method` into
/// `(self_ty, trait_path, method)` using angle-bracket depth tracking (`#256`).
///
/// Strips leading `&` / `&mut ` from `self_ty` and generic `<...>` arguments
/// from `trait_path` so `<&std::fs::File as std::io::Write>::write_all` yields
/// `("std::fs::File", "std::io::Write", "write_all")`.
pub fn split_trait_impl_callee(callee: &str) -> Option<(&str, &str, &str)> {
    let bytes = callee.as_bytes();
    if *bytes.first()? != b'<' {
        return None;
    }
    let mut depth = 0usize;
    let mut close_idx = None;
    let mut top_as_idx = None;
    for (i, &b) in bytes.iter().enumerate() {
        match b {
            b'<' => depth += 1,
            b'>' => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    close_idx = Some(i);
                    break;
                }
            }
            b' ' if depth == 1 && top_as_idx.is_none() && callee[i..].starts_with(" as ") => {
                top_as_idx = Some(i);
            }
            _ => {}
        }
    }
    let close = close_idx?;
    let as_pos = top_as_idx?;
    let method = callee.get(close + 1..)?.strip_prefix("::")?;
    let mut self_ty = callee[1..as_pos].trim();
    loop {
        if let Some(rest) = self_ty.strip_prefix("&mut ") {
            self_ty = rest.trim_start();
        } else if let Some(rest) = self_ty.strip_prefix('&') {
            self_ty = rest.trim_start();
            // Strip optional lifetime `'a ` / `'a mut `.
            if self_ty.starts_with('\'')
                && let Some((_, after_lt)) = self_ty.split_once(' ')
            {
                self_ty = after_lt.trim_start();
                if let Some(rest_mut) = self_ty.strip_prefix("mut ") {
                    self_ty = rest_mut.trim_start();
                }
            }
        } else {
            break;
        }
    }
    let self_ty = self_ty.split('<').next().unwrap_or(self_ty).trim();
    let raw_trait = callee[as_pos + 4..close].trim();
    let trait_path = raw_trait.split('<').next().unwrap_or(raw_trait).trim();
    Some((self_ty, trait_path, method))
}

/// Normalize a `rustc` inherent-impl MIR path such as
/// `rustix::fs::constants::<impl rustix::fs::FileType>::is_file` or
/// `rustix::fs::xattr::_::<impl rustix::fs::XattrFlags>::empty` into its clean
/// canonical path `rustix::fs::FileType::is_file` / `rustix::fs::XattrFlags::empty` (`#258`).
pub fn strip_inherent_impl_wrapper(callee: &str) -> Cow<'_, str> {
    if let Some(start) = callee.find("<impl ")
        && let Some(end_rel) = callee[start..].rfind(">::")
    {
        let inner_ty = callee[start + 6..start + end_rel].trim();
        let method = &callee[start + end_rel + 3..];
        let clean_ty = inner_ty.split('<').next().unwrap_or(inner_ty).trim();
        return Cow::Owned(format!("{clean_ty}::{method}"));
    }
    Cow::Borrowed(callee)
}

/// Match `callee` (and its normalized `TraitPath::method`, if a `<Self as Trait>::method`
/// call, or stripped `<impl T>::method`) against `[effects.extern]` rules in `config`,
/// choosing the most specific match (`#256`, `#258`).
pub fn match_extern_rule<'a>(
    callee: &str,
    config: &'a V2Config,
) -> Option<(&'a str, &'a ExternEffectRule)> {
    if config.effects.extern_rules.is_empty() {
        return None;
    }
    let stripped = strip_inherent_impl_wrapper(callee);
    let normalized_trait = split_trait_impl_callee(callee).map(|(_, tr, m)| format!("{tr}::{m}"));
    let mut best: Option<(&'a str, &'a ExternEffectRule, usize, u8)> = None;
    for (pat, rule) in &config.effects.extern_rules {
        let mut candidate = match_callee_pattern(callee, pat);
        if stripped.as_ref() != callee
            && let Some(m) = match_callee_pattern(stripped.as_ref(), pat)
        {
            candidate = match candidate {
                None => Some(m),
                Some(prev) => Some(prev.max(m)),
            };
        }
        if let Some(ref norm) = normalized_trait
            && let Some(m) = match_callee_pattern(norm, pat)
        {
            candidate = match candidate {
                None => Some(m),
                Some(prev) => Some(prev.max(m)),
            };
        }
        if let Some((segs, rank)) = candidate {
            let better = match best {
                None => true,
                Some((_, _, b_segs, b_rank)) => (segs, rank) > (b_segs, b_rank),
            };
            if better {
                best = Some((pat.as_str(), rule, segs, rank));
            }
        }
    }
    best.map(|(p, r, _, _)| (p, r))
}

fn is_pure_std_os_ext_trait(trait_path: &str) -> bool {
    let Some(rest) = trait_path.strip_prefix("std::os::") else {
        return false;
    };
    let last = rest.rsplit("::").next().unwrap_or(rest);
    matches!(
        last,
        "MetadataExt"
            | "PermissionsExt"
            | "FileTypeExt"
            | "OpenOptionsExt"
            | "DirBuilderExt"
            | "DirEntryExt"
            | "DirEntryExt2"
            | "ExitStatusExt"
            | "OsStrExt"
            | "OsStringExt"
            | "AsFd"
            | "AsRawFd"
            | "IntoRawFd"
            | "AsHandle"
            | "AsRawHandle"
            | "AsSocket"
            | "AsRawSocket"
    )
}

fn is_pure_std_os_net_value_type(callee: &str) -> bool {
    let Some(rest) = callee.strip_prefix("std::os::unix::net::") else {
        return false;
    };
    let head = rest.split("::").next().unwrap_or(rest);
    matches!(
        head,
        "addr"
            | "ancillary"
            | "ucred"
            | "SocketAddr"
            | "AncillaryData"
            | "SocketAncillary"
            | "SocketCred"
    )
}

/// Returns `true` for pure value/bitflag/errno/fd-projection calls inside
/// `rustix::*` and `nix::*` that perform zero syscalls (`#256`, `#258`).
pub fn is_pure_syscall_crate_value(callee: &str) -> bool {
    let norm = strip_inherent_impl_wrapper(callee);
    let callee = norm.as_ref();
    let is_rustix = callee.starts_with("rustix::");
    let is_nix = callee.starts_with("nix::");
    if !is_rustix && !is_nix {
        return false;
    }
    let parts: Vec<&str> = callee.split("::").collect();
    // Match `rustix::io::errno::Errno::*`, `rustix::fs::OFlags::*`,
    // `rustix::fs::FileType::*`, `rustix::fs::XattrFlags::*`, etc.
    for &raw_seg in parts.iter().rev().skip(1) {
        let seg = raw_seg.trim_end_matches('>');
        let seg = seg.split('<').next().unwrap_or(seg);
        if matches!(
            seg,
            "Errno"
                | "Mode"
                | "RawMode"
                | "OFlags"
                | "OFlag"
                | "AtFlags"
                | "Access"
                | "Advice"
                | "FallocateFlags"
                | "FlockOperation"
                | "RenameFlags"
                | "ResolveFlags"
                | "StatxFlags"
                | "FileType"
                | "Stat"
                | "StatFs"
                | "StatVfs"
                | "Statx"
                | "Timestamps"
                | "Timespec"
                | "ClockId"
                | "DynamicClockId"
                | "SocketAddr"
                | "SocketAddrAny"
                | "SocketAddrV4"
                | "SocketAddrV6"
                | "SocketAddrUnix"
                | "SocketAddrStorage"
                | "Ipv4Addr"
                | "Ipv6Addr"
                | "IpAddr"
                | "AddressFamily"
                | "SocketType"
                | "Protocol"
                | "Shutdown"
                | "SendFlags"
                | "RecvFlags"
                | "Uid"
                | "Gid"
                | "Pid"
                | "RawPid"
                | "RawUid"
                | "RawGid"
                | "Signal"
                | "WaitOptions"
                | "WaitStatus"
                | "BorrowedFd"
                | "OwnedFd"
                | "RawFd"
                | "Arg"
                | "SFlag"
                | "MsgFlags"
                | "SockFlag"
                | "SockType"
                | "SockProtocol"
                | "SockaddrIn"
                | "SockaddrIn6"
                | "SockaddrStorage"
                | "UnixAddr"
                | "TimeSpec"
                | "TimeVal"
                | "Dev"
                | "FcntlArg"
                | "errno"
        ) || seg.ends_with("Flags")
            || seg.ends_with("Flag")
        {
            return true;
        }
    }
    if parts.len() >= 2 {
        let ty = parts[parts.len() - 2].trim_end_matches('>');
        let method = parts[parts.len() - 1];
        if matches!(ty, "DirEntry" | "RawDirEntry")
            && matches!(method, "file_name" | "file_type" | "ino" | "ino64")
        {
            return true;
        }
        if matches!(ty, "AsFd" | "AsRawFd" | "IntoRawFd") {
            return true;
        }
    }
    false
}

/// Read-only process identity / environment metadata queries (`#258.3`) that
/// belong under `EFF_ENV` rather than `EFF_PROCESS` (spawning/signaling).
pub fn is_readonly_process_identity_method(method: &str) -> bool {
    matches!(
        method,
        "getuid"
            | "geteuid"
            | "getgid"
            | "getegid"
            | "getpid"
            | "getppid"
            | "getpgrp"
            | "getpgid"
            | "getsid"
            | "getgroups"
            | "getresuid"
            | "getresgid"
            | "gettid"
            | "uname"
            | "sysinfo"
    )
}

/// Classify a `rustix::*` or `nix::*` syscall callee into effect bits (`#256`, `#258`).
fn classify_syscall_crate(callee: &str) -> u32 {
    if is_pure_syscall_crate_value(callee) {
        return 0;
    }
    // Synthetic ambient markers emitted by `extract.rs` for `CWD` / absolute `*at` paths;
    // the `*at` call itself already supplies `EFF_FS_READ` / `EFF_FS_WRITE` (`#258`).
    if matches!(
        callee,
        "rustix::fs::CWD"
            | "rustix::fs::cwd::cwd"
            | "rustix::fs::cwd"
            | "rustix::fs::at_absolute_path"
    ) {
        return 0;
    }
    let lower = callee.to_ascii_lowercase();
    let method = lower.rsplit("::").next().unwrap_or(&lower);
    let is_write_like = |m: &str| {
        m.contains("write")
            || m.contains("pwrite")
            || m.contains("create")
            || m.contains("mkdir")
            || m.contains("unlink")
            || m.contains("rmdir")
            || m.contains("remove")
            || m.contains("rename")
            || m.contains("link")
            || m.contains("symlink")
            || m.contains("chmod")
            || m.contains("chown")
            || m.contains("trunc")
            || m.contains("sync")
            || m.contains("utimens")
            || m.contains("fallocate")
            || m.contains("flock")
            || m.contains("mknod")
            || m.contains("mkfifo")
            || m.contains("setxattr")
            || m.contains("removexattr")
            || m.contains("mount")
            || m.contains("umount")
            || m.contains("copy_file_range")
            || m.contains("splice")
            || m.contains("sendfile")
    };

    if let Some(rest) = callee.strip_prefix("rustix::") {
        let sub = rest.split("::").next().unwrap_or(rest);
        return match sub {
            "fs" | "mount" => {
                if is_write_like(method) {
                    EFF_FS_WRITE
                } else {
                    EFF_FS_READ
                }
            }
            "io" | "pipe" | "event" => {
                if is_write_like(method) {
                    EFF_FS_WRITE
                } else {
                    EFF_FS_READ
                }
            }
            "net" => EFF_NET,
            "time" => EFF_CLOCK,
            "rand" => EFF_ENV,
            "thread" => {
                if method.contains("sleep") {
                    EFF_CLOCK
                } else if is_readonly_process_identity_method(method) {
                    EFF_ENV
                } else {
                    EFF_PROCESS
                }
            }
            "process" | "system" => {
                if is_readonly_process_identity_method(method) {
                    EFF_ENV
                } else {
                    EFF_PROCESS
                }
            }
            "pty" | "termios" | "mm" | "stdio" | "runtime" => EFF_PROCESS,
            _ => 0,
        };
    }

    if let Some(rest) = callee.strip_prefix("nix::") {
        if rest.starts_with("sys::socket::") {
            return EFF_NET;
        }
        if rest.starts_with("time::") || rest.starts_with("sys::time::") {
            return EFF_CLOCK;
        }
        if rest.starts_with("fcntl::")
            || rest.starts_with("sys::stat::")
            || rest.starts_with("sys::statfs::")
            || rest.starts_with("sys::statvfs::")
            || rest.starts_with("sys::uio::")
            || rest.starts_with("dir::")
            || rest.starts_with("mount::")
        {
            return if is_write_like(method) {
                EFF_FS_WRITE
            } else {
                EFF_FS_READ
            };
        }
        if rest.starts_with("unistd::") {
            if matches!(
                method,
                "read"
                    | "pread"
                    | "lseek"
                    | "lseek64"
                    | "dup"
                    | "dup2"
                    | "dup3"
                    | "pipe"
                    | "pipe2"
                    | "close"
                    | "access"
                    | "faccessat"
                    | "getcwd"
                    | "readlink"
                    | "readlinkat"
                    | "pathconf"
                    | "fpathconf"
                    | "isatty"
            ) {
                return EFF_FS_READ;
            }
            if is_write_like(method) || matches!(method, "chdir" | "fchdir" | "chroot") {
                return EFF_FS_WRITE;
            }
            if is_readonly_process_identity_method(method) {
                return EFF_ENV;
            }
            return EFF_PROCESS;
        }
        if rest.starts_with("sys::utsname::") {
            return EFF_ENV;
        }
        if rest.starts_with("sys::signal::")
            || rest.starts_with("sys::wait::")
            || rest.starts_with("sys::prctl::")
            || rest.starts_with("sys::ptrace::")
            || rest.starts_with("sys::reboot::")
            || rest.starts_with("sys::resource::")
            || rest.starts_with("pty::")
            || rest.starts_with("sched::")
        {
            return EFF_PROCESS;
        }
    }
    0
}

fn classify_std_os_callee(callee: &str) -> u32 {
    if !callee.starts_with("std::os::") {
        return 0;
    }
    if is_pure_std_os_net_value_type(callee) {
        return 0;
    }
    // Check trait paths like `std::os::unix::fs::MetadataExt::ino` or `FileExt::read_at`.
    if let Some((prefix, method)) = callee.rsplit_once("::") {
        if is_pure_std_os_ext_trait(prefix) {
            return 0;
        }
        if prefix.ends_with("::FileExt") {
            return match method {
                "write_at" | "write_all_at" | "write_vectored_at" | "seek_write" => EFF_FS_WRITE,
                _ => EFF_FS_READ,
            };
        }
        if prefix.ends_with("::CommandExt") {
            return EFF_PROCESS;
        }
    }
    if callee.starts_with("std::os::unix::fs::")
        || callee.starts_with("std::os::windows::fs::")
        || callee.starts_with("std::os::wasi::fs::")
    {
        let method = callee.rsplit("::").next().unwrap_or(callee);
        return match method {
            "chroot" => EFF_FS_WRITE | EFF_PROCESS,
            "symlink" | "chown" | "lchown" | "fchown" | "symlink_file" | "symlink_dir"
            | "junction_point" | "link" | "symlink_path" | "rename" => EFF_FS_WRITE,
            _ => 0,
        };
    }
    if callee.starts_with("std::os::unix::net::") {
        return EFF_NET;
    }
    if callee == "std::os::unix::process::parent_id" {
        return EFF_ENV;
    }
    if callee.starts_with("std::os::fd::") {
        let method = callee.rsplit("::").next().unwrap_or(callee);
        if method.starts_with("try_clone") {
            return EFF_FS_READ;
        }
    }
    0
}

fn classify_trait_impl_callee(self_ty: &str, trait_path: &str, method: &str) -> u32 {
    if is_pure_std_os_ext_trait(trait_path) {
        return 0;
    }
    if trait_path.starts_with("std::os::") && trait_path.ends_with("::FileExt") {
        return match method {
            "write_at" | "write_all_at" | "write_vectored_at" | "seek_write" => EFF_FS_WRITE,
            _ => EFF_FS_READ,
        };
    }
    if trait_path.starts_with("std::os::") && trait_path.ends_with("::CommandExt") {
        return EFF_PROCESS;
    }
    let is_file_self = self_ty == "std::fs::File"
        || self_ty.ends_with("::fs::File")
        || self_ty.ends_with("::fs::file::File");
    let is_read_stream_self =
        self_ty == "tauten::cap::ReadStream" || self_ty.ends_with("::ReadStream");
    let is_net_self = (self_ty.starts_with("std::net::") && !is_pure_net_value_type(self_ty))
        || self_ty.starts_with("tokio::net::")
        || (self_ty.starts_with("std::os::unix::net::") && !is_pure_std_os_net_value_type(self_ty));

    let is_io_read_trait = matches!(
        trait_path,
        "std::io::Read"
            | "std::io::BufRead"
            | "std::io::Seek"
            | "tokio::io::async_read::AsyncRead"
            | "tokio::io::util::async_read_ext::AsyncReadExt"
            | "tokio::io::async_buf_read::AsyncBufRead"
            | "tokio::io::util::async_buf_read_ext::AsyncBufReadExt"
            | "tokio::io::async_seek::AsyncSeek"
            | "tokio::io::util::async_seek_ext::AsyncSeekExt"
    );
    let is_io_write_trait = matches!(
        trait_path,
        "std::io::Write"
            | "tokio::io::async_write::AsyncWrite"
            | "tokio::io::util::async_write_ext::AsyncWriteExt"
    );

    if is_file_self {
        if is_io_write_trait {
            return EFF_FS_WRITE;
        }
        if is_io_read_trait {
            return EFF_FS_READ;
        }
    }
    if is_read_stream_self && is_io_read_trait {
        return EFF_FS_READ;
    }
    if is_net_self && (is_io_read_trait || is_io_write_trait) {
        return EFF_NET;
    }
    // Check `rustix` / `nix` trait impls if any.
    let norm = format!("{trait_path}::{method}");
    classify_syscall_crate(&norm)
}

/// Returns `true` for OS / ambient randomness callees across `getrandom`,
/// `rand`, and `rand_core` (`#259`), while leaving deterministic seeded PRNGs
/// (`StdRng::seed_from_u64`, `ChaCha8Rng::from_seed`) and `getrandom::Error`
/// pure (`false`).
pub fn is_ambient_rng_callee(callee: &str) -> bool {
    let norm = strip_inherent_impl_wrapper(callee);
    let callee = norm.as_ref();
    if let Some((self_ty, trait_path, method)) = split_trait_impl_callee(callee) {
        if self_ty.ends_with("::OsRng") || self_ty.ends_with("::ThreadRng") {
            return true;
        }
        if trait_path.ends_with("::SeedableRng")
            && matches!(method, "from_os_rng" | "try_from_os_rng" | "from_entropy")
        {
            return true;
        }
        return false;
    }
    if callee.starts_with("getrandom::") {
        // Pure error inspection/conversion stays pure.
        if callee.starts_with("getrandom::error::")
            || callee.contains("::Error::")
            || callee.contains("::error::")
        {
            return false;
        }
        return true;
    }
    if callee.starts_with("rand_core::OsRng::")
        || callee.starts_with("rand_core::os::OsRng::")
        || callee.starts_with("rand::rngs::OsRng::")
        || callee.starts_with("rand::rngs::os::OsRng::")
        || callee.starts_with("rand::rngs::ThreadRng::")
        || callee.starts_with("rand::rngs::thread::ThreadRng::")
        || callee.starts_with("rand::rngs::thread::rng")
    {
        return true;
    }
    if let Some(rest) = callee.strip_prefix("rand::") {
        let method = rest.rsplit("::").next().unwrap_or(rest);
        if matches!(
            method,
            "rng"
                | "thread_rng"
                | "random"
                | "random_iter"
                | "random_range"
                | "random_bool"
                | "random_ratio"
                | "fill"
                | "from_os_rng"
                | "try_from_os_rng"
                | "from_entropy"
        ) && !rest.contains("SeedableRng::seed_from_u64")
            && !rest.contains("SeedableRng::from_seed")
        {
            return true;
        }
    }
    if callee.ends_with("::from_os_rng")
        || callee.ends_with("::try_from_os_rng")
        || callee.ends_with("::from_entropy")
    {
        return true;
    }
    false
}

/// Fine-grained method classification for `tauten::cap::*` (`#264`, `#259`, `#260`):
/// - Pure zero-syscall constructors (`Subprocess::{any, allow}`, `WallClock::system`,
///   `MonotonicClock::system`, `HttpEndpoint::new`, `Entropy::system`, `Identity::system`)
///   and pure in-memory accessors (`.root()`, `.is_allowed()`, `.label()`, `.origin()`,
///   `Environment::{var, var_str, iter, len, is_empty}`) return `Some(0)` so minting a
///   capability in `#[tauten::startup]` is never falsely charged as using it (`TAU-S050`
///   enforces where minters may be called).
/// - Syscall-performing constructors and capability usage methods return their exact effect bits.
fn classify_tauten_cap_callee(callee: &str) -> Option<u32> {
    let (ty, method) = if let Some(rest) = callee
        .strip_prefix("tauten::cap::")
        .or_else(|| callee.strip_prefix("tauten::dir_fd::"))
    {
        rest.rsplit_once("::")?
    } else {
        // Also support re-exported or short paths like `::Subprocess::command`.
        let (prefix, method) = callee.rsplit_once("::")?;
        let ty = prefix.rsplit("::").next()?;
        if !matches!(
            ty,
            "ReadDir"
                | "ReadDirFd"
                | "WriteDir"
                | "WriteDirFd"
                | "EntryName"
                | "DirStat"
                | "DirFdError"
                | "OpenBeneathFlags"
                | "StagedWrite"
                | "ReadStream"
                | "HttpEndpoint"
                | "WallClock"
                | "MonotonicClock"
                | "Subprocess"
                | "Entropy"
                | "Environment"
                | "Identity"
        ) {
            return None;
        }
        (ty, method)
    };

    match ty {
        "EntryName" | "DirFdError" | "OpenBeneathFlags" => Some(0),
        "DirStat" => match method {
            "from_fd" => Some(EFF_FS_READ),
            _ => Some(0),
        },
        "ReadDir" => match method {
            "root" => Some(0),
            _ => Some(EFF_FS_READ),
        },
        "ReadDirFd" => match method {
            "as_fd" => Some(0),
            _ => Some(EFF_FS_READ),
        },
        "WriteDir" => match method {
            "root" | "as_read_dir" => Some(0),
            "open_existing"
            | "resolve"
            | "metadata"
            | "symlink_metadata"
            | "exists"
            | "read"
            | "read_bounded"
            | "read_to_string_bounded" => Some(EFF_FS_READ),
            _ => Some(EFF_FS_WRITE),
        },
        "WriteDirFd" => match method {
            "as_fd" | "as_read_dir" => Some(0),
            "open"
            | "open_search"
            | "open_dir"
            | "open_dir_rel"
            | "open_dir_following"
            | "open_file"
            | "open_file_with_stat"
            | "open_file_following"
            | "open_file_with_stat_following"
            | "open_file_raw"
            | "stat"
            | "lstat"
            | "stat_following"
            | "read_link"
            | "read_dir"
            | "resolve" => Some(EFF_FS_READ),
            _ => Some(EFF_FS_WRITE),
        },
        "StagedWrite" => match method {
            "target" => Some(0),
            _ => Some(EFF_FS_WRITE),
        },
        "ReadStream" => match method {
            "label" | "from_bytes" => Some(0),
            _ => Some(EFF_FS_READ),
        },
        "HttpEndpoint" => match method {
            "new" | "origin" | "redirect_policy" => Some(0),
            _ => Some(EFF_NET),
        },
        "WallClock" | "MonotonicClock" => match method {
            "system" => Some(0),
            _ => Some(EFF_CLOCK),
        },
        "Subprocess" => match method {
            "any" | "allow" | "is_allowed" => Some(0),
            _ => Some(EFF_PROCESS),
        },
        "Entropy" => match method {
            "system" | "seeded" => Some(0),
            _ => Some(EFF_ENV),
        },
        "Environment" => match method {
            "snapshot" => Some(EFF_ENV),
            _ => Some(0),
        },
        "Identity" => match method {
            "system" | "fake_unix" => Some(0),
            _ => Some(EFF_ENV),
        },
        _ => None,
    }
}

/// Classify direct effect bits for a single canonical callee `DefPath`.
pub fn classify_callee(callee: &str, kind: CallKind, is_unsafe: bool) -> u32 {
    let mut mask = 0u32;
    if is_unsafe {
        mask |= EFF_UNSAFE;
    }
    if kind == CallKind::Foreign {
        mask |= EFF_FFI | EFF_UNSAFE;
    }

    // Resolved trait-impl calls `<SelfTy as TraitPath>::method` (`#256`).
    if let Some((self_ty, trait_path, method)) = split_trait_impl_callee(callee) {
        if is_ambient_rng_callee(callee) {
            mask |= EFF_ENV;
        }
        mask |= classify_trait_impl_callee(self_ty, trait_path, method);
        return mask;
    }

    // Normalize inherent-impl MIR paths like `rustix::fs::constants::<impl rustix::fs::FileType>::is_file` (`#258`).
    let norm = strip_inherent_impl_wrapper(callee);
    let callee = norm.as_ref();

    // `tauten::cap::*` fine-grained constructor vs. usage classification (`#264`, `#259`, `#260`).
    if let Some(cap_bits) = classify_tauten_cap_callee(callee) {
        mask |= cap_bits;
        return mask;
    }

    // `std::os::*` extension traits & OS-specific syscalls (`#256`).
    if callee.starts_with("std::os::") {
        mask |= classify_std_os_callee(callee);
        return mask;
    }

    // `rustix::*` and `nix::*` raw syscall crates (`#256`).
    if callee.starts_with("rustix::") || callee.starts_with("nix::") {
        mask |= classify_syscall_crate(callee);
        return mask;
    }

    // OS / ambient randomness (`getrandom`, `rand::rng`/`thread_rng`/`OsRng`, `#259`).
    if is_ambient_rng_callee(callee) {
        mask |= EFF_ENV;
    }

    // Filesystem read / write (excluding pure value accessors/builders `#251`,
    // and including `std::path::Path` syscall methods `#249`).
    if is_path_io_method(callee) {
        mask |= EFF_FS_READ;
    } else if (callee.starts_with("std::fs::") || callee.starts_with("tokio::fs::"))
        && !is_pure_fs_value_or_builder(callee)
    {
        let lower = callee.to_ascii_lowercase();
        if lower.contains("write")
            || lower.contains("create")
            || lower.contains("remove")
            || lower.contains("rename")
            || lower.contains("copy")
            || lower.contains("set_permissions")
            || lower.contains("set_len")
            || lower.contains("set_modified")
            || lower.contains("set_times")
            || lower.contains("hard_link")
            || lower.contains("symlink")
            || lower.contains("truncate")
            || lower.contains("sync_all")
            || lower.contains("sync_data")
        {
            mask |= EFF_FS_WRITE;
        } else {
            mask |= EFF_FS_READ;
        }
    } else if callee.starts_with("tempfile::") {
        mask |= EFF_FS_WRITE;
    }

    // Network / HTTP (excluding pure value types like `IpAddr` / `SocketAddr`, `#243`)
    if (!is_pure_net_value_type(callee) && callee.starts_with("std::net::"))
        || callee.starts_with("tokio::net::")
        || callee.starts_with("reqwest::")
        || callee.starts_with("hyper::")
        || callee.starts_with("ureq::")
    {
        mask |= EFF_NET;
    }

    // Clock / Wall time
    if callee == "std::time::SystemTime::now"
        || callee == "std::time::Instant::now"
        || callee.starts_with("tokio::time::")
        || callee.starts_with("chrono::Utc::now")
        || callee.starts_with("chrono::Local::now")
        || callee.starts_with("time::OffsetDateTime::now")
    {
        mask |= EFF_CLOCK;
    }

    // Process environment, args & read-only process identity (`#258.3`)
    if callee.starts_with("std::env::")
        || callee == "std::process::id"
        || callee.starts_with("dotenvy::")
    {
        mask |= EFF_ENV;
    }

    // Subprocess spawning / exit
    if callee.starts_with("std::process::Command::")
        || callee == "std::process::exit"
        || callee == "std::process::abort"
        || callee.starts_with("tokio::process::")
    {
        mask |= EFF_PROCESS;
    }

    mask
}

/// Classify direct effect bits for `callee`, consulting `[effects.extern]`
/// overrides from `config` while never stripping compiler-proven `EFF_UNSAFE`
/// or `EFF_FFI` (`#256`).
pub fn classify_callee_with_config(
    callee: &str,
    kind: CallKind,
    is_unsafe: bool,
    config: &V2Config,
) -> (u32, bool) {
    if let Some((_, rule)) = match_extern_rule(callee, config) {
        let mut mask = 0u32;
        if is_unsafe {
            mask |= EFF_UNSAFE;
        }
        if kind == CallKind::Foreign {
            mask |= EFF_FFI | EFF_UNSAFE;
        }
        for raw in rule.effects() {
            if let Some(bits) = parse_effect_name(raw) {
                mask |= bits;
            }
        }
        return (mask, true);
    }
    (classify_callee(callee, kind, is_unsafe), false)
}

/// Classify capability effect bits carried by holding an ADT type (used for
/// closure/coroutine capture tracking `Sovel A55/A68` and `dyn Trait` coercions).
pub fn classify_capability_adt(adt_path: &str) -> u32 {
    let mut mask = 0u32;
    if adt_path.ends_with("::ReadDir")
        || adt_path.ends_with("::ReadDirFd")
        || adt_path == "std::fs::ReadDir"
        || adt_path.ends_with("::ReadStream")
    {
        mask |= EFF_FS_READ;
    }
    if adt_path.ends_with("::WriteDir")
        || adt_path.ends_with("::WriteDirFd")
        || adt_path == "std::fs::File"
        || adt_path == "tokio::fs::File"
    {
        mask |= EFF_FS_WRITE | EFF_FS_READ;
    }
    if adt_path.ends_with("::HttpEndpoint")
        || adt_path.starts_with("std::net::Tcp")
        || adt_path.starts_with("std::net::Udp")
        || adt_path.starts_with("tokio::net::Tcp")
        || adt_path.starts_with("tokio::net::Udp")
        || adt_path == "reqwest::Client"
        || adt_path == "reqwest::blocking::Client"
    {
        mask |= EFF_NET;
    }
    if adt_path.ends_with("::WallClock") || adt_path.ends_with("::MonotonicClock") {
        mask |= EFF_CLOCK;
    }
    if adt_path.ends_with("::Subprocess")
        || adt_path == "std::process::Command"
        || adt_path == "tokio::process::Command"
    {
        mask |= EFF_PROCESS;
    }
    if adt_path.ends_with("::Entropy") || adt_path.ends_with("::Identity") {
        mask |= EFF_ENV;
    }
    // Note: `tauten::cap::Environment` is intentionally 0 (immutable in-memory
    // snapshot with no syscall authority, so pure components may capture `&Environment`
    // in closures, `#260`).
    mask
}

/// Compute transitive capability bits carried by any ADT path using the
/// workspace `transitive_adt_graph`.
fn adt_capability_mask(
    adt_paths: &[String],
    adt_closure: &BTreeMap<String, BTreeSet<String>>,
) -> u32 {
    let mut mask = 0u32;
    for p in adt_paths {
        mask |= classify_capability_adt(p);
        if let Some(reach) = adt_closure.get(p) {
            for r in reach {
                mask |= classify_capability_adt(r);
            }
        }
    }
    mask
}

/// Formatting traits whose `dyn` coercion (`format!("{x:?}")`) formats metadata
/// rather than invoking capabilities carried by fields of the formatted ADT (#234).
fn is_formatting_trait(trait_path: &str) -> bool {
    matches!(
        trait_path,
        "core::fmt::Debug"
            | "std::fmt::Debug"
            | "core::fmt::Display"
            | "std::fmt::Display"
            | "core::fmt::LowerHex"
            | "std::fmt::LowerHex"
            | "core::fmt::UpperHex"
            | "std::fmt::UpperHex"
            | "core::fmt::Octal"
            | "std::fmt::Octal"
            | "core::fmt::Binary"
            | "std::fmt::Binary"
            | "core::fmt::Pointer"
            | "std::fmt::Pointer"
            | "core::fmt::LowerExp"
            | "std::fmt::LowerExp"
            | "core::fmt::UpperExp"
            | "std::fmt::UpperExp"
    )
}

fn has_pure_attr(attrs: &[String]) -> bool {
    attrs
        .iter()
        .any(|a| a == "tauten::pure" || a == "pure" || a.ends_with("::pure"))
}

/// Run fixed-point effect propagation via Lean-proved `tauten-analyzer-kernel`
/// and emit `TAU-E001` diagnostics for any component budget violations.
pub fn analyze_effects(
    crates: &[CrateFacts],
    config: &V2Config,
) -> (EffectsReport, Vec<Diagnostic>) {
    let adt_closure = transitive_adt_graph(crates);

    // 1. Collect all non-test workspace items into a deterministic indexed table.
    let mut all_items: Vec<(&str, &ItemFacts)> = Vec::new();
    for c in crates {
        for item in &c.items {
            if !item.is_test {
                all_items.push((c.crate_name.as_str(), item));
            }
        }
    }
    all_items.sort_by(|a, b| a.1.def_path.cmp(&b.1.def_path));

    let mut id_by_path: BTreeMap<String, usize> = BTreeMap::new();
    let mut node_names: Vec<String> = Vec::with_capacity(all_items.len());
    for (_, item) in &all_items {
        if !id_by_path.contains_key(&item.def_path) {
            let idx = node_names.len();
            id_by_path.insert(item.def_path.clone(), idx);
            node_names.push(item.def_path.clone());
        }
    }

    // Compute each workspace crate's transitive dependency closure so `dyn::<Trait>`
    // coercions in downstream `*-io` crates never retroactively taint unrelated
    // upstream pure crates (#226, #234).
    let workspace_crates: BTreeSet<&str> = crates.iter().map(|c| c.crate_name.as_str()).collect();
    let mut crate_deps: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
    for c in crates {
        let deps = crate_deps.entry(c.crate_name.as_str()).or_default();
        deps.insert(c.crate_name.as_str());
        for item in &c.items {
            if item.is_test {
                continue;
            }
            for call in &item.calls {
                if workspace_crates.contains(call.callee_crate.as_str()) {
                    deps.insert(call.callee_crate.as_str());
                }
            }
        }
        for adt in &c.adts {
            for v in &adt.variants {
                for f in &v.fields {
                    for p in &f.ty.adt_paths {
                        if let Some((head, _)) = p.split_once("::")
                            && workspace_crates.contains(head)
                        {
                            deps.insert(head);
                        }
                    }
                }
            }
        }
    }
    let mut dep_closure: BTreeMap<&str, BTreeSet<&str>> = crate_deps.clone();
    loop {
        let mut changed = false;
        let snapshot = dep_closure.clone();
        for (&krate, set) in &mut dep_closure {
            let cur: Vec<&str> = set.iter().copied().collect();
            for dep in cur {
                if let Some(sub) = snapshot.get(dep) {
                    for &s in sub {
                        if set.insert(s) {
                            changed = true;
                        }
                    }
                }
            }
            let _ = krate;
        }
        if !changed {
            break;
        }
    }

    // Reserve per-(crate, trait) synthetic `dyn::<crate>::<Trait>` nodes (#226, #234).
    // Each coercing crate writes into its own `(coercer_crate, trait)` node; callers
    // performing real `dyn Trait` dispatch in `caller_crate` connect ONLY to
    // `(coercer_crate, trait)` nodes where `coercer_crate ∈ dep_closure[caller_crate]`.
    let mut dyn_nodes: BTreeMap<(String, String), usize> = BTreeMap::new();
    let mut dyn_crates_by_trait: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let ensure_dyn_node = |coercer_crate: &str,
                           trait_path: &str,
                           dyn_nodes: &mut BTreeMap<(String, String), usize>,
                           dyn_crates_by_trait: &mut BTreeMap<String, BTreeSet<String>>,
                           node_names: &mut Vec<String>|
     -> usize {
        let key = (coercer_crate.to_owned(), trait_path.to_owned());
        if let Some(&idx) = dyn_nodes.get(&key) {
            idx
        } else {
            let idx = node_names.len();
            dyn_nodes.insert(key, idx);
            dyn_crates_by_trait
                .entry(trait_path.to_owned())
                .or_default()
                .insert(coercer_crate.to_owned());
            node_names.push(format!("dyn::{coercer_crate}::{trait_path}"));
            idx
        }
    };

    for (crate_name, item) in &all_items {
        for dc in &item.dyn_coercions {
            ensure_dyn_node(
                crate_name,
                &dc.target_trait,
                &mut dyn_nodes,
                &mut dyn_crates_by_trait,
                &mut node_names,
            );
        }
    }

    let n = node_names.len();
    let mut direct: Vec<u32> = vec![0; n];
    let mut edges: Vec<Edge> = Vec::new();
    let mut edge_set: BTreeSet<(usize, usize)> = BTreeSet::new();
    let mut add_edge = |from: usize, to: usize| {
        if from != to && edge_set.insert((from, to)) {
            edges.push(Edge { from, to });
        }
    };

    let mut diagnostics = Vec::new();
    // Validate `[effects.extern]` effect names so typos never silently map to `0` (`TAU-E003`, `#256`).
    for (pat, rule) in &config.effects.extern_rules {
        for raw in rule.effects() {
            if parse_effect_name(raw).is_none() {
                diagnostics.push(Diagnostic {
                    rule: "TAU-E003".into(),
                    severity: Severity::Error,
                    claim_basis: ClaimBasis::CompilerMir,
                    item: pat.clone(),
                    span: tauten_facts::SourceSpan::default(),
                    message: format!(
                        "unknown effect name `{raw}` in `[effects.extern]` pattern `{pat}`"
                    ),
                    detail: Some(
                        "valid effect names: fs, fs.read, fs.write, net, clock, env, process, unsafe, ffi, all"
                            .into(),
                    ),
                    help: Some(
                        "fix the typo in `tauten.v2.toml` under `[effects.extern]`".into(),
                    ),
                });
            }
        }
    }

    let mut unmodeled_ext_sets: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();

    // 2. Populate direct effects and call/capture/dyn edges.
    for (crate_name, item) in &all_items {
        let Some(&idx) = id_by_path.get(&item.def_path) else {
            continue;
        };
        let pure_comp = config.match_component(&item.module_path).and_then(|c| {
            config
                .components
                .get(c)
                .filter(|cfg| cfg.effects.is_empty() && !cfg.allow_unsafe)
                .map(|_| c)
        });

        // Direct unsafe / FFI / raw inline-asm syscalls from item signature & unsafe sites (`#256`).
        if item.is_unsafe_fn || !item.unsafe_sites.is_empty() {
            direct[idx] |= EFF_UNSAFE;
        }
        if item
            .unsafe_sites
            .iter()
            .any(|s| matches!(s.kind, UnsafeKind::ExternCall | UnsafeKind::InlineAsm))
        {
            direct[idx] |= EFF_FFI | EFF_UNSAFE;
        }

        // Direct effects & call graph edges.
        for call in &item.calls {
            let (bits, matched_extern) =
                classify_callee_with_config(&call.callee, call.kind, call.is_unsafe, config);
            direct[idx] |= bits;
            if let Some(comp_name) = pure_comp
                && bits == 0
                && !matched_extern
                && !call.callee_crate.is_empty()
                && !call.callee_crate.starts_with('<')
                && !call.callee_crate.starts_with('{')
                && !workspace_crates.contains(call.callee_crate.as_str())
                && !matches!(
                    call.callee_crate.as_str(),
                    "core" | "alloc" | "std" | "tauten" | "proc_macro"
                )
            {
                unmodeled_ext_sets
                    .entry(comp_name.to_owned())
                    .or_default()
                    .insert(call.callee_crate.clone());
            }
            if let Some(&callee_idx) = id_by_path.get(&call.callee) {
                add_edge(idx, callee_idx);
            }
            // Only connect ACTUAL dynamic dispatch (`dyn Trait` receiver, not
            // statically monomorphized generic `T: Trait` calls) to `dyn` nodes
            // in crates reachable from this crate's dependency closure (#226, #234).
            if call.kind == CallKind::TraitMethod
                && call.is_dyn_dispatch
                && let Some((trait_prefix, _)) = call.callee.rsplit_once("::")
                && let Some(coercing_crates) = dyn_crates_by_trait.get(trait_prefix)
            {
                let allowed = dep_closure.get(crate_name);
                for coercer in coercing_crates {
                    if allowed.is_some_and(|s| s.contains(coercer.as_str()))
                        && let Some(&dyn_idx) =
                            dyn_nodes.get(&(coercer.clone(), trait_prefix.to_owned()))
                    {
                        add_edge(idx, dyn_idx);
                    }
                }
            }
        }

        // Closure / coroutine capture tracking (Sovel A55/A68).
        for cap in &item.captures {
            let cap_bits = adt_capability_mask(&cap.ty.adt_paths, &adt_closure);
            direct[idx] |= cap_bits;
            // Enclosing parent that constructs this closure inherits its effects.
            if let Some(&parent_idx) = id_by_path.get(&cap.parent_def_path) {
                add_edge(parent_idx, idx);
            }
        }

        // `dyn Trait` unsizing coercion tracking (Sovel A55/A68):
        // Coercing a closure or capability-carrying struct to `dyn Trait`
        // propagates its effects to `dyn::<crate>::<Trait>` (and to the coercing item).
        // Formatting traits (`Debug`, `Display`, etc.) only format metadata — do NOT
        // attribute an ADT's I/O capabilities to `format!("{x:?}")` (#234).
        for dc in &item.dyn_coercions {
            let dyn_idx = dyn_nodes[&((*crate_name).to_owned(), dc.target_trait.clone())];
            if !is_formatting_trait(&dc.target_trait) {
                let cap_bits = adt_capability_mask(&dc.source_ty.adt_paths, &adt_closure);
                direct[dyn_idx] |= cap_bits;
            }
            for src_path in &dc.source_ty.adt_paths {
                if let Some(&src_idx) = id_by_path.get(src_path) {
                    add_edge(dyn_idx, src_idx);
                    add_edge(idx, src_idx);
                }
            }
        }
    }

    // 3. Call the Lean-proved fixed-point propagation kernel!
    let propagated = propagate(&direct, &edges);

    // 4. Build per-node budget masks from `[components.*]` and `#[tauten::pure]` (#236),
    //    then call Lean-proved `violations` + `budget_clean`.
    let mut budgets: Vec<u32> = vec![EFF_ALL; n];
    let mut comp_by_idx: Vec<Option<String>> = vec![None; n];
    let mut pure_by_idx: Vec<bool> = vec![false; n];
    for (_, item) in &all_items {
        let idx = id_by_path[&item.def_path];
        if let Some(comp_name) = config.match_component(&item.module_path) {
            comp_by_idx[idx] = Some(comp_name.to_owned());
            if let Some(comp_cfg) = config.components.get(comp_name) {
                budgets[idx] = budget_mask_for(comp_cfg);
            }
        }
        if has_pure_attr(&item.attrs) {
            pure_by_idx[idx] = true;
            budgets[idx] = 0;
        }
    }

    let viol = violations(&propagated, &budgets);
    let clean = budget_clean(&viol);

    // 5. Build adjacency list for shortest witness paths when reporting violations.
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n];
    for e in &edges {
        adj[e.from].push(e.to);
    }

    let mut by_component_masks: BTreeMap<String, u32> = BTreeMap::new();
    let mut by_crate_masks: BTreeMap<String, u32> = BTreeMap::new();
    let mut item_effects: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut item_masks: BTreeMap<String, u32> = BTreeMap::new();
    let mut direct_masks: BTreeMap<String, u32> = BTreeMap::new();

    for (crate_name, item) in &all_items {
        let idx = id_by_path[&item.def_path];
        let p = propagated[idx];
        let d = direct[idx];
        item_masks.insert(item.def_path.clone(), p);
        direct_masks.insert(item.def_path.clone(), d);
        *by_crate_masks.entry((*crate_name).to_owned()).or_default() |= p;
        if p != 0 {
            item_effects.insert(item.def_path.clone(), mask_to_names(p));
        }
        if let Some(comp_name) = &comp_by_idx[idx] {
            *by_component_masks.entry(comp_name.clone()).or_default() |= p;
        }
        let forbidden = viol[idx];
        if forbidden != 0 {
            let forbidden_names = mask_to_names(forbidden).join(", ");
            let allowed_names = {
                let names = mask_to_names(budgets[idx]);
                if names.is_empty() {
                    "none (pure)".to_owned()
                } else {
                    names.join(", ")
                }
            };
            let witness = shortest_witness(idx, forbidden, &direct, &adj, &node_names);
            let subject = if pure_by_idx[idx] {
                "`#[tauten::pure]` item".to_owned()
            } else if let Some(comp_name) = &comp_by_idx[idx] {
                format!("component `{comp_name}`")
            } else {
                "item".to_owned()
            };
            diagnostics.push(Diagnostic {
                rule: "TAU-E001".into(),
                severity: Severity::Error,
                claim_basis: ClaimBasis::ProvedUnderAssumptions,
                item: item.def_path.clone(),
                span: item.span.clone(),
                message: format!(
                    "{subject} forbids effect(s) [{forbidden_names}] (allowed: {allowed_names})"
                ),
                detail: Some(format!("witness chain: {witness}")),
                help: Some(effect_help_hint(forbidden)),
            });
        }
    }

    let by_component = by_component_masks
        .into_iter()
        .map(|(k, m)| (k, mask_to_names(m)))
        .collect();
    let by_crate = by_crate_masks
        .into_iter()
        .map(|(k, m)| (k, mask_to_names(m)))
        .collect();

    let unmodeled_external_in_pure: BTreeMap<String, Vec<String>> = unmodeled_ext_sets
        .into_iter()
        .filter(|(_, s)| !s.is_empty())
        .map(|(k, s)| (k, s.into_iter().collect()))
        .collect();

    let report = EffectsReport {
        nodes: n,
        edges: edges.len(),
        budget_clean: clean,
        by_component,
        by_crate,
        item_effects,
        unmodeled_external_in_pure,
        item_masks,
        direct_masks,
    };

    (report, diagnostics)
}

/// BFS to find a shortest call/capture witness from `start` to a node whose
/// direct mask contains any bit of `forbidden`.
fn shortest_witness(
    start: usize,
    forbidden: u32,
    direct: &[u32],
    adj: &[Vec<usize>],
    node_names: &[String],
) -> String {
    if (direct[start] & forbidden) != 0 {
        return format!("{} (direct)", node_names[start]);
    }
    let mut visited = vec![false; node_names.len()];
    let mut parent: Vec<Option<usize>> = vec![None; node_names.len()];
    let mut queue = VecDeque::new();
    visited[start] = true;
    queue.push_back(start);

    let mut hit = None;
    while let Some(u) = queue.pop_front() {
        for &v in &adj[u] {
            if !visited[v] {
                visited[v] = true;
                parent[v] = Some(u);
                if (direct[v] & forbidden) != 0 {
                    hit = Some(v);
                    break;
                }
                queue.push_back(v);
            }
        }
        if hit.is_some() {
            break;
        }
    }

    let Some(mut cur) = hit else {
        return node_names[start].clone();
    };
    let mut chain = vec![node_names[cur].as_str()];
    while let Some(p) = parent[cur] {
        chain.push(node_names[p].as_str());
        cur = p;
    }
    chain.reverse();
    chain.join(" -> ")
}

fn effect_help_hint(forbidden: u32) -> String {
    let mut caps = Vec::new();
    if (forbidden & EFF_FS_READ) != 0 {
        caps.push("`tauten::cap::ReadDir`");
    }
    if (forbidden & EFF_FS_WRITE) != 0 {
        caps.push("`tauten::cap::WriteDir` / `tauten::durable::publish_atomic`");
    }
    if (forbidden & EFF_NET) != 0 {
        caps.push("`tauten::cap::HttpEndpoint`");
    }
    if (forbidden & EFF_CLOCK) != 0 {
        caps.push("`tauten::cap::WallClock` / `MonotonicClock`");
    }
    if (forbidden & EFF_PROCESS) != 0 {
        caps.push("`tauten::cap::Subprocess`");
    }
    if caps.is_empty() {
        "push this effect to an edge adapter component or keep pure logic decoupled from ambient I/O"
            .into()
    } else {
        format!(
            "move the I/O behind an edge adapter taking {} minted in `#[tauten::startup]`, or split pure logic out",
            caps.join(", ")
        )
    }
}
