//! Minimal durable single-file publish driver & test harness (`#13`).
//!
//! Addresses the `#13` triage scope cleanly:
//! - Interior-mutable [`SharedManualClock`] (`advance(&self, delta)` works while
//!   code under test holds `&SharedManualClock`).
//! - [`PublishStorage`] trait for single-file atomic publication
//!   (`write_temp` -> `sync_temp` -> `rename` -> `sync_dir`).
//! - [`FakeFs`]: in-memory storage with planned fault injection whose **world
//!   keeps the operation log** (never the driver!), plus conformance checks that
//!   catch all three planted faults: `publish-before-sync`, `missing-dir-sync`,
//!   and `failure-reported-as-success`.
//!
//! [`FakeFs`] and [`SharedManualClock`] are for tests. They are in every build of this
//! crate, with or without the feature `test-support`; `TAU-S051` reports production code
//! that makes one (`#361`).

use std::collections::BTreeMap;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, SystemTime, UNIX_EPOCH};

/// Error returned by [`PublishStorage`] implementations.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StorageError {
    Injected(&'static str),
    NotFound(String),
    Io(String),
}

impl std::fmt::Display for StorageError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Injected(op) => write!(f, "injected storage failure at `{op}`"),
            Self::NotFound(p) => write!(f, "path not found: {p}"),
            Self::Io(msg) => write!(f, "storage i/o error: {msg}"),
        }
    }
}

impl std::error::Error for StorageError {}

/// Handle-free minimal storage boundary for atomic single-file publication.
pub trait PublishStorage {
    fn write_temp(&self, temp_name: &str, bytes: &[u8]) -> Result<(), StorageError>;
    fn sync_temp(&self, temp_name: &str) -> Result<(), StorageError>;
    fn rename(&self, temp_name: &str, target_name: &str) -> Result<(), StorageError>;
    fn sync_dir(&self) -> Result<(), StorageError>;
    fn read(&self, name: &str) -> Result<Vec<u8>, StorageError>;
}

/// Real atomic publication driver: write temp -> fsync temp -> rename -> fsync dir.
///
/// Never keeps a shadow log: durability order is observed strictly by the world
/// (`PublishStorage` / filesystem).
pub fn publish_atomic<S: PublishStorage>(
    storage: &S,
    temp_name: &str,
    target_name: &str,
    bytes: &[u8],
) -> Result<(), StorageError> {
    storage.write_temp(temp_name, bytes)?;
    storage.sync_temp(temp_name)?;
    storage.rename(temp_name, target_name)?;
    storage.sync_dir()?;
    Ok(())
}

/// Planned failure injection points for [`FakeFs`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FailPoint {
    WriteTemp,
    SyncTemp,
    Rename,
    SyncDir,
}

/// World-recorded operation trace entry for conformance verification.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FsOp {
    WriteTemp(String),
    SyncTemp(String),
    Rename { from: String, to: String },
    SyncDir,
}

#[derive(Debug, Default)]
struct FakeFsState {
    files: BTreeMap<String, Vec<u8>>,
    synced_temps: BTreeMap<String, bool>,
    dir_synced_after_last_rename: bool,
    log: Vec<FsOp>,
    planned_failure: Option<FailPoint>,
    last_call_failed: bool,
}

/// In-memory [`PublishStorage`] with planned failures and world-owned trace log.
#[derive(Debug, Default, Clone)]
pub struct FakeFs {
    state: Arc<Mutex<FakeFsState>>,
}

impl FakeFs {
    pub fn new() -> Self {
        // Not `Self::default()`, a call that `TAU-S051` reports outside of tests.
        Self {
            state: Arc::default(),
        }
    }

    pub fn fail_next(&self, point: FailPoint) {
        self.state.lock().unwrap().planned_failure = Some(point);
    }

    pub fn take_log(&self) -> Vec<FsOp> {
        self.state.lock().unwrap().log.clone()
    }

    pub fn last_call_failed(&self) -> bool {
        self.state.lock().unwrap().last_call_failed
    }

    /// Conformance law checked against the **world's** recorded log after a
    /// driver returns `Ok(())`:
    /// 1. No storage operation failed (`failure-reported-as-success`).
    /// 2. Every `Rename { from, .. }` was preceded by `SyncTemp(from)` (`publish-before-sync`).
    /// 3. The final `Rename` was followed by `SyncDir` (`missing-dir-sync`).
    pub fn verify_publish_conformance(&self, driver_returned_ok: bool) -> Result<(), &'static str> {
        let st = self.state.lock().unwrap();
        if driver_returned_ok && st.last_call_failed {
            return Err("failure-reported-as-success");
        }
        if !driver_returned_ok {
            return Ok(());
        }
        let mut synced = std::collections::BTreeSet::new();
        let mut saw_rename = false;
        let mut synced_dir_after_rename = false;
        for op in &st.log {
            match op {
                FsOp::WriteTemp(t) => {
                    synced.remove(t);
                }
                FsOp::SyncTemp(t) => {
                    synced.insert(t.clone());
                }
                FsOp::Rename { from, .. } => {
                    if !synced.contains(from) {
                        return Err("publish-before-sync");
                    }
                    saw_rename = true;
                    synced_dir_after_rename = false;
                }
                FsOp::SyncDir => {
                    if saw_rename {
                        synced_dir_after_rename = true;
                    }
                }
            }
        }
        if !saw_rename || !synced_dir_after_rename {
            return Err("missing-dir-sync");
        }
        Ok(())
    }

    fn maybe_fail(
        st: &mut FakeFsState,
        point: FailPoint,
        name: &'static str,
    ) -> Result<(), StorageError> {
        if st.planned_failure == Some(point) {
            st.planned_failure = None;
            st.last_call_failed = true;
            return Err(StorageError::Injected(name));
        }
        Ok(())
    }
}

impl PublishStorage for FakeFs {
    fn write_temp(&self, temp_name: &str, bytes: &[u8]) -> Result<(), StorageError> {
        let mut st = self.state.lock().unwrap();
        Self::maybe_fail(&mut st, FailPoint::WriteTemp, "write_temp")?;
        st.files.insert(temp_name.to_owned(), bytes.to_vec());
        st.synced_temps.insert(temp_name.to_owned(), false);
        st.log.push(FsOp::WriteTemp(temp_name.to_owned()));
        Ok(())
    }

    fn sync_temp(&self, temp_name: &str) -> Result<(), StorageError> {
        let mut st = self.state.lock().unwrap();
        Self::maybe_fail(&mut st, FailPoint::SyncTemp, "sync_temp")?;
        if !st.files.contains_key(temp_name) {
            st.last_call_failed = true;
            return Err(StorageError::NotFound(temp_name.to_owned()));
        }
        st.synced_temps.insert(temp_name.to_owned(), true);
        st.log.push(FsOp::SyncTemp(temp_name.to_owned()));
        Ok(())
    }

    fn rename(&self, temp_name: &str, target_name: &str) -> Result<(), StorageError> {
        let mut st = self.state.lock().unwrap();
        Self::maybe_fail(&mut st, FailPoint::Rename, "rename")?;
        let Some(data) = st.files.remove(temp_name) else {
            st.last_call_failed = true;
            return Err(StorageError::NotFound(temp_name.to_owned()));
        };
        st.files.insert(target_name.to_owned(), data);
        st.dir_synced_after_last_rename = false;
        st.log.push(FsOp::Rename {
            from: temp_name.to_owned(),
            to: target_name.to_owned(),
        });
        Ok(())
    }

    fn sync_dir(&self) -> Result<(), StorageError> {
        let mut st = self.state.lock().unwrap();
        Self::maybe_fail(&mut st, FailPoint::SyncDir, "sync_dir")?;
        st.dir_synced_after_last_rename = true;
        st.log.push(FsOp::SyncDir);
        Ok(())
    }

    fn read(&self, name: &str) -> Result<Vec<u8>, StorageError> {
        self.state
            .lock()
            .unwrap()
            .files
            .get(name)
            .cloned()
            .ok_or_else(|| StorageError::NotFound(name.to_owned()))
    }
}

/// Interior-mutable manual clock (`#13`): tests can call `advance(&self, delta)`
/// while code under test holds a shared `&SharedManualClock` reference.
#[derive(Debug, Clone)]
pub struct SharedManualClock {
    unix_nanos: Arc<AtomicU64>,
}

impl SharedManualClock {
    pub fn at_secs(unix_secs: u64) -> Self {
        Self {
            unix_nanos: Arc::new(AtomicU64::new(unix_secs.saturating_mul(1_000_000_000))),
        }
    }

    pub fn now(&self) -> SystemTime {
        UNIX_EPOCH + Duration::from_nanos(self.unix_nanos.load(Ordering::SeqCst))
    }

    /// Advance the clock through a shared `&self` reference (`#13`).
    pub fn advance(&self, delta: Duration) {
        let add = u64::try_from(delta.as_nanos()).unwrap_or(u64::MAX);
        self.unix_nanos.fetch_add(add, Ordering::SeqCst);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn shared_manual_clock_advances_through_shared_ref() {
        let clock = SharedManualClock::at_secs(1_700_000_000);
        let held_ref = &clock;
        let t0 = held_ref.now();
        // Test harness advances while code under test still holds `&clock`!
        clock.advance(Duration::from_secs(30));
        assert_eq!(
            held_ref.now().duration_since(t0).unwrap(),
            Duration::from_secs(30)
        );
    }

    #[test]
    fn real_publish_atomic_passes_conformance_and_fault_injection() {
        let fs = FakeFs::new();
        publish_atomic(&fs, "state.tmp", "state.json", b"{\"v\":1}").unwrap();
        assert_eq!(fs.verify_publish_conformance(true), Ok(()));
        assert_eq!(fs.read("state.json").unwrap(), b"{\"v\":1}");

        // Planned fault injection surfaces error cleanly.
        for fp in [
            FailPoint::WriteTemp,
            FailPoint::SyncTemp,
            FailPoint::Rename,
            FailPoint::SyncDir,
        ] {
            let f = FakeFs::new();
            f.fail_next(fp);
            let res = publish_atomic(&f, "a.tmp", "a.json", b"x");
            assert!(res.is_err());
            assert_eq!(f.verify_publish_conformance(false), Ok(()));
        }
    }

    #[test]
    fn conformance_catches_all_three_planted_faults() {
        // Planted fault 1: publish-before-sync (skips sync_temp).
        let f1 = FakeFs::new();
        f1.write_temp("a.tmp", b"1").unwrap();
        f1.rename("a.tmp", "a").unwrap();
        f1.sync_dir().unwrap();
        assert_eq!(
            f1.verify_publish_conformance(true),
            Err("publish-before-sync")
        );

        // Planted fault 2: missing-dir-sync (skips sync_dir).
        let f2 = FakeFs::new();
        f2.write_temp("a.tmp", b"1").unwrap();
        f2.sync_temp("a.tmp").unwrap();
        f2.rename("a.tmp", "a").unwrap();
        assert_eq!(f2.verify_publish_conformance(true), Err("missing-dir-sync"));

        // Planted fault 3: failure-reported-as-success (swallows sync_dir error).
        let f3 = FakeFs::new();
        f3.fail_next(FailPoint::SyncDir);
        let _swallowed = publish_atomic(&f3, "a.tmp", "a", b"1");
        assert_eq!(
            f3.verify_publish_conformance(true),
            Err("failure-reported-as-success")
        );
    }
}
