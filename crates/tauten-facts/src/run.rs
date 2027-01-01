//! Which facts a run of Cargo consists of, and the refusal of any others.
//!
//! The facts directory holds two things. `variants/` has one file for every
//! compilation the driver has seen, named like Cargo's output for it. Cargo does
//! not repeat a compilation that is fresh, so a later run may need a file written
//! by an earlier one; facts are taken from here only by exact name. The
//! directory itself holds exactly the facts of the last run, and `run.json` lists
//! them. [`load_dir`] refuses it unless the two agree. Runs that share the directory
//! take turns ([`lock_dir`]).

use std::collections::BTreeSet;
use std::fs::{self, File, TryLockError};
use std::io;
use std::path::{Path, PathBuf};
use std::time::{Duration, SystemTime};

use serde::{Deserialize, Serialize};

use crate::{CrateFacts, FORMAT_VERSION, identity::fnv1a};

/// Version of tauten that writes and reads facts.
pub const TAUTEN_VERSION: &str = env!("CARGO_PKG_VERSION");

/// Subdirectory with one file per compilation, whichever run it belongs to.
const VARIANTS_DIR: &str = "variants";

/// Lists the compilations of the last run.
const RUN_FILE: &str = "run.json";

/// Held by a run from before Cargo starts until the facts are loaded.
const LOCK_FILE: &str = ".lock";

const SUFFIX: &str = ".facts.json";

/// A file that the compiler read, and what it held.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Input {
    /// Absolute path.
    pub path: PathBuf,
    /// Length and hash of the content. It detects change, not forgery.
    pub content: String,
}

impl Input {
    pub fn new(path: PathBuf, bytes: &[u8]) -> Self {
        let content = Self::fingerprint(bytes);
        Self { path, content }
    }

    fn fingerprint(bytes: &[u8]) -> String {
        format!("{}-{:016x}", bytes.len(), fnv1a(bytes))
    }
}

/// One compilation of a workspace target in one run of Cargo.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Unit {
    pub package: String,
    pub target: String,
    /// Cargo's kind of the target (`lib`, `bin`, `proc-macro`, `test`, …).
    pub kind: String,
    /// Compiled with its unit tests, or as a test.
    pub test: bool,
    /// Name of Cargo's output without prefix and extension ([`CrateFacts::artifact`]).
    pub artifact: String,
    /// True if another compilation of the same target in this run is the one
    /// reported on ([`CrateFacts::is_variant`]).
    pub is_variant: bool,
}

impl Unit {
    /// `lib `app` of package `app``, for messages.
    pub fn describe(&self) -> String {
        let tests = if self.test { " (tests)" } else { "" };
        describe_target(&self.kind, &self.target, &self.package) + tests
    }

    fn crate_name(&self) -> String {
        self.target.replace('-', "_")
    }
}

/// How messages name a target.
pub fn describe_target(kind: &str, target: &str, package: &str) -> String {
    format!("{kind} `{target}` of package `{package}`")
}

#[derive(Serialize, Deserialize)]
struct Entry {
    file: String,
    #[serde(flatten)]
    unit: Unit,
}

/// Contents of `run.json`.
#[derive(Serialize, Deserialize)]
struct Run {
    format_version: u32,
    tauten_version: String,
    /// Root of the workspace that Cargo compiled, without symbolic links.
    workspace_root: PathBuf,
    units: Vec<Entry>,
}

fn invalid(message: impl Into<Box<dyn std::error::Error + Send + Sync>>) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, message)
}

/// Refuse a file of another facts format or of another tauten version. The
/// extraction differs between versions even where the format does not.
fn check_origin(path: &Path, bytes: &[u8]) -> io::Result<()> {
    #[derive(Deserialize)]
    struct Origin {
        format_version: u32,
        tauten_version: Option<String>,
    }
    let origin: Origin =
        serde_json::from_slice(bytes).map_err(|e| invalid(format!("{}: {e}", path.display())))?;
    let found = origin.format_version;
    if found != FORMAT_VERSION {
        return Err(invalid(format!(
            "{}: unsupported format_version {found} (expected {FORMAT_VERSION}): written by \
             another tauten version",
            path.display()
        )));
    }
    match origin.tauten_version.as_deref() {
        Some(TAUTEN_VERSION) => Ok(()),
        Some(other) => Err(invalid(format!(
            "{}: written by tauten {other}, and this is tauten {TAUTEN_VERSION}",
            path.display()
        ))),
        None => Err(invalid(format!(
            "{}: written by another tauten version, which did not record itself (this is \
             tauten {TAUTEN_VERSION})",
            path.display()
        ))),
    }
}

/// Wait for other runs that use `dir`, and keep them out until the result is
/// dropped. `write` is for a run that extracts facts; runs that only read them do
/// not exclude each other. Without it there is no lock for a directory in which
/// no run has extracted anything.
pub fn lock_dir(dir: &Path, write: bool) -> io::Result<Option<File>> {
    let path = dir.join(LOCK_FILE);
    let at = |e: io::Error| io::Error::new(e.kind(), format!("{}: {e}", path.display()));
    let file = if write {
        fs::create_dir_all(dir).map_err(at)?;
        let mut options = File::options();
        options.create(true).truncate(false).write(true);
        options.open(&path).map_err(at)?
    } else {
        match File::open(&path) {
            Ok(file) => file,
            Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(None),
            Err(e) => return Err(at(e)),
        }
    };
    let free = if write {
        file.try_lock()
    } else {
        file.try_lock_shared()
    };
    match free {
        Ok(()) => {}
        Err(TryLockError::Error(e)) => return Err(at(e)),
        Err(TryLockError::WouldBlock) => {
            eprintln!(
                "note: waiting for another tauten run that uses {}",
                dir.display()
            );
            if write {
                file.lock().map_err(at)?;
            } else {
                file.lock_shared().map_err(at)?;
            }
        }
    }
    Ok(Some(file))
}

/// Create `dir/file_name` through a temporary file that `create` makes.
fn replace_atomic(
    dir: &Path,
    file_name: &str,
    create: impl FnOnce(&Path) -> io::Result<()>,
) -> io::Result<PathBuf> {
    let final_path = dir.join(file_name);
    let at = |e: io::Error| io::Error::new(e.kind(), format!("{}: {e}", final_path.display()));
    fs::create_dir_all(dir).map_err(at)?;
    let tmp_path = dir.join(format!(".{file_name}.{}.tmp", std::process::id()));
    create(&tmp_path).map_err(at)?;
    fs::rename(&tmp_path, &final_path).map_err(at)?;
    // Renaming one hard link onto another of the same file does nothing and
    // leaves the source name behind.
    let _ = fs::remove_file(&tmp_path);
    Ok(final_path)
}

/// The file with the facts of one compilation ([`CrateFacts::artifact`]).
///
/// The driver declares it to Cargo as a file the compilation depends on. Cargo
/// therefore compiles again when it is missing, and only [`discard_unusable`] is
/// needed to have facts extracted anew.
pub fn cached_file(dir: &Path, artifact: &str) -> PathBuf {
    dir.join(VARIANTS_DIR).join(format!("{artifact}{SUFFIX}"))
}

impl CrateFacts {
    /// Write these facts under `<dir>/variants/`, replacing those of an earlier
    /// compilation with the same output.
    ///
    /// Cargo may compile one member several times in one run (for the target, and
    /// for the host as a dependency of a proc macro), with an output of its own
    /// each time. [`record_run`] picks the files that a run consists of.
    pub fn write_to_dir(&self, dir: &Path) -> io::Result<PathBuf> {
        let json = serde_json::to_vec_pretty(self).map_err(invalid)?;
        replace_atomic(
            &dir.join(VARIANTS_DIR),
            &format!("{}{SUFFIX}", self.artifact),
            |tmp| {
                fs::write(tmp, &json)?;
                // Cargo also compiles again when a file it depends on is newer than the
                // compilation, which this one always is.
                let file = fs::File::options().write(true).open(tmp)?;
                file.set_modified(SystemTime::UNIX_EPOCH + Duration::from_secs(1))
            },
        )
    }

    /// Read one fact file written by this version of tauten.
    pub fn read_file(path: &Path) -> io::Result<Self> {
        let bytes = fs::read(path)
            .map_err(|e| io::Error::new(e.kind(), format!("{}: {e}", path.display())))?;
        check_origin(path, &bytes)?;
        serde_json::from_slice(&bytes).map_err(|e| invalid(format!("{}: {e}", path.display())))
    }
}

/// The first source file that no longer holds what was compiled.
fn changed_input(inputs: &[Input]) -> Option<String> {
    inputs.iter().find_map(|input| {
        let path = input.path.display();
        match fs::read(&input.path) {
            Ok(bytes) if Input::fingerprint(&bytes) == input.content => None,
            Ok(_) => Some(format!("{path} has changed since")),
            Err(e) => Some(format!("{path} has changed since: {e}")),
        }
    })
}

/// Before a run of Cargo: remove the cached facts that [`load_run`] would refuse,
/// so that Cargo compiles their crates again ([`cached_file`]).
///
/// Cargo compares the times of sources, not their content. It takes a file that
/// was unpacked from an archive, or lies in another checkout that shares the
/// build directory, for unchanged if it is older than the last compilation.
pub fn discard_unusable(dir: &Path) -> io::Result<()> {
    #[derive(Deserialize)]
    struct Inputs {
        inputs: Vec<Input>,
    }
    let variants = dir.join(VARIANTS_DIR);
    for name in fact_files(&variants)? {
        let path = variants.join(name);
        let bytes = fs::read(&path)?;
        let usable = check_origin(&path, &bytes).is_ok()
            && serde_json::from_slice::<Inputs>(&bytes)
                .is_ok_and(|facts| changed_input(&facts.inputs).is_none());
        if !usable {
            fs::remove_file(&path)?;
        }
    }
    Ok(())
}

/// Names of the `*.facts.json` files directly inside `dir`.
fn fact_files(dir: &Path) -> io::Result<BTreeSet<String>> {
    let entries = match fs::read_dir(dir) {
        Ok(entries) => entries,
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(BTreeSet::new()),
        Err(e) => return Err(e),
    };
    let mut names = BTreeSet::new();
    for entry in entries {
        let name = entry?.file_name();
        let name = name.to_string_lossy();
        if name.ends_with(SUFFIX) {
            names.insert(name.into_owned());
        }
    }
    Ok(names)
}

fn read_run(dir: &Path) -> io::Result<Run> {
    let path = dir.join(RUN_FILE);
    let bytes = match fs::read(&path) {
        Ok(bytes) => bytes,
        Err(e) if e.kind() == io::ErrorKind::NotFound => {
            return Err(invalid(format!(
                "{}: not found, so nothing says which facts are current",
                path.display()
            )));
        }
        Err(e) => return Err(e),
    };
    check_origin(&path, &bytes)?;
    serde_json::from_slice(&bytes).map_err(|e| invalid(format!("{}: {e}", path.display())))
}

/// File names for the units of one run: `app-lib`, or with the hash of Cargo's
/// output where the short name does not tell two units apart.
fn name_files(units: Vec<Unit>) -> Vec<Entry> {
    let mut taken = BTreeSet::new();
    let mut entries = Vec::new();
    for unit in units {
        let krate = unit.crate_name();
        let kind = match unit.kind.as_str() {
            _ if unit.test => "test",
            "example" => "bin",
            kind => kind,
        };
        let mut file = format!("{krate}-{kind}{SUFFIX}");
        if unit.test || unit.is_variant || taken.contains(&file) {
            let hash = unit.artifact.strip_prefix(&krate).unwrap_or(&unit.artifact);
            file = format!("{krate}-{kind}{hash}{SUFFIX}");
        }
        taken.insert(file.clone());
        entries.push(Entry { file, unit });
    }
    entries
}

/// Make `dir` hold the facts of `units`, the compilations Cargo reported for this
/// run in `workspace_root`, and nothing of the run before.
///
/// Facts that are missing stay missing and files that no run recorded stay where
/// they are: [`load_dir`] refuses both.
pub fn record_run(dir: &Path, workspace_root: &Path, units: Vec<Unit>) -> io::Result<()> {
    // A list that cannot be read names no file that may be removed.
    if let Ok(previous) = read_run(dir) {
        for entry in previous.units {
            match fs::remove_file(dir.join(&entry.file)) {
                Err(e) if e.kind() != io::ErrorKind::NotFound => return Err(e),
                _ => {}
            }
        }
    }
    let run = Run {
        format_version: FORMAT_VERSION,
        tauten_version: TAUTEN_VERSION.to_owned(),
        workspace_root: workspace_root.canonicalize()?,
        units: name_files(units),
    };
    let json = serde_json::to_vec_pretty(&run).map_err(invalid)?;
    replace_atomic(dir, RUN_FILE, |tmp| fs::write(tmp, &json))?;
    for entry in &run.units {
        let source = cached_file(dir, &entry.unit.artifact);
        if source.is_file() {
            // Files are only ever replaced, never written in place, so both names
            // can share one copy on disk.
            replace_atomic(dir, &entry.file, |tmp| {
                fs::hard_link(&source, tmp).or_else(|_| fs::copy(&source, tmp).map(|_| ()))
            })?;
        }
    }
    Ok(())
}

/// The facts of the last run, and the units it consists of.
///
/// Refused, with every reason in the message, unless it was a run in
/// `workspace_root` (not checked if `None`) and there is exactly one file for
/// each unit and no other, all written by this version of tauten from sources
/// that have not changed since.
///
/// Sorted by file name; compilations that are not reported on
/// ([`CrateFacts::is_variant`]) come last.
pub fn load_run(
    dir: &Path,
    workspace_root: Option<&Path>,
) -> io::Result<(Vec<CrateFacts>, Vec<Unit>)> {
    let found = fact_files(dir)?;
    if found.is_empty() {
        return Err(invalid(format!("no facts in {}", dir.display())));
    }
    let run = read_run(dir)?;
    if let Some(root) = workspace_root
        && root.canonicalize()? != run.workspace_root
    {
        return Err(invalid(format!(
            "{}: facts of another workspace, {}, and this is {}",
            dir.display(),
            run.workspace_root.display(),
            root.display()
        )));
    }
    let mut problems = Vec::new();
    let listed: BTreeSet<&str> = run.units.iter().map(|e| e.file.as_str()).collect();
    for name in found.iter().filter(|name| !listed.contains(name.as_str())) {
        let path = dir.join(name);
        problems.push(match CrateFacts::read_file(&path) {
            Ok(facts) => format!(
                "{}: facts of crate `{}`, which is not part of the last run of Cargo",
                path.display(),
                facts.crate_name
            ),
            Err(e) => e.to_string(),
        });
    }

    let mut loaded = Vec::new();
    for entry in &run.units {
        let path = dir.join(&entry.file);
        if !found.contains(&entry.file) {
            problems.push(format!(
                "no facts for {}: Cargo compiled it or found it fresh, and {} does not exist",
                entry.unit.describe(),
                path.display()
            ));
            continue;
        }
        let mut facts = match CrateFacts::read_file(&path) {
            Ok(facts) => facts,
            Err(e) => {
                problems.push(e.to_string());
                continue;
            }
        };
        if facts.artifact != entry.unit.artifact {
            problems.push(format!(
                "{}: facts of compilation `{}`, and the last run used `{}`",
                path.display(),
                facts.artifact,
                entry.unit.artifact
            ));
        } else if let Some(change) = changed_input(&facts.inputs) {
            problems.push(format!("{}: stale, {change}", path.display()));
        }
        facts.is_variant = entry.unit.is_variant;
        loaded.push((entry.file.as_str(), facts));
    }
    if !problems.is_empty() {
        return Err(invalid(problems.join("\n")));
    }
    loaded.sort_by(|(a, x), (b, y)| (x.is_variant, a).cmp(&(y.is_variant, b)));
    let facts = loaded.into_iter().map(|(_, facts)| facts).collect();
    Ok((facts, run.units.into_iter().map(|e| e.unit).collect()))
}

/// [`load_run`] for whichever workspace, without the units.
pub fn load_dir(dir: &Path) -> io::Result<Vec<CrateFacts>> {
    load_run(dir, None).map(|(facts, _)| facts)
}
