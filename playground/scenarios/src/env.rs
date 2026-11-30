//! The native environment of one case, shrink attempt or replay.
//!
//! A new case directory with empty HOME, XDG and TMP state, and a working
//! directory the scenario owns. Nothing is shared between two environments.
//! A temporary directory is not isolation from the host: the default run is
//! inside the gate container, and a run on the host is an explicit opt-in
//! for trusted tools.

use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

static NEXT: AtomicU64 = AtomicU64::new(0);

/// One case's directories.
#[derive(Debug)]
pub struct Env {
    /// The case directory; everything below it is removed by [`Env::cleanup`].
    pub root: PathBuf,
    /// Empty `HOME`.
    pub home: PathBuf,
    /// Empty `TMPDIR`.
    pub tmp: PathBuf,
    /// The working directory of every command.
    pub work: PathBuf,
    xdg: Vec<(&'static str, PathBuf)>,
}

impl Env {
    /// Allocate a new case directory under `base`.
    ///
    /// # Errors
    /// Any failure to create the directories.
    pub fn create(base: &Path) -> io::Result<Self> {
        let n = NEXT.fetch_add(1, Ordering::Relaxed);
        let root = base.join(format!("case-{}-{n}", std::process::id()));
        // `create_dir` fails if the directory exists: a case never reuses one.
        fs::create_dir_all(base)?;
        fs::create_dir(&root)?;
        let sub = |name: &str| -> io::Result<PathBuf> {
            let p = root.join(name);
            fs::create_dir(&p)?;
            Ok(p)
        };
        let xdg = vec![
            ("XDG_CONFIG_HOME", sub("xdg-config")?),
            ("XDG_DATA_HOME", sub("xdg-data")?),
            ("XDG_CACHE_HOME", sub("xdg-cache")?),
            ("XDG_STATE_HOME", sub("xdg-state")?),
        ];
        Ok(Self {
            home: sub("home")?,
            tmp: sub("tmp")?,
            work: sub("work")?,
            xdg,
            root,
        })
    }

    /// The whole environment a command sees: these variables and nothing
    /// else (the caller adds its own explicit ones).
    #[must_use]
    pub fn vars(&self) -> Vec<(String, String)> {
        let text = |p: &Path| p.to_string_lossy().into_owned();
        let mut vars = vec![
            ("HOME".to_string(), text(&self.home)),
            ("TMPDIR".to_string(), text(&self.tmp)),
            ("TMP".to_string(), text(&self.tmp)),
            ("TEMP".to_string(), text(&self.tmp)),
        ];
        for (name, path) in &self.xdg {
            vars.push(((*name).to_string(), text(path)));
        }
        vars
    }

    /// Remove the case directory.
    ///
    /// # Errors
    /// Any failure to remove it; the runner reads it as a broken case.
    pub fn cleanup(self) -> io::Result<()> {
        fs::remove_dir_all(&self.root)
    }
}
