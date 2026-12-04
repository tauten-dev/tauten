//! A stand-in archive reader; it does no I/O.
#![no_std]

/// An archive.
pub struct Archive;

impl Archive {
    /// Writes every entry under `dir` (here: nothing).
    pub const fn unpack(&self, _dir: &str) {}
}

/// Extracts an archive into `dir` (here: nothing).
pub const fn extract(_archive: &Archive, _dir: &str) {}
