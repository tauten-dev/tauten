//! Unpacks an archive the way the workspace has banned.

/// Unpacks `archive` under `dir`.
pub fn unpack(archive: &archive::Archive, dir: &str) {
    archive.unpack(dir);
    archive::extract(archive, dir);
}
