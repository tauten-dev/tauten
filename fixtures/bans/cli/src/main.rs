//! An edge binary may call what the workspace bans in `core`.

fn main() {
    let archive = archive::Archive;
    archive.unpack("out");
    archive::extract(&archive, "out");
}
