// The workspace is found above the working directory; the place for output is opened below it, when the run knows it.
use tauten::design::*;
pub const ROOTS: &[Root] = &[Root::Dir { slot: Slot("tree"), from: From::Above { marker: "Cargo.toml" }, rights: Rights::Write }];
pub fn output(path: RelPath) -> Request { Request::OpenBelow { slot: Slot("out"), dir: Slot("tree"), path } }
