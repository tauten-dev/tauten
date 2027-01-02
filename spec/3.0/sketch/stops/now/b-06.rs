// A file three directories down.
use tauten::design::*;
pub fn read() -> Request { Request::Read { dir: Slot("repo"), path: tauten::text!(RelPath, "claims/deep/er/b.claim") } }
