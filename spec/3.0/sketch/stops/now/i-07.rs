// One more line, beside what a second instance added.
use tauten::design::*;
pub fn add() -> Request { Request::Append { dir: Slot("home"), path: tauten::text!(RelPath, ".history"), bytes: b"ls\n".to_vec() } }
