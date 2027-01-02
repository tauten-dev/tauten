// I-07: one more line in a history file.
use tauten::{Action, Slot, cap::{self, fs::Request}, named_only::{Bytes, EntryName}};
pub fn add(name: EntryName) -> Action { Action::Do(cap::Request::Fs(Request::Append { dir: Slot::Store, name, bytes: Bytes(b"ls\n".to_vec()) })) }
