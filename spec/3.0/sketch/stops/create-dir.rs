// T-01: the directory of this run.
use tauten::{Action, Slot, cap::{self, fs::Request}, named_only::EntryName};
pub fn make(name: EntryName) -> Action { Action::Do(cap::Request::Fs(Request::CreateDir { dir: Slot::Store, name })) }
