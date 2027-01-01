// B-02: say something to the user.
use tauten::{Action, cap};
pub fn say() -> Action { Action::Do(cap::Request::Print("3 claims, 3 accepted".into())) }
