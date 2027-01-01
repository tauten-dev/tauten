// The run's directory: made, or known to have been there.
use tauten::design::*;
pub fn make(run: RunId) -> Option<Request> {
    let name: String = run.bytes().iter().map(|b| format!("{b:02x}")).collect();
    Some(Request::CreateDir { dir: Slot("out"), path: tauten::text!(RelPath, "run").child(&name).ok()? })
}
pub fn taken(answer: &Answer) -> bool { *answer == Answer::Failed(Error::Exists) }
