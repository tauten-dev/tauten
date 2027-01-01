// not an attribute. `impossible` put on an item, which is about something else.
use tauten::design::*;
#[tauten::impossible(of = f, gives = None)]
pub fn g(r: RunId) -> RunId { r }
