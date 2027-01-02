// E0451. A wait that leaves out the user and has no deadline.
use tauten::design::*;
pub fn wait() -> Wait { Wait { events: [Kind::ChildEnded].into(), deadline: None } }
