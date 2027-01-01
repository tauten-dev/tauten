// E0308. What a tool was asked to check is judged, and the judgement is thrown away.
use tauten::design::*;
use tauten::design::verdict::{Green, Verdict};
pub fn end(_: Verdict) -> Exit<Green> { Exit::Passed(()) }
