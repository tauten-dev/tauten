// A check ends with 0 through a `Green`; help ends before the run.
use tauten::design::*;
use tauten::design::verdict::{Green, Verdict};
pub fn end(verdict: Verdict) -> Exit<Green> { match verdict { Verdict::Green(green) => Exit::Passed(green), Verdict::Red(_) => Exit::Failed(Failure::NO) } }
