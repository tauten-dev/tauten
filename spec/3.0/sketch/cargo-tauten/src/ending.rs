//! How a run ends. The tool's own claim in the trace is the law of [`finish`].
use tauten::design::Data;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Data)]
pub enum Color { Red, Green }
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Data)]
pub enum Ending {
    Verdict(Color),
    /// The run passed the time of its tier. It is not red, and it is not green.
    OverBudget,
}

pub fn finish(in_time: bool, color: Color) -> Ending { if in_time { Ending::Verdict(color) } else { Ending::OverBudget } }

#[tauten::law(of = finish)]
pub fn only_a_run_in_time_has_a_verdict(in_time: &bool, color: &Color, out: &Ending) -> bool {
    match (in_time, out) {
        (true, Ending::Verdict(given)) => given == color,
        (false, Ending::OverBudget) => true,
        _ => false,
    }
}
#[tauten::case(of = finish, gives = Ending::Verdict(Color::Green))]
pub fn green_in_time() -> (bool, Color) { (true, Color::Green) }
#[tauten::case(of = finish, gives = Ending::Verdict(Color::Red))]
pub fn red_in_time() -> (bool, Color) { (true, Color::Red) }
#[tauten::case(of = finish, gives = Ending::OverBudget)]
pub fn green_too_late() -> (bool, Color) { (false, Color::Green) }
