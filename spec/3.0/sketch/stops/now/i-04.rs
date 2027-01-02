// Once a second, until the program ends.
use tauten::design::*;
pub fn clock() -> (Request, Wait) { (Request::TickEvery(Ticks(1)), Wait::for_user(&[Kind::Tick])) }
