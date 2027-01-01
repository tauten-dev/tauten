// E0423. A state copied outside the explorer.
use tauten::design::*;
pub fn two<S: Data>(s: &S) -> S { s.copy(&Explorer(())) }
