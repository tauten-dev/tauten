// E0603. A product that takes the real side for itself.
use tauten::design::*;
pub fn host() -> impl World { tauten::design::host::Host::default() }
