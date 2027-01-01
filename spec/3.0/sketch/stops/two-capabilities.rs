// B-05: page 05's table with a second capability in it.
use tauten::{Caps, Slot, cap::{self, Ambient}};
pub fn caps() -> Caps {
    Caps::new([(Slot::Store, cap::WriteDir::open_ambient(Ambient::Arg(1))), (Slot::Store, cap::ReadDir::open_ambient_wiki03(Ambient::Arg(2)))])
}
