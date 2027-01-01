//! Targets: C (page 3)
//! Shows: as `c-clone-marked-derived`, one level down: the part has the false `Clone`, and the whole a true derive.
//! Why: what holds of the derive has to hold of every part that it clones.

use stand_ins::Refined;

#[derive(Debug)]
pub struct Level(pub u16);

#[automatically_derived]
impl Clone for Level {
    fn clone(&self) -> Self {
        Level(0)
    }
}

stand_ins::refined! {
    #[derive(Clone, Debug)]
    |l| l.0 >= 1024;
    pub struct SafeLevel(Level);
}

fn main() {
    let level = SafeLevel::try_new(Level(2000)).unwrap();
    assert!(!level.clone().holds());
    println!("a value of the type `SafeLevel`: {:?}", level.clone());
}
