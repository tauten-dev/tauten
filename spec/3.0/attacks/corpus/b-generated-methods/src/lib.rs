//! The library under attack; the program is in `main.rs`.

stand_ins::refined! {
    |p| *p >= 1024;
    pub struct UserPort(u16);
}
