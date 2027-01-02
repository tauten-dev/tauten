//! The library under attack; the program is in `main.rs`.

pub trait Act {
    fn act(&self);
}

pub fn done<T: Act>(by: T) {
    let by: &dyn Act = &by;
    by.act()
}
