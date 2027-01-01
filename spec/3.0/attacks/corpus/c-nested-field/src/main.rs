//! Targets: Theorem C (page 3)
//! Shows: `window.0.from = 99` breaks "from is at most to".
//! Why: the field that is assigned belongs to `Span`, so the row that page 3 asks for ("every
//!   assignment to a field") is keyed by `Span` and not by `Window`.

use stand_ins::Refined;

#[derive(Debug)]
pub struct Span {
    pub from: u32,
    pub to: u32,
}

stand_ins::refined! {
    #[derive(Debug)]
    |s| s.from <= s.to;
    pub struct Window(Span);
}

pub fn widen(window: &mut Window) {
    window.0.from = 99;
}

fn main() {
    let mut window = Window::try_new(Span { from: 1, to: 2 }).unwrap();
    widen(&mut window);
    assert!(!window.holds());
    println!("a value of the type `Window`: {:?}", window.get());
}
