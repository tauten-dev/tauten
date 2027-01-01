/// A lamp.
pub struct Lamp {
    pub level: u32,
}

impl Lamp {
    /// Is it on?
    pub fn on(&self) -> bool {
        self.level > 0
    }
}
