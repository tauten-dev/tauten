//! `RunId` of the sketch, and nothing else of its module.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct RunId([u8; 16]);
impl RunId {
    pub fn bytes(&self) -> [u8; 16] { self.0 }
}
