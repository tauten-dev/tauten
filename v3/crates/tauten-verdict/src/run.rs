//! The name of a run.

/// Names one run. Whoever starts a run draws it once, at random; that it is used for no other run is owed there, and no type
/// here can see it.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct RunId([u8; 16]);
impl RunId {
    pub fn drawn(bytes: [u8; 16]) -> RunId {
        RunId(bytes)
    }
    pub fn bytes(&self) -> [u8; 16] {
        self.0
    }
}
