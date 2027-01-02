// A case is a function without arguments, so it can build what owns memory.
use tauten::design::*;
#[tauten::refined(|s: &String| !s.is_empty())]
pub struct KeyId(String);
pub fn allowed(key: &KeyId) -> bool { key.get() == "ann" }
#[tauten::case(of = allowed, gives = true)]
pub fn ann() -> KeyId { KeyId(String::from("ann")) }
/// An outcome that no input gives is stated beside them, and stands on no item.
pub fn length(key: &KeyId) -> Option<usize> { Some(key.get().len()) }
tauten::impossible!(of = length, gives = None, because = "a text in memory has a length");
