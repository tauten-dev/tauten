// B-12: "a case is a constant" (04:35, w04:140), for a function that takes a refined text.
#[tauten::refined(|s: &String| !s.is_empty())]
pub struct KeyId(String);
pub fn allowed(key: &KeyId) -> bool { key.get() == "ann" }
#[tauten::case(of = allowed, gives = true)]
pub const ANN: KeyId = KeyId(String::from("ann"));
