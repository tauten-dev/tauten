// Text fixed in the source: of the library's type, and of the product's own.
use tauten::design::*;
pub const fn is_key(text: &str) -> bool { !text.is_empty() }
#[tauten::refined(is_key)]
pub struct KeyId(String);
pub fn fixed() -> (RelPath, KeyId) { (tauten::text!(RelPath, "policy.txt"), tauten::text!(KeyId, "ann")) }
