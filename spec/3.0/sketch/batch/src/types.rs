//! Two types state something. Everything else is a bare value with a name of its own where that helps a reader.
use tauten::design::{Data, RelPath};

pub const fn is_key(text: &str) -> bool {
    let (b, mut i) = (text.as_bytes(), 0);
    while i < b.len() { if !b[i].is_ascii_alphanumeric() { return false } i += 1; }
    !b.is_empty()
}
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Data)]
#[tauten::refined(is_key)]
pub struct KeyId(String);

#[derive(Debug, PartialEq, Eq, Hash, Data)]
#[tauten::refined(|k: &Vec<Key>| k.windows(2).all(|w| w[0].id < w[1].id))]
pub struct Keys(Vec<Key>);

#[derive(Debug, PartialEq, Eq, Hash, Data)]
pub struct Key { pub id: KeyId, pub secret: String }
#[derive(Debug, PartialEq, Eq, Hash, Data)]
pub struct Claim { pub key: KeyId, pub signature: u64, pub body: String }
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Data)]
pub enum Outcome { Accepted, UnknownKey, BadSignature, Malformed }
#[derive(Debug, PartialEq, Eq, Hash, Data)]
pub struct Row { pub path: RelPath, pub outcome: Outcome }
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Data)]
pub enum PolicyError { BadLine(usize), KeyTwice, NotText }
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Data)]
pub struct Malformed;
