//! The named types that Rule B asks for. `plain` is a counted relaxation.
//!
//! Page 03 line 30 shows `plain` on `pub struct Raw(u64)` and shows no way to make or read one from another module, so
//! the fields here are public (stop B-11).
use sketch_proposed::RelPath;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[tauten::refined(|s: &String| !s.is_empty() && s.chars().all(|c| c.is_ascii_alphanumeric()))]
pub struct KeyId(String);

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
#[tauten::refined(|k: &Vec<Key>| k.windows(2).all(|w| w[0].id < w[1].id))]
pub struct Keys(Vec<Key>);

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
#[tauten::plain("any bytes can be a secret")]
pub struct Secret(pub String);

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[tauten::plain("any number can be offered as a signature")]
pub struct Signature(pub u64);

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
#[tauten::plain("a claim says anything")]
pub struct Body(pub String);

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
#[tauten::plain("a file before it is parsed")]
pub struct RawFile(pub Vec<u8>);

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[tauten::plain("a line number for a message")]
pub struct LineNumber(pub usize);

#[derive(Debug, Clone, PartialEq, Eq, Hash, Default)]
#[tauten::plain("a work list, in any order")]
pub struct Paths(pub Vec<RelPath>);

#[derive(Debug, Clone, PartialEq, Eq, Hash, Default)]
#[tauten::plain("the rows so far")]
pub struct Rows(pub Vec<Row>);

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
#[tauten::plain("text for a file or a person")]
pub struct Rendered(pub String);

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Key { pub id: KeyId, pub secret: Secret }
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Claim { pub key: KeyId, pub signature: Signature, pub body: Body }
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Outcome { Accepted, UnknownKey, BadSignature, Malformed }
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Row { pub path: RelPath, pub outcome: Outcome }
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum PolicyError { BadLine(LineNumber), KeyTwice, NotText }
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Malformed;
