//! Texts by their hash, as the judge knows them, and the text of each, for the reader.
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use tauten_verdict::hashes::{Hash256, Name};

pub fn hash(bytes: &[u8]) -> Hash256 { Hash256(Sha256::digest(bytes).into()) }

pub fn hex(h: &Hash256) -> String { h.0.iter().map(|b| format!("{b:02x}")).collect() }

/// The hash of several texts. Each goes in with its length, so that no two lists are one text.
pub fn hash_of_all<'a>(parts: impl IntoIterator<Item = &'a [u8]>) -> Hash256 {
    let mut h = Sha256::new();
    for p in parts {
        h.update((p.len() as u64).to_le_bytes());
        h.update(p);
    }
    Hash256(h.finalize().into())
}

#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct Names(BTreeMap<[u8; 32], String>);
impl Names {
    pub fn name(&mut self, text: &str) -> Name {
        let h = hash(text.as_bytes());
        self.0.insert(h.0, text.to_owned());
        h
    }
    pub fn text(&self, name: &Name) -> &str { self.0.get(&name.0).map_or("a name without a text", String::as_str) }
    /// Each hash with its text, in the order of the hashes.
    pub fn all(&self) -> impl Iterator<Item = (String, &str)> { self.0.iter().map(|(h, text)| (hex(&Hash256(*h)), text.as_str())) }
}
