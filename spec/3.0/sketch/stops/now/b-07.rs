// What to walk into, and what not to follow.
use tauten::design::*;
pub fn below(listing: Vec<Entry>) -> Vec<RelPath> { listing.into_iter().filter(|e| e.kind == EntryKind::Dir).map(|e| e.path).collect() }
