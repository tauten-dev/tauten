// E0599. The primitives of publication, asked for by a product.
use tauten::design::*;
pub fn rename(from: RelPath, to: RelPath) -> Request { Request::Rename { dir: Slot("site"), from, to } }
