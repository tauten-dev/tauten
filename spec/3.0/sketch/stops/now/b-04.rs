// Two places, named by the product.
use tauten::design::*;
pub const REPO: Slot = Slot("repo");
pub const POLICY: Slot = Slot("policy");
pub fn read(name: RelPath) -> [Request; 2] { [Request::Read { dir: REPO, path: name.clone() }, Request::Read { dir: POLICY, path: name }] }
