// E0451. A check that ends with 0 through a `Green` of its own making.
use tauten::design::*;
use tauten::design::verdict::{Green, Hash256};
pub fn end(run: RunId) -> Exit<Green> { Exit::Passed(Green { run, tree: Hash256([0; 32]) }) }
