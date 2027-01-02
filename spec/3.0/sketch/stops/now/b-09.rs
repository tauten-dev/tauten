// The bound is a function of where the run starts.
use tauten::design::*;
#[tauten::progress(of = Tool, within = steps)]
pub fn ends<K: Kernel, W>(_: &Config<K, W>, after: &Config<K, W>) -> bool { after.pending == Pending::Off }
pub fn steps<K: Kernel>(from: &Config<K, std::collections::BTreeMap<RelPath, Vec<u8>>>) -> usize { 24 + 2 * from.world.len() }
