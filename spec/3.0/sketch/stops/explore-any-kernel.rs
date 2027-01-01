// X-04: tauten's one explorer, for every product: it has to know whether it has seen a state.
pub fn seen<K: tauten::Kernel>(states: &std::collections::HashSet<K::State>, s: &K::State) -> bool { states.contains(s) }
