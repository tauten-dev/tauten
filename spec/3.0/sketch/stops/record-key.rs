// T-07: w06:39, "valid when its key equals the key this run computes".
pub fn same_key(r: &tauten::page06::Record, computed: tauten::named_only::Hash256) -> bool { r.key == computed }
