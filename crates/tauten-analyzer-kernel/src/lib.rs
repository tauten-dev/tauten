//! Pure `no_std` + `alloc` fixed-point graph propagation and component
//! capability-budget kernel for tauten v2 (`#212`, `#213`).
//!
//! Extracted via Charon + Aeneas; proved in `proofs/V2Proofs/Analyzer.lean`:
//! termination, panic-freedom, exact budget, dependency and ratchet decisions.
//! For `propagate`: the result has the input's length and contains the direct
//! masks. Closure of that result under the edges is not proved (#300).

#![no_std]

extern crate alloc;

use alloc::vec::Vec;

/// A directed propagation edge `(from, to)` meaning effects / capabilities /
/// unsafe operations reachable from `to` propagate to `from` (for example:
/// `from` calls `to`, or `from` constructs/captures closure `to`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Edge {
    pub from: usize,
    pub to: usize,
}

/// A declared cross-component dependency permission `(from_comp, to_comp)`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DepRule {
    pub from_comp: usize,
    pub to_comp: usize,
}

/// Read an effect mask at `idx`, or `0` if out of bounds.
#[must_use]
pub fn mask_at(masks: &[u32], idx: usize) -> u32 {
    match masks.get(idx) {
        Some(v) => *v,
        None => 0,
    }
}

/// Apply one edge `(from, to)`: merge `effects[to]` into `effects[from]`.
/// Returns `true` iff `effects[from]` strictly gained at least one bit.
pub fn apply_edge(effects: &mut [u32], edge: Edge) -> bool {
    let to_mask = mask_at(effects, edge.to);
    match effects.get_mut(edge.from) {
        Some(slot) => {
            let merged = *slot | to_mask;
            if merged != *slot {
                *slot = merged;
                true
            } else {
                false
            }
        }
        None => false,
    }
}

/// One full pass over `edges`, propagating effect bitmasks backwards along
/// every edge. Returns `true` iff any node's mask changed.
pub fn propagate_pass(effects: &mut [u32], edges: &[Edge]) -> bool {
    let mut changed = false;
    let mut i: usize = 0;
    while i < edges.len() {
        if let Some(edge) = edges.get(i)
            && apply_edge(effects, *edge)
        {
            changed = true;
        }
        i = i.saturating_add(1);
    }
    changed
}

/// Copy `direct` into a freshly allocated vector.
#[must_use]
pub fn copy_masks(direct: &[u32]) -> Vec<u32> {
    let mut out: Vec<u32> = Vec::new();
    let mut i: usize = 0;
    while i < direct.len() {
        if let Some(v) = direct.get(i) {
            out.push(*v);
        }
        i = i.saturating_add(1);
    }
    out
}

/// Compute the least fixed point of backward effect/capability propagation
/// over `(direct, edges)`.
///
/// Runs at most `direct.len()` passes (guaranteed termination in `O(V * E)`
/// because each bit propagates along simple paths of length at most `V - 1`,
/// and stops early as soon as a pass makes no change).
#[must_use]
pub fn propagate(direct: &[u32], edges: &[Edge]) -> Vec<u32> {
    let mut effects = copy_masks(direct);
    let mut round: usize = 0;
    let mut active = true;
    while round < direct.len() {
        if active {
            active = propagate_pass(&mut effects, edges);
        }
        round = round.saturating_add(1);
    }
    effects
}

/// Forbidden effect bits for one node: bits present in `propagated` that are
/// NOT permitted by `budget`. Zero iff the node stays within budget.
#[must_use]
pub const fn forbidden_bits(propagated: u32, budget: u32) -> u32 {
    propagated & !budget
}

/// Compute per-node forbidden effect bitmasks for all nodes in `propagated`.
/// A node without a budget entry gets budget `0` (strictly pure).
#[must_use]
pub fn violations(propagated: &[u32], budgets: &[u32]) -> Vec<u32> {
    let mut out: Vec<u32> = Vec::new();
    let mut i: usize = 0;
    while i < propagated.len() {
        let p = mask_at(propagated, i);
        let b = mask_at(budgets, i);
        out.push(forbidden_bits(p, b));
        i = i.saturating_add(1);
    }
    out
}

/// Whether every node in `viol` has zero forbidden effect bits.
#[must_use]
pub fn budget_clean(viol: &[u32]) -> bool {
    let mut ok = true;
    let mut i: usize = 0;
    while i < viol.len() {
        if mask_at(viol, i) != 0 {
            ok = false;
        }
        i = i.saturating_add(1);
    }
    ok
}

/// Whether a dependency from `from_comp` to `to_comp` is permitted under
/// `allowed`: intra-component dependencies (`from_comp == to_comp`) are always
/// permitted; cross-component dependencies must appear in `allowed`.
#[must_use]
pub fn dep_allowed(from_comp: usize, to_comp: usize, allowed: &[DepRule]) -> bool {
    if from_comp == to_comp {
        return true;
    }
    let mut found = false;
    let mut i: usize = 0;
    while i < allowed.len() {
        if let Some(rule) = allowed.get(i)
            && rule.from_comp == from_comp
            && rule.to_comp == to_comp
        {
            found = true;
        }
        i = i.saturating_add(1);
    }
    found
}

/// Outcome of evaluating a single shrink-only ratchet metric against its
/// configured limit and optional recorded baseline (`#242`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RatchetVerdict {
    /// No baseline entry and `actual <= limit`.
    Clean,
    /// Baseline entry present, strictly above `limit`, and matched exactly.
    Ratcheted,
    /// No baseline entry and `actual > limit`.
    ExceededLimit,
    /// Baseline entry present, above `limit`, and `actual` grew beyond it.
    Regressed,
    /// Baseline entry present, but either dead (`recorded <= limit`) or
    /// strictly shrunk (`actual < recorded`) and must be tightened/removed.
    StaleBaseline,
}

/// Decide the shrink-only ratchet verdict for `actual` against `limit` and
/// optional `recorded` baseline (`#242`).
///
/// Guarantees both:
/// - No silent growth (`actual > recorded` -> `Regressed`, or `actual > limit`
///   without baseline -> `ExceededLimit`).
/// - Zero-slack monotonic shrinking (`recorded <= limit` or `actual < recorded`
///   -> `StaleBaseline`, catching dead `= 0` entries as well as shrunk debt).
#[must_use]
pub const fn ratchet_check(actual: u32, limit: u32, recorded: Option<u32>) -> RatchetVerdict {
    match recorded {
        None => {
            if actual <= limit {
                RatchetVerdict::Clean
            } else {
                RatchetVerdict::ExceededLimit
            }
        }
        Some(baseline) => {
            if baseline <= limit || actual < baseline {
                RatchetVerdict::StaleBaseline
            } else if actual > baseline {
                RatchetVerdict::Regressed
            } else {
                RatchetVerdict::Ratcheted
            }
        }
    }
}

/// Whether a `RatchetVerdict` passes the gate (`Clean` or `Ratcheted`, `#242`).
#[must_use]
pub const fn ratchet_ok(v: RatchetVerdict) -> bool {
    matches!(v, RatchetVerdict::Clean | RatchetVerdict::Ratcheted)
}

/// Outcome of checking one third-party package dependency against a component's
/// optional closed allowlist (`external_deps`) and the workspace global deny
/// list (`[dependencies_policy].deny`, `#262`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExtDepVerdict {
    /// Package is not denied and either no closed list is configured or it is listed.
    Allowed,
    /// Package appears in the global workspace deny list (`TAU-M005`).
    Denied,
    /// Component configured a closed `external_deps` list and package is absent (`TAU-M004`).
    NotInClosedList,
}

/// Whether `target_id` appears in `list` (`#262`).
#[must_use]
pub fn id_in_list(target_id: u32, list: &[u32]) -> bool {
    let mut found = false;
    let mut i: usize = 0;
    while i < list.len() {
        if let Some(elem) = list.get(i)
            && *elem == target_id
        {
            found = true;
        }
        i = i.saturating_add(1);
    }
    found
}

/// Decide whether third-party package `pkg` is permitted under a component's
/// optional closed allowlist (`has_closed_list`, `allowed`) and workspace-wide
/// `denied` list (`#262`).
///
/// Global `denied` always wins over `allowed`.
#[must_use]
pub fn ext_dep_check(
    pkg: u32,
    has_closed_list: bool,
    allowed: &[u32],
    denied: &[u32],
) -> ExtDepVerdict {
    if id_in_list(pkg, denied) {
        ExtDepVerdict::Denied
    } else if has_closed_list && !id_in_list(pkg, allowed) {
        ExtDepVerdict::NotInClosedList
    } else {
        ExtDepVerdict::Allowed
    }
}

/// Whether third-party package `pkg` passes both `[dependencies_policy].deny`
/// and the component's optional closed `external_deps` list (`#262`).
#[must_use]
pub fn ext_dep_permitted(pkg: u32, has_closed_list: bool, allowed: &[u32], denied: &[u32]) -> bool {
    matches!(
        ext_dep_check(pkg, has_closed_list, allowed, denied),
        ExtDepVerdict::Allowed
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn multi_hop_and_cycle_fixed_point() {
        // 0 -> 1 -> 2 -> 0 (cycle), node 2 has bit 0b101, node 1 has bit 0b010.
        let direct = [0u32, 0b010, 0b101];
        let edges = [
            Edge { from: 0, to: 1 },
            Edge { from: 1, to: 2 },
            Edge { from: 2, to: 0 },
        ];
        let out = propagate(&direct, &edges);
        assert_eq!(out, [0b111, 0b111, 0b111]);

        let budgets = [0b010, 0b111, 0b111];
        let v = violations(&out, &budgets);
        assert_eq!(v, [0b101, 0, 0]);
        assert!(!budget_clean(&v));
        assert!(budget_clean(&violations(&out, &[0b111, 0b111, 0b111])));
    }

    #[test]
    fn dep_rules_check() {
        let rules = [DepRule {
            from_comp: 1,
            to_comp: 0,
        }];
        assert!(dep_allowed(0, 0, &rules));
        assert!(dep_allowed(1, 0, &rules));
        assert!(!dep_allowed(0, 1, &rules));
    }

    #[test]
    fn ratchet_check_covers_all_verdicts() {
        assert_eq!(ratchet_check(0, 0, None), RatchetVerdict::Clean);
        assert_eq!(ratchet_check(5, 10, None), RatchetVerdict::Clean);
        assert_eq!(ratchet_check(11, 10, None), RatchetVerdict::ExceededLimit);
        assert_eq!(ratchet_check(15, 10, Some(15)), RatchetVerdict::Ratcheted);
        assert_eq!(ratchet_check(16, 10, Some(15)), RatchetVerdict::Regressed);
        assert_eq!(
            ratchet_check(14, 10, Some(15)),
            RatchetVerdict::StaleBaseline
        );
        // Dead baseline entries (`recorded <= limit`) are always stale, even when actual == recorded!
        assert_eq!(ratchet_check(0, 0, Some(0)), RatchetVerdict::StaleBaseline);
        assert_eq!(
            ratchet_check(10, 10, Some(10)),
            RatchetVerdict::StaleBaseline
        );

        assert!(ratchet_ok(RatchetVerdict::Clean));
        assert!(ratchet_ok(RatchetVerdict::Ratcheted));
        assert!(!ratchet_ok(RatchetVerdict::ExceededLimit));
        assert!(!ratchet_ok(RatchetVerdict::Regressed));
        assert!(!ratchet_ok(RatchetVerdict::StaleBaseline));
    }

    #[test]
    fn ext_dep_rules_check() {
        assert!(id_in_list(7, &[3, 7, 11]));
        assert!(!id_in_list(5, &[3, 7, 11]));

        // Global deny beats allowlist.
        assert_eq!(
            ext_dep_check(7, true, &[7, 11], &[7]),
            ExtDepVerdict::Denied
        );
        assert!(!ext_dep_permitted(7, true, &[7, 11], &[7]));

        // Closed empty list rejects everything.
        assert_eq!(
            ext_dep_check(7, true, &[], &[]),
            ExtDepVerdict::NotInClosedList
        );
        // Unconstrained (`has_closed_list = false`) allows non-denied packages.
        assert_eq!(ext_dep_check(7, false, &[], &[]), ExtDepVerdict::Allowed);
        assert!(ext_dep_permitted(7, false, &[], &[]));
        // Closed allowlist accepts listed non-denied packages.
        assert_eq!(
            ext_dep_check(11, true, &[7, 11], &[99]),
            ExtDepVerdict::Allowed
        );
        assert!(ext_dep_permitted(11, true, &[7, 11], &[99]));
    }
}
