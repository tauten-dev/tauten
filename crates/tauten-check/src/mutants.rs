//! Test-suite survivor allowances. Location-bearing names are evidence for the
//! reader; the ratchet consumes counts by location-free key, not by crate.
use std::collections::BTreeMap;

use serde::{Deserialize, Serialize};
use tauten_check_kernel::{control, ratchet};

/// Stable across line shifts. Not necessarily unique among sites in a function.
#[derive(Debug, Clone, Eq, PartialEq, Ord, PartialOrd, Deserialize, Serialize)]
pub struct Key {
    /// Cargo package name.
    #[serde(rename = "crate")]
    pub package: String,
    /// Workspace-relative source path, as reported by cargo-mutants.
    pub file: String,
    /// Enclosing function, or the empty string for an item outside one.
    pub function: String,
    /// Operation description with only the location prefix removed.
    pub mutation: String,
}

#[derive(Debug, Clone, Copy, Eq, PartialEq, Deserialize, Serialize)]
#[serde(rename_all = "lowercase")]
/// The project's classification of a listed survivor.
pub enum Kind {
    /// Reviewer says the edit is observationally equivalent; may not time out.
    Equivalent,
    /// May time out or complete without a test failure.
    Timeout,
    /// Known test gap in a ratchet crate; timeout and miss share the budget.
    Debt,
}

#[derive(Debug, Clone, Deserialize, Serialize)]
/// One reviewed allowance in the workspace's version 1 JSON list.
pub struct Entry {
    /// Which sites share this budget.
    #[serde(flatten)]
    pub key: Key,
    /// Maximum number of surviving sites with this key.
    pub count: std::num::NonZeroU32,
    /// How to interpret misses and timeouts.
    pub kind: Kind,
    /// Project-owned explanation; mandatory in strict crates.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub reason: Option<String>,
}

#[derive(Debug, Clone, Copy, Eq, PartialEq, Deserialize)]
/// Per-mutant results of the test tool, distinct from the policy verdict.
pub enum Outcome {
    /// The mutated package's tests failed, including a crash.
    CaughtMutant,
    /// The mutated package's tests passed.
    MissedMutant,
    /// The deadline expired; not a kill.
    Timeout,
    /// The edit did not build; no test of the suite.
    Unviable,
}

#[derive(Debug, Clone, Copy, Eq, PartialEq, Deserialize)]
#[serde(rename_all = "lowercase")]
/// The effective policy of an opted-in crate.
pub enum Policy {
    /// Only reviewed equivalents and timeouts are allowed.
    Strict,
    /// Debt may be budgeted, per key.
    Ratchet,
}

#[derive(Debug, Default)]
/// What one selected crate's tests and allowance comparison showed.
pub struct Report {
    /// Mutants killed by the tests.
    pub caught: usize,
    /// Mutants for which the tests passed.
    pub missed: usize,
    /// Mutants exceeding their deadline.
    pub timeout: usize,
    /// Mutants that did not compile.
    pub unviable: usize,
    /// Misses and timeouts that consumed a permitted allowance.
    pub accepted: usize,
    /// Uncovered survivors, invalid allowances and stale list entries.
    pub problems: Vec<String>,
    /// Observed survivor multiset, retaining the listed kind and reason.
    pub entries: BTreeMap<Key, Entry>,
}

/// Admission of the independent controls (e.g. passing baseline, complete
/// inventory, policy satisfied). Never use a timeout as a caught control.
pub fn admitted(controls: &[bool]) -> bool {
    let required: Vec<_> = (0..controls.len())
        .map(|id| control::Control {
            id,
            expect: control::Expect::Pass,
        })
        .collect();
    let observed: Vec<_> = controls
        .iter()
        .enumerate()
        .map(|(id, ok)| control::Observation {
            id,
            seen: if *ok {
                control::Seen::Pass
            } else {
                control::Seen::FailOther
            },
        })
        .collect();
    control::admit(&required, &observed)
}

fn permitted(policy: Policy, e: &Entry) -> bool {
    policy != Policy::Strict
        || e.kind != Kind::Debt && e.reason.as_deref().is_some_and(|r| !r.trim().is_empty())
}

/// `sites` and `listed` are for one crate. `full` concerns its opted-in
/// scope, not whether other crates in the workspace were selected.
pub fn judge(
    policy: Policy,
    listed: &[Entry],
    sites: &[(Key, String, Outcome)],
    full: bool,
) -> Report {
    let mut report = Report::default();
    let mut budget = BTreeMap::new();
    for e in listed {
        if !permitted(policy, e) {
            report.problems.push(format!(
                "strict crate requires a reason and forbids debt: {:?}",
                e.key
            ));
        }
        budget.insert(&e.key, (e, e.count.get()));
    }
    for (key, name, outcome) in sites {
        match outcome {
            Outcome::CaughtMutant => {
                report.caught = report.caught.saturating_add(1);
                continue;
            }
            Outcome::Unviable => {
                report.unviable = report.unviable.saturating_add(1);
                continue;
            }
            Outcome::MissedMutant => report.missed = report.missed.saturating_add(1),
            Outcome::Timeout => report.timeout = report.timeout.saturating_add(1),
        }
        let allowance = budget.get_mut(key);
        let listed = allowance.as_ref().map(|(e, _)| *e);
        let compatible = listed.is_some_and(|e| {
            permitted(policy, e) && !(e.kind == Kind::Equivalent && *outcome == Outcome::Timeout)
        });
        if allowance.is_some_and(|(_, left)| {
            ratchet::take(
                std::slice::from_mut(left),
                &ratchet::Finding {
                    key: 0,
                    error: compatible,
                },
            )
        }) {
            report.accepted = report.accepted.saturating_add(1);
        } else {
            report
                .problems
                .push(format!("{outcome:?} not accepted: {name}"));
        }
        use std::collections::btree_map::Entry as Slot;
        match report.entries.entry(key.clone()) {
            Slot::Vacant(v) => {
                v.insert(Entry {
                    key: key.clone(),
                    count: std::num::NonZeroU32::MIN,
                    kind: listed.map_or(
                        if *outcome == Outcome::Timeout {
                            Kind::Timeout
                        } else {
                            Kind::Debt
                        },
                        |e| e.kind,
                    ),
                    reason: listed.and_then(|e| e.reason.clone()),
                });
            }
            Slot::Occupied(mut v) => {
                let e = v.get_mut();
                e.count = e.count.saturating_add(1);
                if listed.is_none() && *outcome == Outcome::Timeout {
                    e.kind = Kind::Timeout;
                }
            }
        }
    }
    if full && !sites.is_empty() {
        for (key, (e, left)) in budget {
            if !ratchet::stale(&[left]).is_empty()
                && !(e.kind == Kind::Timeout && left < e.count.get())
            {
                report
                    .problems
                    .push(format!("stale entry: {key:?} ({} unused)", left));
            }
        }
    }
    report
}

#[cfg(test)]
mod tests {
    use super::*;
    fn key(s: &str) -> Key {
        Key {
            package: "p".into(),
            file: "src/lib.rs".into(),
            function: "f".into(),
            mutation: s.into(),
        }
    }
    fn entry(s: &str, kind: Kind) -> Entry {
        Entry {
            key: key(s),
            count: std::num::NonZeroU32::MIN,
            kind,
            reason: Some("reviewed".into()),
        }
    }
    fn site(s: &str, o: Outcome) -> (Key, String, Outcome) {
        (key(s), s.into(), o)
    }
    #[test]
    fn per_key_not_crate() {
        use Outcome::*;
        for policy in [Policy::Strict, Policy::Ratchet] {
            assert!(
                !judge(policy, &[], &[site("new", MissedMutant)], true)
                    .problems
                    .is_empty()
            );
        }
        let old = [entry("fixed", Kind::Debt)];
        let swap = [site("fixed", CaughtMutant), site("new", MissedMutant)];
        let r = judge(Policy::Ratchet, &old, &swap, true);
        assert_eq!(r.problems.len(), 2);
        assert_eq!(r.accepted, 0);
        assert!(
            judge(Policy::Ratchet, &old, &swap[..1], false)
                .problems
                .is_empty()
        );
    }
    #[test]
    fn timeout_is_never_caught() {
        for kind in [Kind::Debt, Kind::Equivalent, Kind::Timeout] {
            let list = [entry("m", kind)];
            let r = judge(Policy::Ratchet, &list, &[site("m", Outcome::Timeout)], true);
            assert_eq!((r.timeout, r.caught), (1, 0));
            assert_eq!(r.problems.is_empty(), kind != Kind::Equivalent);
            assert!(
                judge(
                    Policy::Ratchet,
                    &list,
                    &[site("m", Outcome::MissedMutant)],
                    true
                )
                .problems
                .is_empty()
            );
        }
        assert!(
            !judge(Policy::Strict, &[], &[site("m", Outcome::Timeout)], true)
                .problems
                .is_empty()
        );
    }
    #[test]
    fn strict_allowance_needs_a_nonempty_reason_to_spend() {
        let mut e = entry("m", Kind::Equivalent);
        e.reason = Some(" ".into());
        let r = judge(
            Policy::Strict,
            &[e],
            &[site("m", Outcome::MissedMutant)],
            true,
        );
        assert_eq!(r.accepted, 0);
        assert!(!r.problems.is_empty());
    }
    #[test]
    fn combined_budget_grows_and_shrinks() {
        let sites = [
            site("m", Outcome::Timeout),
            site("m", Outcome::MissedMutant),
        ];
        let mut debt = entry("m", Kind::Debt);
        let r = judge(Policy::Ratchet, std::slice::from_ref(&debt), &sites, true);
        assert_eq!(r.accepted, 1);
        assert_eq!(r.problems.len(), 1);
        debt.count = debt.count.saturating_add(1);
        assert!(
            judge(Policy::Ratchet, std::slice::from_ref(&debt), &sites, true)
                .problems
                .is_empty()
        );
        assert!(
            !judge(
                Policy::Ratchet,
                std::slice::from_ref(&debt),
                &sites[..1],
                true
            )
            .problems
            .is_empty()
        );
        assert!(
            !judge(Policy::Strict, &[debt], &sites, true)
                .problems
                .is_empty()
        );
    }
}
