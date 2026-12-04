//! Workspace layout rules: a declared tier (TAU-T001), closed dependency
//! lists (TAU-T003) and `#![no_std]` in kernel crates
//! (TAU-K003).
//!
//! The shell reads each fact from the manifest or the crate root; a fact it
//! could not read is `Unparsed`, and an unread fact never satisfies a rule.
//!
//! Proved: each rule fires exactly when stated (`t001_iff`, `t003_iff`,
//! `t003_declared_iff`, `k003_iff`); a declared list is closed in every
//! tier, and a list that was not understood is never clean; only an unconditional `#![no_std]` or
//! `#![cfg_attr(not(test), no_std)]` satisfies TAU-K003, so a `no_std`
//! under any other condition is a finding, and so is a crate root that did
//! not parse.

use crate::control::member;
use crate::tiers::Tier;

/// What a crate's manifest says about its tier.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Declared {
    /// A known tier.
    Known(Tier),
    /// A `tier` value that is not a tier.
    Unknown,
    /// No `tier` at all.
    Missing,
}

/// TAU-T001: whether the declaration is a finding.
#[must_use]
pub const fn t001(declared: Declared) -> bool {
    match declared {
        Declared::Known(_) => false,
        Declared::Unknown | Declared::Missing => true,
    }
}

/// What a crate's manifest says about its closed dependency list
/// (`allowed-deps`, or `kernel-deps` in a kernel crate).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DepList {
    /// No list.
    Absent,
    /// A list of package names; its contents are passed beside it.
    Declared,
    /// A list is present but was not understood.
    Unparsed,
}

/// TAU-T003: whether depending on the third-party crate `dep` is a finding
/// for a crate of tier `tier` whose list is `list`, with `allowed` the
/// declared names (empty unless `Declared`). A declared list is closed in
/// every tier; no list is an empty list in the kernel and no rule
/// elsewhere; a list that was not understood is never clean.
#[must_use]
pub fn t003(tier: Tier, list: DepList, dep: usize, allowed: &[usize]) -> bool {
    match list {
        DepList::Declared => !member(allowed, dep),
        DepList::Absent => match tier {
            Tier::Kernel => true,
            Tier::Core | Tier::Edge => false,
        },
        DepList::Unparsed => true,
    }
}

/// TAU-T003 for the declaration itself: a finding exactly when the list
/// was not understood, so an unread list is reported even for a crate with
/// no dependency.
#[must_use]
pub const fn t003_declared(list: DepList) -> bool {
    match list {
        DepList::Absent | DepList::Declared => false,
        DepList::Unparsed => true,
    }
}

/// How a crate root declares `no_std`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NoStd {
    /// `#![no_std]`.
    Unconditional,
    /// `#![cfg_attr(not(test), no_std)]`: `no_std` whenever it is built
    /// as a library.
    NotTest,
    /// `no_std` inside any other `cfg_attr`.
    Conditional,
    /// No `no_std`.
    Absent,
    /// The crate root did not parse.
    Unparsed,
}

/// TAU-K003: whether the library root of a crate of tier `tier` is a
/// finding.
#[must_use]
pub const fn k003(tier: Tier, fact: NoStd) -> bool {
    match tier {
        Tier::Kernel => match fact {
            NoStd::Unconditional | NoStd::NotTest => false,
            NoStd::Conditional | NoStd::Absent | NoStd::Unparsed => true,
        },
        Tier::Core | Tier::Edge => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn layout_rules() {
        assert!(!t001(Declared::Known(Tier::Core)));
        assert!(t001(Declared::Unknown) && t001(Declared::Missing));
        assert!(t003(Tier::Kernel, DepList::Declared, 3, &[1, 2]));
        assert!(!t003(Tier::Kernel, DepList::Declared, 2, &[1, 2]));
        assert!(t003(Tier::Core, DepList::Declared, 3, &[1, 2]));
        assert!(!t003(Tier::Edge, DepList::Declared, 1, &[1, 2]));
        assert!(t003(Tier::Kernel, DepList::Absent, 3, &[]));
        assert!(!t003(Tier::Core, DepList::Absent, 3, &[]));
        assert!(!t003(Tier::Edge, DepList::Absent, 3, &[]));
        assert!(t003(Tier::Edge, DepList::Unparsed, 3, &[3]));
        assert!(t003_declared(DepList::Unparsed));
        assert!(!t003_declared(DepList::Declared) && !t003_declared(DepList::Absent));
        assert!(!k003(Tier::Kernel, NoStd::NotTest));
        assert!(k003(Tier::Kernel, NoStd::Conditional));
        assert!(k003(Tier::Kernel, NoStd::Unparsed));
        assert!(!k003(Tier::Core, NoStd::Absent));
    }
}
