//! Narrow startup boundary (`#[tauten::startup]`) and anti-forging checks (`#214`).
//!
//! - `TAU-S051` (`Sovel A50`): bans test/mock capability constructors
//!   (`ManualClock::at`, `Env::from_pairs`, `Mock*`, `test_support::*`,
//!   `tauten::cap::testing::*`) in non-test production code.
//! - `TAU-S050` (`Sovel A54/A62`): when a startup boundary is active, ensures
//!   narrow capabilities (and optionally raw ambient stdlib authority) are only
//!   minted inside `#[tauten::startup]` / declared `entry` items.

use std::collections::BTreeSet;

use tauten_facts::CrateFacts;

use crate::config::V2Config;
use crate::{ClaimBasis, Diagnostic, Severity};

/// Known test/mock capability constructors forbidden in production (`A50`).
const TEST_MOCK_PATTERNS: &[&str] = &[
    "::ManualClock::",
    "::MockClock::",
    "::FakeClock::",
    "::FakeEnv::",
    "::Env::from_pairs",
    "::InMemoryFs::",
    "::test_support::",
    "tauten::cap::testing::",
];

/// Capability minting constructors that belong exclusively in `#[tauten::startup]`.
const CAPABILITY_MINTERS: &[&str] = &[
    "tauten::cap::ReadDir::open",
    "tauten::cap::WriteDir::open",
    "tauten::cap::HttpEndpoint::new",
    "tauten::cap::WallClock::system",
    "tauten::cap::MonotonicClock::system",
    "tauten::cap::Subprocess::allow",
    "tauten::Authority::acquire",
    "::ReadDir::open",
    "::WriteDir::open",
    "::HttpEndpoint::new",
    "::WallClock::system",
    "::MonotonicClock::system",
    "::Subprocess::allow",
    "::Authority::acquire",
];

/// Raw ambient authority entrypoints checked when `startup.strict_ambient = true`.
const AMBIENT_PREFIXES: &[&str] = &[
    "std::fs::",
    "std::net::",
    "std::env::var",
    "std::env::vars",
    "std::env::args",
    "std::process::Command::new",
    "std::time::SystemTime::now",
    "std::time::Instant::now",
];

fn has_startup_attr(attrs: &[String]) -> bool {
    attrs
        .iter()
        .any(|a| a == "tauten::startup" || a == "startup" || a.ends_with("::startup"))
}

fn is_test_mock_call(callee: &str) -> bool {
    TEST_MOCK_PATTERNS.iter().any(|pat| callee.contains(pat))
}

fn is_capability_minter(callee: &str) -> bool {
    CAPABILITY_MINTERS
        .iter()
        .any(|pat| callee == *pat || callee.ends_with(pat))
}

fn is_ambient_authority(callee: &str) -> bool {
    AMBIENT_PREFIXES.iter().any(|p| callee.starts_with(p))
}

/// Run `TAU-S050` and `TAU-S051` checks over the Fact Graph.
pub fn analyze_startup(crates: &[CrateFacts], config: &V2Config) -> Vec<Diagnostic> {
    let mut startup_entries: BTreeSet<String> = config.startup.entry.iter().cloned().collect();
    for c in crates {
        for item in &c.items {
            if has_startup_attr(&item.attrs) {
                startup_entries.insert(item.def_path.clone());
            }
        }
    }

    let enforce_boundary = config.startup.enabled || !startup_entries.is_empty();
    let mut diagnostics = Vec::new();

    for c in crates {
        // Never flag internal implementations inside the `tauten` capability crate itself.
        let is_tauten_cap_crate = c.crate_name == "tauten";
        for item in &c.items {
            if item.is_test {
                continue;
            }
            let in_startup = startup_entries.contains(&item.def_path)
                || startup_entries
                    .iter()
                    .any(|e| item.def_path.starts_with(&format!("{e}::")));

            for call in &item.calls {
                // TAU-S051: forged/mock capability constructors in non-test code (A50).
                if config.startup.deny_test_mocks_in_prod && is_test_mock_call(&call.callee) {
                    diagnostics.push(Diagnostic {
                        rule: "TAU-S051".into(),
                        severity: Severity::Error,
                        claim_basis: ClaimBasis::CompilerMir,
                        item: item.def_path.clone(),
                        span: call.span.clone(),
                        message: format!(
                            "test/mock capability constructor `{}` called from production item `{}`",
                            call.callee, item.def_path
                        ),
                        detail: Some(
                            "gate mock/fake capability constructors behind `#[cfg(test)]` so production code cannot forge capabilities (Sovel A50)"
                                .into(),
                        ),
                    });
                }

                // TAU-S050: capability minting / ambient authority outside #[tauten::startup].
                if enforce_boundary && !in_startup && !is_tauten_cap_crate {
                    if is_capability_minter(&call.callee) {
                        diagnostics.push(Diagnostic {
                            rule: "TAU-S050".into(),
                            severity: Severity::Error,
                            claim_basis: ClaimBasis::CompilerMir,
                            item: item.def_path.clone(),
                            span: call.span.clone(),
                            message: format!(
                                "capability minter `{}` called outside `#[tauten::startup]` boundary",
                                call.callee
                            ),
                            detail: Some(
                                "mint narrow capabilities once in `#[tauten::startup]` and pass them explicitly to components"
                                    .into(),
                            ),
                        });
                    } else if config.startup.strict_ambient && is_ambient_authority(&call.callee) {
                        diagnostics.push(Diagnostic {
                            rule: "TAU-S050".into(),
                            severity: Severity::Error,
                            claim_basis: ClaimBasis::CompilerMir,
                            item: item.def_path.clone(),
                            span: call.span.clone(),
                            message: format!(
                                "ambient authority `{}` called outside `#[tauten::startup]` boundary",
                                call.callee
                            ),
                            detail: Some(
                                "accept a narrow capability (`ReadDir`, `WriteDir`, `HttpEndpoint`, `WallClock`, `Subprocess`) minted at startup"
                                    .into(),
                            ),
                        });
                    }
                }
            }
        }
    }

    diagnostics
}
