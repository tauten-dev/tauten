//! Sovel MIR protocol checks (`#213`):
//! - `TAU-R006`: `#[must_finish]` linear completion on normal & `?` paths (`A17/A18`)
//! - `TAU-A020`: silently dropped async/thread `JoinHandle` (`A20`)
//! - `TAU-A008`: `#[non_suspendable]` / lock guard held across `.await` (`A08`)
//! - `TAU-U003`: unwinding panic inside exported `extern "C"` (`A40`)
//! - `AuditReport`: transitive `unsafe` and `extern "C"` reachability (`A43`)

use std::collections::{BTreeMap, BTreeSet};

use serde::{Deserialize, Serialize};
use tauten_facts::{CrateFacts, DefKey, DefRef, ItemFacts, UnsafeKind, transitive_adt_graph};

use crate::config::V2Config;
use crate::effects::{EFF_FFI, EFF_UNSAFE, EffectsReport};
use crate::identity::Names;
use crate::{ClaimBasis, Diagnostic, Severity};

/// Built-in async/thread handle types whose silent drop detaches work (`A20`).
const JOIN_HANDLE_SUFFIXES: &[&str] = &[
    "::JoinHandle",
    "tokio::task::JoinHandle",
    "tokio::task::join_handle::JoinHandle",
    "std::thread::JoinHandle",
    "async_std::task::JoinHandle",
    "smol::Task",
];

/// Built-in lock/borrow guards that must never be held across `.await` (`A08`).
const BUILTIN_NON_SUSPENDABLE: &[&str] = &[
    "std::sync::MutexGuard",
    "std::sync::RwLockReadGuard",
    "std::sync::RwLockWriteGuard",
    "std::sync::poison::mutex::MutexGuard",
    "std::sync::poison::rwlock::RwLockReadGuard",
    "std::sync::poison::rwlock::RwLockWriteGuard",
    "parking_lot::MutexGuard",
    "parking_lot::RwLockReadGuard",
    "parking_lot::RwLockWriteGuard",
    "lock_api::MutexGuard",
    "lock_api::RwLockReadGuard",
    "lock_api::RwLockWriteGuard",
    "core::cell::Ref",
    "core::cell::RefMut",
];

/// Transitive `unsafe` and `extern "C"` audit report (`Sovel A43`).
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct AuditReport {
    pub direct_unsafe_items: usize,
    pub transitive_unsafe_items: usize,
    pub total_unsafe_sites: usize,
    pub exported_extern_fns: Vec<ExternFnAudit>,
    pub unsafe_by_crate: BTreeMap<String, CrateUnsafeSummary>,
    pub unsafe_by_kind: BTreeMap<String, usize>,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct CrateUnsafeSummary {
    pub direct_items: usize,
    pub transitive_items: usize,
    pub unsafe_sites: usize,
    pub ffi_items: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ExternFnAudit {
    pub def_path: String,
    pub abi: String,
    pub may_unwind: bool,
    pub file: String,
    pub line: u32,
}

fn has_attr(attrs: &[String], needle: &str) -> bool {
    attrs.iter().any(|a| {
        let a = a.as_str();
        a == needle || a == format!("tauten::{needle}") || a.ends_with(&format!("::{needle}"))
    })
}

fn is_drop_impl_method(item: &ItemFacts) -> bool {
    item.def_path.ends_with("::drop") && item.def_path.contains("Drop>::drop")
}

fn is_join_handle(adt_path: &str) -> bool {
    if adt_path == "smol::Task" {
        return true;
    }
    JOIN_HANDLE_SUFFIXES
        .iter()
        .any(|s| adt_path == *s || adt_path.ends_with(s))
        && (adt_path.contains("thread")
            || adt_path.contains("task")
            || adt_path.contains("tokio")
            || adt_path.contains("async_std")
            || adt_path.contains("JoinHandle"))
}

fn matches_non_suspendable(
    defs: &[DefRef],
    custom_non_suspendable: impl Fn(&DefRef) -> bool,
    adt_closure: &BTreeMap<DefKey, BTreeSet<&DefRef>>,
    names: &Names<'_>,
) -> Option<String> {
    let check_one = |d: &DefRef| -> bool {
        if custom_non_suspendable(d) {
            return true;
        }
        let p = d.path.as_str();
        BUILTIN_NON_SUSPENDABLE
            .iter()
            .any(|b| p == *b || p.ends_with(&format!("::{}", b.rsplit("::").next().unwrap_or(b))))
            && (p.starts_with("std::sync::")
                || p.starts_with("parking_lot::")
                || p.starts_with("lock_api::")
                || p.starts_with("core::cell::Ref"))
    };

    for d in defs {
        if check_one(d) {
            return Some(names.of(d).to_owned());
        }
        for r in adt_closure.get(&d.key).into_iter().flatten() {
            if check_one(r) {
                return Some(format!("{} (contains {})", names.of(d), names.of(r)));
            }
        }
    }
    None
}

fn unsafe_kind_name(k: UnsafeKind) -> &'static str {
    match k {
        UnsafeKind::UnsafeBlock => "unsafe-block",
        UnsafeKind::UnsafeCall => "unsafe-call",
        UnsafeKind::RawPtrDeref => "raw-ptr-deref",
        UnsafeKind::UnionAccess => "union-access",
        UnsafeKind::StaticMut => "static-mut",
        UnsafeKind::ExternCall => "extern-call",
        UnsafeKind::InlineAsm => "inline-asm",
    }
}

/// Run all Sovel MIR protocol checks (`TAU-R006`, `TAU-A020`, `TAU-A008`,
/// `TAU-U003`) and build the transitive `unsafe`/FFI audit report.
pub fn analyze_protocol(
    crates: &[CrateFacts],
    config: &V2Config,
    effects: &EffectsReport,
) -> (AuditReport, Vec<Diagnostic>) {
    let adt_closure = transitive_adt_graph(crates);

    let names = Names::of_adts(crates);
    let mut must_finish_types: BTreeSet<DefKey> = BTreeSet::new();
    let mut non_suspendable_types: BTreeSet<DefKey> = BTreeSet::new();

    for c in crates {
        for adt in &c.adts {
            if has_attr(&adt.attrs, "must_finish") {
                must_finish_types.insert(adt.def_key);
            }
            if has_attr(&adt.attrs, "non_suspendable") {
                non_suspendable_types.insert(adt.def_key);
            }
        }
    }

    let is_must_finish = |d: &DefRef| {
        must_finish_types.contains(&d.key) || names.listed(&config.protocol.must_finish, d)
    };
    let is_non_suspendable = |d: &DefRef| {
        non_suspendable_types.contains(&d.key) || names.listed(&config.protocol.non_suspendable, d)
    };

    let mut diagnostics = Vec::new();
    let mut audit = AuditReport::default();

    for c in crates {
        // The audit counts code, not compilations.
        let counted = !c.is_variant;
        let crate_sum = audit
            .unsafe_by_crate
            .entry(c.crate_name.clone())
            .or_default();

        for item in &c.items {
            if item.is_test {
                continue;
            }

            // 1. Transitive unsafe & FFI accounting (A43).
            let direct_mask = effects
                .direct_masks
                .get(&item.def_path)
                .copied()
                .unwrap_or(0);
            let prop_mask = effects.item_masks.get(&item.def_path).copied().unwrap_or(0);
            if counted && (direct_mask & EFF_UNSAFE) != 0 {
                audit.direct_unsafe_items += 1;
                crate_sum.direct_items += 1;
            }
            if counted && (prop_mask & EFF_UNSAFE) != 0 {
                audit.transitive_unsafe_items += 1;
                crate_sum.transitive_items += 1;
            }
            if counted && (prop_mask & EFF_FFI) != 0 {
                crate_sum.ffi_items += 1;
            }
            for site in item.unsafe_sites.iter().filter(|_| counted) {
                audit.total_unsafe_sites += 1;
                crate_sum.unsafe_sites += 1;
                *audit
                    .unsafe_by_kind
                    .entry(unsafe_kind_name(site.kind).to_owned())
                    .or_default() += 1;
            }

            // 2. TAU-U003: exported `extern "C"` unwind check (A40).
            if item.is_exported_extern {
                if counted {
                    audit.exported_extern_fns.push(ExternFnAudit {
                        def_path: item.def_path.clone(),
                        abi: item.abi.clone(),
                        may_unwind: item.may_unwind,
                        file: item.span.file.clone(),
                        line: item.span.line,
                    });
                }
                let non_unwinding_abi = item.abi != "Rust" && !item.abi.ends_with("-unwind");
                if config.protocol.deny_extern_c_unwind && non_unwinding_abi && item.may_unwind {
                    diagnostics.push(Diagnostic {
                        rule: "TAU-U003".into(),
                        severity: Severity::Error,
                        claim_basis: ClaimBasis::CompilerMir,
                        item: item.def_path.clone(),
                        span: item.span.clone(),
                        message: format!(
                            "exported `extern \"{}\"` function `{}` may unwind across FFI boundary",
                            item.abi, item.def_path
                        ),
                        detail: Some(
                            "wrap the body in `std::panic::catch_unwind` or eliminate panicking paths"
                                .into(),
                        ),
                        help: Some(
                            "convert panicking paths into error codes or wrap the FFI body in `std::panic::catch_unwind`"
                                .into(),
                        ),
                    });
                }
            }

            // 3. TAU-R006 (`#[must_finish]`) and TAU-A020 (`JoinHandle` drop) over MIR drops.
            if !is_drop_impl_method(item) {
                for drop_site in &item.drops {
                    if drop_site.is_unwind {
                        continue;
                    }
                    // TAU-R006: must_finish dropped on normal or `?` exit path.
                    if let Some(mf) = drop_site.ty.defs.iter().find(|d| is_must_finish(d)) {
                        let mf = names.of(mf);
                        let local = drop_site
                            .local_name
                            .as_deref()
                            .map(|n| format!("local `{n}` of "))
                            .unwrap_or_default();
                        diagnostics.push(Diagnostic {
                            rule: "TAU-R006".into(),
                            severity: Severity::Error,
                            claim_basis: ClaimBasis::CompilerMir,
                            item: item.def_path.clone(),
                            span: drop_site.span.clone(),
                            message: format!(
                                "{local}#[must_finish] type `{mf}` is dropped on a non-unwind path without completion"
                            ),
                            detail: Some(
                                "consume the value via its completion method (which calls `core::mem::forget(self)`) on every exit path, including `?`"
                                    .into(),
                            ),
                            help: Some(
                                "call the type's consuming completion method on every branch (or roll back explicitly before `?`)"
                                    .into(),
                            ),
                        });
                    }

                    // TAU-A020: JoinHandle dropped silently.
                    if config.protocol.deny_join_handle_drop
                        && let Some(jh) = drop_site
                            .ty
                            .defs
                            .iter()
                            .map(|d| &d.path)
                            .find(|p| is_join_handle(p))
                    {
                        let local = drop_site
                            .local_name
                            .as_deref()
                            .map(|n| format!("local `{n}` (`{jh}`)"))
                            .unwrap_or_else(|| format!("`{jh}`"));
                        diagnostics.push(Diagnostic {
                            rule: "TAU-A020".into(),
                            severity: Severity::Error,
                            claim_basis: ClaimBasis::CompilerMir,
                            item: item.def_path.clone(),
                            span: drop_site.span.clone(),
                            message: format!(
                                "async/thread handle {local} is dropped without awaiting or joining"
                            ),
                            detail: Some(
                                "await/join the handle, or explicitly cancel/abort it on a structured supervisor"
                                    .into(),
                            ),
                            help: Some(
                                "await/join the task handle, or store it in a structured supervisor that cancels/joins on shutdown"
                                    .into(),
                            ),
                        });
                    }
                }
            }

            // 4. TAU-A008: #[non_suspendable] / lock guard held across `.await` (A08).
            for live in &item.await_live_types {
                if let Some(matched) =
                    matches_non_suspendable(&live.ty.defs, is_non_suspendable, &adt_closure, &names)
                {
                    diagnostics.push(Diagnostic {
                        rule: "TAU-A008".into(),
                        severity: Severity::Error,
                        claim_basis: ClaimBasis::CompilerMir,
                        item: item.def_path.clone(),
                        span: live.span.clone(),
                        message: format!(
                            "non-suspendable guard `{matched}` (`{}`) is held live across `.await`",
                            live.ty.display
                        ),
                        detail: Some(
                            "drop the guard before `.await` to prevent deadlocks and executor starvation"
                                .into(),
                        ),
                        help: Some(
                            "drop the lock guard before `.await`; for cross-`.await` workflow state use `tauten::stamped::{StateCell, Stamped}` with `#[derive(tauten::Marked)]`"
                                .into(),
                        ),
                    });
                }
            }
        }
    }

    (audit, diagnostics)
}
