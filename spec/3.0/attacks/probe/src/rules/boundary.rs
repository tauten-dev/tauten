//! Page 3, Rule B. Family `b`.
//!
//! `old` is the rules of commit `7f12dd5`, frozen. `new` is in [`enters`].
mod enters;

use super::{Answer, Query, Rules, signature};
use crate::types::{is_collection, path};
use rustc_hir::def::DefKind;
use rustc_hir::def_id::DefId;
use rustc_middle::ty::{Ty, TyCtxt, TyKind};

pub fn ask<'tcx>(tcx: TyCtxt<'tcx>, rules: Rules, q: &Query<'_>) -> Option<Answer> {
    match rules {
        Rules::Old => old(tcx, q),
        Rules::New => new(tcx, q),
    }
}

fn new(tcx: TyCtxt<'_>, q: &Query<'_>) -> Option<Answer> {
    (q.rule == "boundary").then(|| enters::named(tcx, q.listed.contains(&"published")))
}

fn old(tcx: TyCtxt<'_>, q: &Query<'_>) -> Option<Answer> {
    Some(match q.rule {
        "boundary" => boundary(tcx, q.subject == "all"),
        _ => return None,
    })
}

/// Rule B. `all` counts the functions of trait impls, which the compiler calls public.
fn boundary(tcx: TyCtxt<'_>, all: bool) -> Answer {
    let mut bad = vec![];
    for d in tcx
        .hir_body_owners()
        .filter(|d| matches!(tcx.def_kind(*d), DefKind::Fn | DefKind::AssocFn))
    {
        let in_trait_impl = tcx.trait_impl_of_assoc(d.to_def_id()).is_some();
        if !tcx.visibility(d.to_def_id()).is_public() || (in_trait_impl && !all) {
            continue;
        }
        for t in signature(tcx, d.to_def_id()) {
            if !domain(tcx, t, 0) {
                bad.push(format!(
                    "{}: `{t}` is not a domain type",
                    path(tcx, d.to_def_id())
                ));
            }
        }
    }
    (
        if bad.is_empty() {
            "rule B holds"
        } else {
            "rule B is broken"
        }
        .into(),
        bad,
    )
}

fn is_construct(tcx: TyCtxt<'_>, d: DefId) -> bool {
    let marker = tcx
        .all_local_trait_impls(())
        .iter()
        .filter(|(t, _)| tcx.item_name(**t).as_str() == "Refined");
    marker.flat_map(|(_, i)| i).any(|i| {
        tcx.type_of(*i)
            .instantiate_identity()
            .skip_norm_wip()
            .ty_adt_def()
            .is_some_and(|a| a.did() == d)
    })
}

fn domain<'tcx>(tcx: TyCtxt<'tcx>, t: Ty<'tcx>, depth: usize) -> bool {
    if depth > 8 {
        return true;
    }
    match t.kind() {
        TyKind::Bool => true,
        TyKind::Tuple(ts) => ts.iter().all(|t| domain(tcx, t, depth + 1)),
        TyKind::Ref(_, t, _) => domain(tcx, *t, depth + 1),
        TyKind::Adt(a, args) => {
            let name = tcx.item_name(a.did());
            if !a.did().is_local() && matches!(name.as_str(), "Option" | "Result") {
                return args.types().all(|t| domain(tcx, t, depth + 1));
            }
            if a.is_enum() && a.all_fields().next().is_none() {
                return true;
            }
            a.did().is_local()
                && !is_collection(tcx, a.did())
                && (is_construct(tcx, a.did())
                    || a.all_fields()
                        .all(|f| domain(tcx, f.ty(tcx, args).skip_norm_wip(), depth + 1)))
        }
        _ => false,
    }
}
