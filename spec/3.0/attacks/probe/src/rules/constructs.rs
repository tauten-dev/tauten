//! Page 3, statement C: is the set of functions that make or change a T closed? Families `c` and `s`.
//!
//! `old` is the rules of commit `7f12dd5`, frozen. `new` is in [`closure`].
pub mod closure;

use super::{Answer, Query, Rules, adt_named, set};
use crate::graph::Graph;
use crate::types::{flags, path};
use rustc_hir::def::DefKind;
use rustc_hir::def_id::DefId;
use rustc_middle::mir::{
    AggregateKind, Body, BorrowKind, CastKind, Place, ProjectionElem, Rvalue, StatementKind, TerminatorKind,
};
use rustc_middle::ty::{Ty, TyCtxt};
use std::collections::BTreeSet;

pub fn ask<'tcx>(tcx: TyCtxt<'tcx>, rules: Rules, q: &Query<'_>) -> Option<Answer> {
    match rules {
        Rules::Old => old(tcx, q),
        Rules::New => new(tcx, q),
    }
}

fn new(tcx: TyCtxt<'_>, q: &Query<'_>) -> Option<Answer> {
    Some(match q.rule {
        "closed" => closure::closed(tcx, q.subject, &q.listed),
        "brand" => closure::brand(tcx, q.subject, &q.listed),
        _ => return None,
    })
}

fn old(tcx: TyCtxt<'_>, q: &Query<'_>) -> Option<Answer> {
    Some(match q.rule {
        "closed" => closed(tcx, q.subject, &q.listed),
        // `brand:VECTOR+TOKEN+INDEX+SCOPE:..` under the old rules is the question about the vector alone.
        "brand" => closed(tcx, q.subject.split('+').next().unwrap(), &q.listed),
        _ => return None,
    })
}

/// `make` as page 3 lists its rows, and the changes of a T that are on no list.
fn closed<'tcx>(tcx: TyCtxt<'tcx>, name: &str, allowed_fns: &[&str]) -> Answer {
    const TRAITS: &[&str] = &[
        "Clone",
        "Copy",
        "PartialEq",
        "Eq",
        "PartialOrd",
        "Ord",
        "Hash",
        "Debug",
        "Display",
        "StructuralPartialEq",
        "TrivialClone",
        "Refined",
    ];
    let t = adt_named(tcx, name);
    let g = Graph::new(tcx, Rules::Old);
    let mut bodies: Vec<(DefId, &Body<'tcx>, bool)> = g
        .order
        .iter()
        .filter_map(|i| Some((i.def_id(), g.nodes[i].body.as_ref()?, true)))
        .collect();
    for d in tcx.hir_body_owners().filter(|d| {
        matches!(
            tcx.def_kind(*d),
            DefKind::Const { .. } | DefKind::AssocConst { .. } | DefKind::Static { .. }
        )
    }) {
        bodies.push((d.to_def_id(), tcx.mir_for_ctfe(d), false));
    }
    let (mut rows, mut silent) = (BTreeSet::new(), BTreeSet::new());
    for (d, body, in_graph) in bodies {
        let who = path(tcx, d);
        let own = tcx
            .opt_item_name(d)
            .is_some_and(|n| allowed_fns.contains(&n.as_str()));
        let derived = tcx.is_automatically_derived(tcx.parent(d));
        let of_t = |ty: Ty<'tcx>| ty.ty_adt_def().is_some_and(|a| a.did() == t);
        // How many steps below a field of T a place ends; 0 is the field itself.
        let below = |p: &Place<'tcx>| {
            let n = p.projection.len();
            p.iter_projections()
                .position(|(b, e)| {
                    matches!(e, ProjectionElem::Field(..)) && of_t(b.ty(&body.local_decls, tcx).ty)
                })
                .map(|k| n - 1 - k)
        };
        let mut row = |how: &str| {
            if in_graph {
                rows.insert((
                    own || derived,
                    format!("{who}: {how}{}", if derived { " (standard derive)" } else { "" }),
                ));
            } else {
                silent.insert(format!(
                    "{who}: {how}, in a body that is not an instance, so `make` has no column for it"
                ));
            }
        };
        let mut quiet = vec![];
        for data in body.basic_blocks.iter() {
            for s in &data.statements {
                let StatementKind::Assign(a) = &s.kind else {
                    continue;
                };
                match below(&a.0) {
                    Some(0) => row("assignment to a field"),
                    Some(_) => quiet.push("assignment below a field"),
                    None => {}
                }
                if let Some((base, ProjectionElem::Deref)) = a.0.as_ref().last_projection()
                    && base.ty(&body.local_decls, tcx).ty.is_raw_ptr()
                    && of_t(a.0.ty(&body.local_decls, tcx).ty)
                {
                    row("write through a raw pointer");
                }
                match &a.1 {
                    Rvalue::Aggregate(k, _) if matches!(**k, AggregateKind::Adt(d, ..) if d == t) => {
                        row("struct expression")
                    }
                    Rvalue::Cast(CastKind::Transmute, _, to) if of_t(*to) => row("transmute"),
                    Rvalue::Ref(_, BorrowKind::Mut { .. }, p) if below(p).is_some() => {
                        quiet.push("`&mut` borrow of a field")
                    }
                    _ => {}
                }
            }
            if let Some(TerminatorKind::Call { destination, .. }) = data.terminator.as_ref().map(|t| &t.kind)
            {
                match below(destination) {
                    Some(0) => row("call result written to a field"),
                    Some(_) => quiet.push("call result written below a field"),
                    None => {}
                }
            }
        }
        if !own && !derived {
            silent.extend(quiet.into_iter().map(|q| format!("{who}: {q}")));
        }
    }
    let impls: BTreeSet<(String, bool)> = tcx
        .all_local_trait_impls(())
        .iter()
        .flat_map(|(tr, is)| is.iter().map(move |i| (*tr, *i)))
        .filter(|(_, i)| {
            tcx.type_of(*i)
                .instantiate_identity()
                .skip_norm_wip()
                .ty_adt_def()
                .is_some_and(|a| a.did() == t)
        })
        .map(|(tr, i)| {
            (
                tcx.item_name(tr).to_string(),
                tcx.is_automatically_derived(i.to_def_id()) || tcx.item_name(tr).as_str() == "Refined",
            )
        })
        .collect();
    let bad_impls: Vec<_> = impls
        .iter()
        .filter(|(n, derived)| !derived || !TRAITS.contains(&n.as_str()))
        .collect();
    let ty = tcx.type_of(t).instantiate_identity().skip_norm_wip();
    let (thaw, literal) = (flags(tcx, ty, true), flags(tcx, ty, false));
    let frozen = !thaw.contains("cell") && !thaw.contains("rawptr");
    let outside: Vec<_> = rows.iter().filter(|(ok, _)| !ok).collect();
    let mut answer = vec![];
    if !outside.is_empty() {
        answer.push("made outside");
    }
    if !bad_impls.is_empty() {
        answer.push("trait not allowed");
    }
    if !frozen {
        answer.push("not frozen");
    }
    let answer = if answer.is_empty() {
        "closed".to_owned()
    } else {
        format!("not closed: {}", answer.join(", "))
    };
    let mut why: Vec<_> = rows
        .iter()
        .map(|(ok, r)| format!("make: {r}{}", if *ok { "" } else { "  <- outside Intro and Ops" }))
        .collect();
    why.extend(silent.iter().map(|s| format!("no row: {s}")));
    why.extend(impls.iter().map(|(n, d)| {
        format!(
            "impl: {n}{}",
            if *d { " (derive or macro)" } else { " (by hand)" }
        )
    }));
    why.push(format!(
        "flags reachable by part: {}; with the standard collections read by their fields: {}",
        set(thaw.into_iter()),
        set(literal.into_iter())
    ));
    (answer, why)
}
