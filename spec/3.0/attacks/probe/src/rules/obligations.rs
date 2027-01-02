//! Page 3, obligations: does a value end outside a finisher? Families `c` and `s`.
//!
//! `old` is the rules of commit `7f12dd5`, frozen. `new` is in [`loss`].
mod loss;

use super::{Answer, Query, Rules, adt_named};
use crate::graph::Graph;
use crate::types::{path, reachable};
use rustc_middle::mir::TerminatorKind;
use rustc_middle::ty::{InstanceKind, Ty, TyCtxt, TyKind};

pub fn ask<'tcx>(tcx: TyCtxt<'tcx>, rules: Rules, q: &Query<'_>) -> Option<Answer> {
    match rules {
        Rules::Old => old(tcx, q),
        Rules::New => new(tcx, q),
    }
}

fn new(tcx: TyCtxt<'_>, q: &Query<'_>) -> Option<Answer> {
    (q.rule == "finished").then(|| loss::kept(tcx, q.subject, &q.listed))
}

fn old(tcx: TyCtxt<'_>, q: &Query<'_>) -> Option<Answer> {
    Some(match q.rule {
        // These rules know no law of a finisher, which `a=l` names.
        "finished" => finished(tcx, q.subject, &q.listed.iter().map(|f| f.split('=').next().unwrap()).collect::<Vec<_>>()),
        _ => return None,
    })
}

/// The obligation's closure: drop rows that reach T, and the five functions the page names.
fn finished<'tcx>(tcx: TyCtxt<'tcx>, name: &str, finishers: &[&str]) -> Answer {
    const NAMED: &[&str] = &["forget", "leak"];
    let t = adt_named(tcx, name);
    let g = Graph::new(tcx, Rules::Old);
    let holds = |ty: Ty<'tcx>| -> bool {
        // A reference is not the value: dropping it ends nothing.
        let ty = tcx.erase_and_anonymize_regions(ty);
        owned(tcx, ty)
            .iter()
            .any(|p| p.ty_adt_def().is_some_and(|a| a.did() == t))
    };
    let (mut bad, mut why) = (false, vec![]);
    for i in &g.order {
        let Some(body) = &g.nodes[i].body else { continue };
        let who = format!(
            "{}{}",
            path(tcx, i.def_id()),
            if let InstanceKind::Shim(_) = i.def {
                format!(
                    " for {}",
                    i.args
                        .types()
                        .map(|t| t.to_string())
                        .collect::<Vec<_>>()
                        .join(", ")
                )
            } else {
                String::new()
            }
        );
        if tcx
            .opt_item_name(i.def_id())
            .is_some_and(|n| finishers.contains(&n.as_str()))
        {
            continue;
        }
        for data in body.basic_blocks.iter() {
            match data.terminator.as_ref().map(|t| &t.kind) {
                Some(TerminatorKind::Drop { place, .. }) => {
                    let ty = place.ty(&body.local_decls, tcx).ty;
                    if holds(ty) {
                        let excused = data.is_cleanup && !g.effect(*i).contains_key("panic");
                        bad |= !excused;
                        let path = if data.is_cleanup { "unwind" } else { "normal" };
                        why.push(format!(
                            "drop: {who}: {ty}, {path}{}",
                            if excused {
                                ", excused: no panic in its effect"
                            } else {
                                "  <- outside the finishers"
                            }
                        ));
                    } else if matches!(ty.kind(), TyKind::Dynamic(..))
                        || ty
                            .boxed_ty()
                            .is_some_and(|b| matches!(b.kind(), TyKind::Dynamic(..)))
                    {
                        why.push(format!("drop: {who}: {ty}: `part` ends at the trait object"));
                    }
                }
                _ => {}
            }
        }
        for (_, c) in &g.nodes[i].calls {
            let (n, p) = (
                tcx.opt_item_name(c.def_id())
                    .map(|n| n.to_string())
                    .unwrap_or_default(),
                path(tcx, c.def_id()),
            );
            let listed = NAMED.contains(&n.as_str())
                || (n == "new"
                    && ["ManuallyDrop", "rc::Rc", "sync::Arc"]
                        .iter()
                        .any(|w| p.contains(w)));
            if listed && !i.def_id().is_local() {
                continue;
            }
            if listed && c.args.types().any(holds) {
                bad = true;
                why.push(format!("call: {who}: {p}  <- on the page's list"));
            }
        }
    }
    why.dedup();
    (
        if bad {
            "ends outside a finisher"
        } else {
            "every value is finished"
        }
        .into(),
        why,
    )
}

fn owned<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> Vec<Ty<'tcx>> {
    if ty.is_ref() || ty.is_raw_ptr() {
        return vec![];
    }
    reachable(tcx, ty, true)
}
