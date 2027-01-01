//! Pages 2 and 4: effect sets, and when `returns` needs no engine. Families `e4` and `s`.
//!
//! `old` is the rules of commit `7f12dd5`, frozen. `new` starts as `old`; whoever repairs a rule changes `new` only.
use super::{Answer, Query, Rules, named, set, signature, successors};
use crate::graph::Graph;
use crate::types::flags;
use rustc_middle::ty::{Instance, TyCtxt};
use std::collections::BTreeSet;

pub fn ask<'tcx>(tcx: TyCtxt<'tcx>, rules: Rules, q: &Query<'_>) -> Option<Answer> {
    match rules {
        Rules::Old => old(tcx, q),
        Rules::New => new(tcx, q),
    }
}

fn new(tcx: TyCtxt<'_>, q: &Query<'_>) -> Option<Answer> {
    old(tcx, q)
}

fn old(tcx: TyCtxt<'_>, q: &Query<'_>) -> Option<Answer> {
    Some(match q.rule {
        "effect" => effect(tcx, q.subject),
        "returns" => returns(tcx, q.subject),
        _ => return None,
    })
}

fn effect(tcx: TyCtxt<'_>, names: &str) -> Answer {
    let g = Graph::new(tcx);
    let (mut answers, mut why) = (BTreeSet::new(), vec![]);
    for name in names.split('+') {
        for d in named(tcx, name) {
            let (i, sig) = (Instance::mono(tcx, d.to_def_id()), signature(tcx, d.to_def_id()));
            let e = g.effect(i);
            let shape: BTreeSet<_> = sig.iter().flat_map(|t| flags(tcx, *t, true)).collect();
            let shape = if shape.is_empty() {
                String::new()
            } else {
                format!(", not of kernel shape {}", set(shape.into_iter()))
            };
            why.push(format!("eff({name}) = {}{shape}", set(e.keys().copied())));
            why.extend(e.iter().map(|(k, w)| format!("  {k}: {w}")));
            let used = g.entries_used(i);
            why.push(match used.len() {
                0 => "  rests on no catalogue entry".to_owned(),
                _ => format!("  rests on catalogue entries: {}", used.join(", ")),
            });
            answers.insert(format!("{}{shape}", set(e.keys().copied())));
        }
    }
    (answers.into_iter().collect::<Vec<_>>().join(" | "), why)
}

/// Page 4, 4.6: "returns" is discharged by the effect rule when there is no panic, loop or recursion.
fn returns(tcx: TyCtxt<'_>, name: &str) -> Answer {
    let g = Graph::new(tcx);
    let i = Instance::mono(tcx, named(tcx, name)[0].to_def_id());
    let body = g.nodes[&i].body.as_ref().unwrap();
    let has_loop = body
        .basic_blocks
        .indices()
        .any(|b| successors(body, b).contains(&b));
    let (mut seen, mut todo) = (
        BTreeSet::new(),
        g.nodes[&i].calls.iter().map(|c| c.1).collect::<Vec<_>>(),
    );
    let mut recursive = false;
    while let Some(c) = todo.pop() {
        recursive |= c == i;
        if seen.insert(format!("{c:?}")) {
            todo.extend(g.nodes[&c].calls.iter().map(|c| c.1));
        }
    }
    let panics = g.effect(i).contains_key("panic");
    let answer = if panics || has_loop || recursive {
        "an engine is owed"
    } else {
        "discharged by the rule"
    };
    (
        answer.into(),
        vec![format!(
            "panic in its effect: {panics}; a loop in its body: {has_loop}; reaches itself: {recursive}"
        )],
    )
}
