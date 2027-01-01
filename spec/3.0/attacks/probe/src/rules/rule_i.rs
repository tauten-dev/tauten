//! Page 5, Rule I, and page 1, the identity of an instance. Family `i`.
//!
//! `old` is the rules of commit `7f12dd5`, frozen. `new` starts as `old`; whoever repairs a rule changes `new` only.
use super::{Answer, Query, Rules, named, set, successors};
use crate::graph::Graph;
use crate::types::path;
use rustc_middle::mir::BasicBlock;
use rustc_middle::ty::{Instance, TyCtxt};
use std::collections::{BTreeSet, HashSet};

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
        "reached" => reached(tcx, q.subject),
        "instances" => instances(tcx, q.subject),
        "one-effect" => one_effect(tcx, q.subject),
        _ => return None,
    })
}

/// Does any row lead from `main` to this function: a call, a target of an indirect call, an initializer?
fn reached(tcx: TyCtxt<'_>, name: &str) -> Answer {
    let g = Graph::new(tcx);
    let goal = Instance::mono(tcx, named(tcx, name)[0].to_def_id());
    let (mut seen, mut todo) = (
        HashSet::new(),
        vec![Instance::mono(tcx, named(tcx, "main")[0].to_def_id())],
    );
    while let Some(i) = todo.pop() {
        if seen.insert(i) {
            todo.extend(g.nodes[&i].calls.iter().map(|c| c.1));
            todo.extend(g.nodes[&i].indirect.iter().flat_map(|s| g.targets(*s)));
        }
    }
    (
        if seen.contains(&goal) {
            "reached from main"
        } else {
            "not reached from main"
        }
        .into(),
        vec![format!(
            "instances reached from main: {}",
            if seen.len() > 1 { "more than one" } else { "one" }
        )],
    )
}

fn instances(tcx: TyCtxt<'_>, name: &str) -> Answer {
    let g = Graph::new(tcx);
    let all: Vec<_> = g
        .order
        .iter()
        .filter(|i| tcx.opt_item_name(i.def_id()).is_some_and(|n| n.as_str() == name))
        .collect();
    let keys: BTreeSet<String> = all
        .iter()
        .map(|i| {
            format!(
                "{} [{}]",
                path(tcx, i.def_id()),
                i.args
                    .types()
                    .map(|t| t.to_string())
                    .collect::<Vec<_>>()
                    .join(", ")
            )
        })
        .collect();
    (
        format!("{} instances, {} keys", all.len(), keys.len()),
        keys.into_iter().map(|k| format!("key: {k}")).collect(),
    )
}

/// Rule I4: no effectful call site reachable from the return of an effectful call site.
fn one_effect(tcx: TyCtxt<'_>, name: &str) -> Answer {
    let g = Graph::new(tcx);
    let i = Instance::mono(tcx, named(tcx, name)[0].to_def_id());
    let node = &g.nodes[&i];
    let body = node.body.as_ref().unwrap();
    let effectful: Vec<_> = node
        .calls
        .iter()
        .filter(|(_, c)| g.effect(*c).keys().any(|k| *k != "panic"))
        .collect();
    let bad = effectful.iter().any(|(b, _)| {
        let after = successors(body, BasicBlock::from_usize(*b));
        effectful
            .iter()
            .any(|(c, _)| after.contains(&BasicBlock::from_usize(*c)))
    });
    let why = effectful
        .iter()
        .map(|(b, c)| {
            format!(
                "bb{b}: {} {}",
                path(tcx, c.def_id()),
                set(g.effect(*c).keys().copied())
            )
        })
        .collect();
    (
        if bad { "rule I4 is broken" } else { "rule I4 holds" }.into(),
        why,
    )
}
