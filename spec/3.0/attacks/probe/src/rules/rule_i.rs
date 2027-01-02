//! Page 5, Rule I, and page 1, the identity of an instance. Family `i`.
//!
//! `old` is the rules of commit `7f12dd5`, frozen. `new` rests on the lists of the fragment.
use super::constructs::closure::target;
use super::effects::fragment;
use super::{Answer, Query, Rules, named, set, successors};
use crate::graph::Graph;
use crate::step::{Runs, Step, as_written, entry, refused};
use crate::types::path;
use rustc_middle::mir::{BasicBlock, TerminatorKind};
use rustc_middle::ty::{Instance, TyCtxt};
use std::collections::{BTreeSet, HashSet};

pub fn ask<'tcx>(tcx: TyCtxt<'tcx>, rules: Rules, q: &Query<'_>) -> Option<Answer> {
    match rules {
        Rules::Old => old(tcx, q),
        Rules::New => new(tcx, q),
    }
}

fn new(tcx: TyCtxt<'_>, q: &Query<'_>) -> Option<Answer> {
    Some(match q.rule {
        // Before `main` only what an item starts can run, and the items are a list.
        "reached" if q.listed.is_empty() => {
            let g = Graph::new(tcx, Rules::New);
            let d = named(tcx, q.subject)[0].to_def_id();
            if let Err(why) = Step::within(tcx, d, "reach").or(g.whole(), ()) {
                return Some(("unknown".into(), vec![why]));
            }
            // Whatever has its address taken counts as called, whoever calls it and through a pointer of whichever type.
            let seen = g.reached(&[named(tcx, "main")[0].to_def_id()]);
            let said = if seen.iter().any(|i| i.def_id() == d) { "reached from main" } else { "not reached from main" };
            let why = vec![format!("{} instances are reached from main", if seen.len() > 1 { "more than one" } else { "one" })];
            let items = fragment::items(tcx);
            (if items.is_empty() { said.to_owned() } else { format!("{said}, items off the list {}", set(items.into_iter())) }, why)
        }
        "instances" => by_all_arguments(tcx, q.subject),
        "one-effect" => one_operation(tcx, q.subject),
        _ => return None,
    })
}

/// An instance is a definition with all its arguments, constants included. A public function that has parameters is
/// read as written too, whether or not anybody filled them in.
fn by_all_arguments(tcx: TyCtxt<'_>, name: &str) -> Answer {
    let g = Graph::new(tcx, Rules::New);
    if let Err(why) = Step::within(tcx, named(tcx, name)[0].to_def_id(), "reach").or(g.whole(), ()) {
        return ("unknown".into(), vec![why]);
    }
    let named_so = |i: &&Instance<'_>| tcx.opt_item_name(i.def_id()).is_some_and(|n| n.as_str() == name);
    let all: Vec<_> = g.order.iter().filter(named_so).collect();
    let key = |i: &Instance<'_>| {
        let arguments: Vec<String> = i.args.iter().map(|a| a.to_string()).collect();
        format!("{} [{}]", path(tcx, i.def_id()), arguments.join(", "))
    };
    let keys: BTreeSet<String> = all.iter().map(|i| key(i)).collect();
    let mut answer = format!("{} instances, {} keys", all.len(), keys.len());
    let mut why: Vec<String> = keys.into_iter().map(|k| format!("key: {k}")).collect();
    for d in named(tcx, name) {
        let d = d.to_def_id();
        if all.is_empty() && tcx.visibility(d).is_public() && tcx.generics_of(d).requires_monomorphization(tcx) {
            let j = fragment::judge(tcx, as_written(tcx, d));
            answer += &format!(", as written {}", set(j.kinds.keys().copied()));
            why.extend(j.kinds.iter().map(|(k, w)| format!("  {k}: {w}")));
        }
    }
    (answer, why)
}

/// Rule I4 over the entries: on no path two operations of the system, and none that may be several by itself. A call counts
/// for what its function does, for what the code does that it is given, and for what the end of a value does. Where nothing
/// says which code runs, the number is not known, and then the rule does not hold.
fn one_operation(tcx: TyCtxt<'_>, name: &str) -> Answer {
    let i = Instance::mono(tcx, named(tcx, name)[0].to_def_id());
    let step = Step::within(tcx, i.def_id(), "operations");
    let body = step.body(i, tcx.instance_mir(i.def));
    let pure = |c| fragment::judge(tcx, c).kinds.keys().all(|k| ["panic", "loops"].contains(k));
    let (mut sites, mut why, mut several) = (vec![], vec![], false);
    for (bb, data) in body.basic_blocks.iter_enumerated() {
        let (callee, operations) = match &data.terminator().kind {
            TerminatorKind::Call { func, .. } | TerminatorKind::TailCall { func, .. } => match target(tcx, &body, func) {
                None => match step.or(Err("a call through a pointer".to_owned()), ()) {
                    Ok(()) => continue,
                    Err(why) => (why, "unknown"),
                },
                Some((d, a)) => match step.runs(d, a).map(Some).or_else(|why| refused("unsettled-call-of-a-request", None, || why)) {
                    Ok(Some(Runs::Code(c))) => (path(tcx, c.def_id()), match entry(tcx, c.def_id()) {
                        Some(e) if pure(c) => e.operations,
                        None if pure(c) => "0",
                        _ => "unknown",
                    }),
                    Ok(Some(Runs::Hidden(c))) => (path(tcx, c.def_id()), "unknown"),
                    Ok(None) => continue,
                    Err(why) => (why, "unknown"),
                },
            },
            TerminatorKind::Drop { place, .. } => match step.of(&body, place).and_then(|t| step.drop_code(t)).or_else(|why| refused("unsettled-drop-of-a-request", None, || why)) {
                Ok(None) => continue,
                Ok(Some(c)) => ("the end of a value".to_owned(), if pure(c) { "0" } else { "unknown" }),
                Err(why) => (why, "unknown"),
            },
            TerminatorKind::InlineAsm { .. } => ("assembly".to_owned(), "unknown"),
            _ => continue,
        };
        if operations != "0" {
            sites.push(bb);
            several |= operations != "1";
            why.push(format!("{bb:?}: {callee}: operations {operations}"));
        }
    }
    let follows = sites.iter().any(|b| {
        let after = successors(&body, *b);
        sites.iter().any(|c| after.contains(c))
    });
    (if several || follows { "rule I4 is broken" } else { "rule I4 holds" }.into(), why)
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
    let g = Graph::new(tcx, Rules::Old);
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
    let g = Graph::new(tcx, Rules::Old);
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
    let g = Graph::new(tcx, Rules::Old);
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
