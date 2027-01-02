//! Pages 2 and 4: effect sets, and when `returns` needs no engine. Families `e4`, `i`, `l` and `s`.
//!
//! `old` is the rules of commit `7f12dd5`, frozen. `new` is the fragment of page 2: [`fragment`].
//!
//! Two words ask for an effect set. `fragment` is answered by the fragment under the new rules; `effect`, which the
//! table of family `s` still uses, by the old rule under both.
pub mod fragment;

use super::{Answer, Query, Rules, named, set, signature, successors};
use crate::graph::Graph;
use crate::step::as_written;
use crate::types::flags;
use rustc_hir::def_id::DefId;
use rustc_middle::ty::{self, Instance, TyCtxt};
use std::collections::BTreeSet;

pub fn ask<'tcx>(tcx: TyCtxt<'tcx>, rules: Rules, q: &Query<'_>) -> Option<Answer> {
    match rules {
        Rules::Old => old(tcx, q),
        Rules::New => new(tcx, q),
    }
}

fn new(tcx: TyCtxt<'_>, q: &Query<'_>) -> Option<Answer> {
    Some(match q.rule {
        "effect" => effect(tcx, q.subject),
        "fragment" => inside(tcx, q.subject),
        "returns" => ends(tcx, q.subject),
        "reached" if !q.listed.is_empty() => reached(tcx, q.subject, &q.listed),
        _ => return None,
    })
}

/// Is a function in the fragment, and with which effects? A function with open parameters is read as written.
fn inside(tcx: TyCtxt<'_>, names: &str) -> Answer {
    let (mut answers, mut why) = (vec![], vec![]);
    let items = fragment::items(tcx);
    for name in names.split('+') {
        for d in named(tcx, name) {
            let j = fragment::judge(tcx, as_written(tcx, d.to_def_id()));
            let shape = fragment::shape(tcx, d.to_def_id());
            let mut answer = set(j.kinds.keys().copied());
            if !shape.is_empty() {
                answer += &format!(", not of kernel shape {}", set(shape.into_iter()));
            }
            if !items.is_empty() {
                answer += &format!(", items off the list {}", set(items.iter().copied()));
            }
            let environment: Vec<String> =
                tcx.sess.env_depinfo.lock().iter().map(|(name, _)| name.to_string()).collect();
            if !environment.is_empty() {
                answer += &format!(", the build reads {{{}}}", environment.join(","));
            }
            why.push(format!("eff({name}) = {answer}"));
            why.extend(j.kinds.iter().map(|(k, w)| format!("  {k}: {w}")));
            why.extend(j.entries.keys().map(|e| format!("  entry: {e}")));
            answers.push(answer);
        }
    }
    // One answer if all agree, and otherwise one for each function, so that none hides behind another.
    if answers.iter().all(|a| *a == answers[0]) {
        answers.truncate(1);
    }
    (answers.join(" | "), why)
}

/// "Returns" needs no engine when neither `panic` nor `loops` is in the effect, which goes through every call.
fn ends(tcx: TyCtxt<'_>, name: &str) -> Answer {
    let j = fragment::judge(tcx, as_written(tcx, named(tcx, name)[0].to_def_id()));
    let free = ["panic", "loops", "unknown"].iter().all(|k| !j.kinds.contains_key(k));
    (
        if free { "discharged by the rule" } else { "an engine is owed" }.into(),
        j.kinds.iter().map(|(k, w)| format!("{k}: {w}")).collect(),
    )
}

/// A measurement and no rule, for `reached.sh`: the functions of the standard library and the constructs that the
/// functions of these names in this module use, with everything of the product below them.
fn reached(tcx: TyCtxt<'_>, names: &str, modules: &[&str]) -> Answer {
    let (mut entries, mut constructs, mut why) = (std::collections::BTreeMap::new(), BTreeSet::new(), vec![]);
    let mut definitions = std::collections::HashSet::new();
    for name in names.split('+') {
        for d in named(tcx, name) {
            let path = crate::types::path(tcx, d.to_def_id());
            let there = modules.iter().any(|m| *m == "crate" || path.contains(&format!("{m}::")));
            for f in there.then(|| filled(tcx, d.to_def_id())).into_iter().flatten() {
                let j = fragment::judge(tcx, f);
                why.push(format!("from {path}"));
                why.extend(j.kinds.iter().map(|(k, w)| format!("  {k}: {w}")));
                entries.extend(j.entries);
                definitions.extend(j.definitions);
                constructs.extend(j.constructs);
            }
        }
    }
    let answer = format!("{} entries, {} definitions, {} constructs", entries.len(), definitions.len(), constructs.len());
    why.extend(entries.into_iter().map(|(e, by)| format!("entry {e}\tcalled in {by}")));
    why.extend(constructs.into_iter().map(|c| format!("construct {c}")));
    (answer, why)
}

/// The instances of a function that its crate can make: itself when it has no type parameter; with one, one instance for
/// each type of the crate that implements a trait of the crate which bounds it. More parameters: none, and the script
/// that measures refuses a kernel of which nothing was read.
fn filled<'tcx>(tcx: TyCtxt<'tcx>, d: DefId) -> Vec<Instance<'tcx>> {
    let itself = as_written(tcx, d);
    let types: Vec<_> = itself.args.types().collect();
    match types[..] {
        [] => vec![itself],
        [parameter] => {
            let bounds = tcx.param_env(d).caller_bounds();
            let bounds = bounds.filter_map(|p| p.as_trait_clause()).map(|p| p.skip_binder().trait_ref);
            let bounds = bounds.filter(|t| t.self_ty() == parameter && t.def_id.is_local());
            let with = |t| {
                let args = ty::GenericArgs::for_item(tcx, d, |p, _| match p.kind {
                    ty::GenericParamDefKind::Type { .. } => ty::GenericArg::from(t),
                    _ => tcx.lifetimes.re_erased.into(),
                });
                Instance::new_raw(d, args)
            };
            let types = bounds.flat_map(|b| tcx.all_impls(b.def_id)).map(|i| tcx.type_of(i).instantiate_identity().skip_norm_wip());
            types.map(with).collect()
        }
        _ => vec![],
    }
}

fn old(tcx: TyCtxt<'_>, q: &Query<'_>) -> Option<Answer> {
    Some(match q.rule {
        "effect" | "fragment" => effect(tcx, q.subject),
        "returns" => returns(tcx, q.subject),
        _ => return None,
    })
}

fn effect(tcx: TyCtxt<'_>, names: &str) -> Answer {
    let g = Graph::new(tcx, Rules::Old);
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
    let g = Graph::new(tcx, Rules::Old);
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
