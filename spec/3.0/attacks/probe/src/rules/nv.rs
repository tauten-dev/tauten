//! Page 4, rule NV: what is a decision, and its outcome classes. Family `n`.
//!
//! `old` is the rules of commit `7f12dd5`, frozen. `new` starts as `old`; whoever repairs a rule changes `new` only.
use super::{Answer, Query, Rules, named, signature};
use rustc_middle::ty::{TyCtxt, TyKind};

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
        "decision" => decision(tcx, q.subject),
        _ => return None,
    })
}

/// Page 4, 4.3: a decision is a function whose return type has finitely many outcome classes.
fn decision(tcx: TyCtxt<'_>, name: &str) -> Answer {
    let d = named(tcx, name)[0].to_def_id();
    let out = *signature(tcx, d).last().unwrap();
    let classes: Option<Vec<String>> = match out.kind() {
        TyKind::Bool => Some(vec!["false".into(), "true".into()]),
        TyKind::Adt(a, _) if a.is_enum() => Some(a.variants().iter().map(|v| v.name.to_string()).collect()),
        _ => None,
    };
    let why = vec![
        format!("return type: {out}"),
        format!(
            "outcome classes: {}",
            classes.as_ref().map_or("none".into(), |c| c.join(", "))
        ),
    ];
    (
        classes.map_or("not a decision".into(), |c| {
            format!("a decision with {} classes", c.len())
        }),
        why,
    )
}
