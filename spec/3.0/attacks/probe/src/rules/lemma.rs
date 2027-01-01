//! Page 10, the lemma of 10.4, and page 2, 2.7: kernel shape. Family `l`, and the shapes that `e4` and `s` ask for.
//!
//! `old` is the rules of commit `7f12dd5`, frozen. `new` starts as `old`; whoever repairs a rule changes `new` only.
use super::{Answer, Query, Rules, named, set, signature};
use crate::types::flags;
use rustc_middle::ty::TyCtxt;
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
        "shape" => shape(tcx, q.subject, true),
        "shape-by-fields" => shape(tcx, q.subject, false),
        _ => return None,
    })
}

fn shape(tcx: TyCtxt<'_>, name: &str, collections_are_data: bool) -> Answer {
    let d = named(tcx, name)[0].to_def_id();
    let of = |special| -> BTreeSet<_> {
        signature(tcx, d)
            .iter()
            .flat_map(|t| flags(tcx, *t, special))
            .collect()
    };
    let show = |f: BTreeSet<&'static str>| {
        if f.is_empty() {
            "kernel shape".to_owned()
        } else {
            format!("not kernel shape {}", set(f.into_iter()))
        }
    };
    let (read, literal) = (show(of(true)), show(of(false)));
    let n = tcx.generics_of(d).count();
    (
        if collections_are_data {
            read
        } else {
            literal.clone()
        },
        vec![
            format!("by the fields of every type, with no exception for the standard collections: {literal}"),
            format!("generic parameters that the signature's types do not show: {n}"),
        ],
    )
}
