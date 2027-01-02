//! One module for each family of attacks, and what they share.
//!
//! Every module answers under two sets of rules: those of commit `7f12dd5`, which never change again, and the new
//! ones. A rule is found by asking each module in turn, so that a module can be changed without touching this file.
mod boundary;
mod constructs;
pub mod effects;
mod lemma;
mod nv;
mod obligations;
mod rule_i;

use crate::graph::Graph;
use crate::types::path;
use rustc_hir::def::DefKind;
use rustc_hir::def_id::{DefId, LocalDefId};
use rustc_middle::mir::{BasicBlock, Body};
use rustc_middle::ty::{Ty, TyCtxt};
use std::collections::BTreeSet;

pub type Answer = (String, Vec<String>);

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Rules {
    Old,
    New,
}

/// The column *query* of the attack tables: `rule:subject:a,b,c`.
pub struct Query<'a> {
    pub rule: &'a str,
    pub subject: &'a str,
    pub listed: Vec<&'a str>,
}

pub fn run(tcx: TyCtxt<'_>, rules: Rules, query: &str) -> Answer {
    let mut parts = query.split(':');
    let q = Query {
        rule: parts.next().unwrap(),
        subject: parts.next().unwrap_or(""),
        listed: parts.next().map(|l| l.split(',').collect()).unwrap_or_default(),
    };
    None.or_else(|| boundary::ask(tcx, rules, &q))
        .or_else(|| constructs::ask(tcx, rules, &q))
        .or_else(|| effects::ask(tcx, rules, &q))
        .or_else(|| lemma::ask(tcx, rules, &q))
        .or_else(|| nv::ask(tcx, rules, &q))
        .or_else(|| obligations::ask(tcx, rules, &q))
        .or_else(|| rule_i::ask(tcx, rules, &q))
        .unwrap_or_else(|| panic!("no rule {}", q.rule))
}

fn named(tcx: TyCtxt<'_>, name: &str) -> Vec<LocalDefId> {
    let is = |d: &LocalDefId| {
        matches!(
            tcx.def_kind(*d),
            DefKind::Fn | DefKind::AssocFn | DefKind::Const { .. } | DefKind::Static { .. }
        )
    };
    tcx.hir_body_owners()
        .filter(is)
        .filter(|d| tcx.item_name(d.to_def_id()).as_str() == name)
        .collect()
}

/// The compiled bodies to print: a name of the crate, or the full path of a function it reaches.
pub fn bodies_named<'tcx>(tcx: TyCtxt<'tcx>, name: &str) -> Vec<&'tcx Body<'tcx>> {
    if name.contains("::") {
        let g = Graph::new(tcx, Rules::Old);
        let found = g
            .order
            .iter()
            .find(|i| path(tcx, i.def_id()) == name && g.nodes[*i].body.is_some());
        return found.map(|i| tcx.instance_mir(i.def)).into_iter().collect();
    }
    named(tcx, name)
        .into_iter()
        .map(|d| match tcx.def_kind(d) {
            DefKind::Fn | DefKind::AssocFn => tcx.optimized_mir(d),
            _ => tcx.mir_for_ctfe(d),
        })
        .collect()
}

fn adt_named(tcx: TyCtxt<'_>, name: &str) -> DefId {
    let items = tcx.hir_crate_items(());
    let found = items.definitions().find(|d| {
        matches!(tcx.def_kind(*d), DefKind::Struct | DefKind::Enum | DefKind::Union)
            && tcx.item_name(d.to_def_id()).as_str() == name
    });
    found.unwrap_or_else(|| panic!("no type {name}")).to_def_id()
}

fn set(kinds: impl Iterator<Item = &'static str>) -> String {
    format!("{{{}}}", kinds.collect::<Vec<_>>().join(","))
}

pub fn signature<'tcx>(tcx: TyCtxt<'tcx>, d: DefId) -> Vec<Ty<'tcx>> {
    let sig = tcx.fn_sig(d).instantiate_identity().skip_norm_wip();
    let sig = tcx.instantiate_bound_regions_with_erased(sig);
    sig.inputs_and_output
        .iter()
        .map(|t| tcx.erase_and_anonymize_regions(t))
        .collect()
}

fn successors(body: &Body<'_>, from: BasicBlock) -> BTreeSet<BasicBlock> {
    let (mut seen, mut todo) = (
        BTreeSet::new(),
        body[from].terminator().successors().collect::<Vec<_>>(),
    );
    while let Some(b) = todo.pop() {
        if seen.insert(b) {
            todo.extend(body[b].terminator().successors());
        }
    }
    seen
}
