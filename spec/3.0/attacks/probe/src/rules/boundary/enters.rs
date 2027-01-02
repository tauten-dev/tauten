//! Page 3, Rule B under the new rules: where a value enters the checked program from outside, its type is a named one.
//!
//! Outside is: the payload of a command or an event of a kernel, the answer of a capability that the product wrote, a type
//! that is read from bytes, and the signature of a function that a crate nobody checks can call. The last depends on
//! whether the crate is published, which Cargo knows and the compiler does not; the query says it.
use crate::rules::constructs::closure::{Findings, bodies, is_library, is_refined, stands, written_by_library};
use crate::rules::{Answer, signature};
use crate::step::{Look, Step, library, one_of};
use crate::types::path;
use rustc_hir::def::DefKind;
use rustc_hir::def_id::{DefId, LocalDefId};
use rustc_middle::mir::{Operand, TerminatorKind};
use rustc_middle::ty::{Ty, TyCtxt, TyKind};

/// Traits of the standard library whose functions bring no value of the product's in: they print, hash or compare one.
const STANDARD: &[&str] = &[
    "std::clone::Clone",
    "std::fmt::Debug",
    "std::fmt::Display",
    "std::ops::Drop",
    "std::cmp::Eq",
    "std::hash::Hash",
    "std::cmp::Ord",
    "std::cmp::PartialEq",
    "std::cmp::PartialOrd",
];

pub fn named(tcx: TyCtxt<'_>, published: bool) -> Answer {
    let mut positions: Vec<(&'static str, String, DefId, Ty<'_>)> = vec![];
    for (tr, impls) in tcx.all_local_trait_impls(()) {
        if !is_library(tcx, *tr) {
            continue;
        }
        for item in impls.iter().flat_map(|i| tcx.associated_items(i.to_def_id()).in_definition_order()) {
            if !item.is_type() {
                continue;
            }
            let condition = match (tcx.item_name(*tr).as_str(), item.name().as_str()) {
                ("Kernel", "Command") => "command",
                ("Kernel", "Event") => "event",
                ("Capability", "Answer") => "answer",
                _ => continue,
            };
            positions.push((condition, path(tcx, item.def_id), item.def_id, tcx.type_of(item.def_id).instantiate_identity().skip_norm_wip()));
        }
    }
    for (d, _, body) in bodies(tcx) {
        for data in body.basic_blocks.iter() {
            let TerminatorKind::Call { func, args, .. } = &data.terminator().kind else { continue };
            for o in std::iter::once(func).chain(args.iter().map(|a| &a.node)) {
                if let Operand::Constant(c) = o
                    && let TyKind::FnDef(f, a) = c.const_.ty().kind()
                    && is_library(tcx, *f)
                    && tcx.item_name(*f).as_str() == "read_from"
                {
                    let a = tcx.instantiate_bound_regions_with_erased(*a);
                    positions.extend(a.types().map(|t| ("read", path(tcx, d.to_def_id()), d.to_def_id(), t)));
                }
            }
        }
    }
    if published {
        let functions = tcx.hir_crate_items(()).definitions().filter(|d| matches!(tcx.def_kind(*d), DefKind::Fn | DefKind::AssocFn));
        for d in functions.filter(|d| callable_from_outside(tcx, *d)) {
            let d = d.to_def_id();
            positions.extend(signature(tcx, d).into_iter().map(|t| ("entry-point", path(tcx, d), d, t)));
        }
    }
    let (all, mut bare, mut found) = (positions.len(), 0, Findings::default());
    for (condition, place, d, ty) in positions {
        if let Some(why) = bare_part(Step::within(tcx, d, "enters"), ty) {
            bare += 1;
            found.refuse(condition, format!("{place}: `{ty}`: {why}"));
        }
    }
    let holds = if all == 0 { "nothing enters here".to_owned() } else { format!("named at all {all} positions") };
    found.answer(&holds, &format!("bare at {bare} of {all} positions"))
}

fn callable_from_outside(tcx: TyCtxt<'_>, d: LocalDefId) -> bool {
    if !tcx.effective_visibilities(()).is_exported(d) {
        return false;
    }
    let d = d.to_def_id();
    let standard = tcx.trait_impl_of_assoc(d).map(|i| tcx.impl_trait_id(i));
    if standard.is_some_and(|t| library(tcx, t) && STANDARD.contains(&path(tcx, t).as_str())) && stands("standard-trait") {
        return false;
    }
    !(written_by_library(tcx, d) && stands("generated"))
}

/// The first part of a type that is a raw value: a number, a character, text, a collection, or something unknown.
fn bare_part<'tcx>(step: Step<'tcx>, ty: Ty<'tcx>) -> Option<String> {
    const HOLDS_ONE: &[&str] = &["std::option::Option", "std::result::Result", "std::boxed::Box"];
    let tcx = step.tcx;
    let named = |d: DefId| (is_library(tcx, d) && stands("library-type")) || (is_refined(tcx, d) && stands("refined-type"));
    let bare = step.walk(ty, |t| {
        Ok(match t.kind() {
            TyKind::Bool | TyKind::Never => Look::Leaf,
            TyKind::Tuple(_) | TyKind::Ref(..) => Look::Inside,
            TyKind::Adt(a, _) if named(a.did()) => Look::Leaf,
            TyKind::Adt(a, _) if !library(tcx, a.did()) || one_of(tcx, *a, HOLDS_ONE) => Look::Listed,
            _ => Look::Found(format!("has a bare `{t}`")),
        })
    });
    step.or(bare, None).unwrap_or_else(Some)
}
