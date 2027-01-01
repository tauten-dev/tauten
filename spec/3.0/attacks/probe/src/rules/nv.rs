//! Page 4, rule NV: what is a decision, and its outcome classes. Family `n`.
//!
//! `old` is the rules of commit `7f12dd5`, frozen. `new` is page 4 as it stands. The query is
//! `decision:function:roots`; without roots the function is taken as one the artifact reaches.
use super::{Answer, Query, Rules, named, signature};
use crate::graph::Graph;
use crate::types::{is_collection, is_std, parts};
use rustc_hir::def_id::DefId;
use rustc_hir::def::CtorKind;
use rustc_middle::ty::{AdtDef, GenericArgsRef, Mutability, Ty, TyCtxt, TyKind, TypeVisitableExt};
use rustc_span::{ExpnKind, MacroKind};
use std::collections::HashSet;

pub fn ask<'tcx>(tcx: TyCtxt<'tcx>, rules: Rules, q: &Query<'_>) -> Option<Answer> {
    match rules {
        Rules::Old => old(tcx, q),
        Rules::New => new(tcx, q),
    }
}

fn new(tcx: TyCtxt<'_>, q: &Query<'_>) -> Option<Answer> {
    Some(match q.rule {
        "decision" => owed(tcx, q.subject, &q.listed),
        _ => return None,
    })
}

/// A type with more types or positions inside than this is not answered for.
const MANY: usize = 1000;

/// 4.3 and 4.6: which outcomes are owed for a function, and at which positions of its answer.
fn owed(tcx: TyCtxt<'_>, name: &str, roots: &[&str]) -> Answer {
    let d = named(tcx, name)[0].to_def_id();
    if !roots.is_empty() && !reached(tcx, d, roots) {
        let why = format!("no call leads from {} to it", roots.join(", "));
        return ("a statement: owes no law and no outcome".into(), vec![why]);
    }
    if standard_derive(tcx, d) {
        return ("written by a standard derive: owes nothing".into(), vec![]);
    }
    // The answer: what is returned, and what each `&mut` parameter points to after the call.
    let types = signature(tcx, d);
    let (out, inputs) = types.split_last().unwrap();
    let mut answer = vec![("returned".to_owned(), *out)];
    for (n, t) in inputs.iter().enumerate() {
        if let TyKind::Ref(_, inner, Mutability::Mut) = t.kind() {
            answer.push((format!("argument {} after the call", n + 1), *inner));
        }
    }
    let mut why: Vec<String> = answer.iter().map(|(place, t)| format!("{place}: {t}")).collect();
    let mut found = Positions::default();
    for (place, t) in &answer {
        match lends(tcx, *t) {
            Ok(false) => found.walk(tcx, *t, place.clone(), &mut vec![]),
            Ok(true) => {
                why.push(format!("{place}: has a mutable reference in it"));
                return ("outside the fragment: hands out a mutable reference".into(), why);
            }
            Err(e) => found.unknown = Some(e),
        }
    }
    if let Some(e) = found.unknown {
        why.push(e);
        return ("unknown".into(), why);
    }
    let count: usize = found.owed.iter().map(|(_, values)| values.len()).sum();
    why.extend(found.owed.iter().map(|(place, values)| format!("owed at {place}: {}", values.join(", "))));
    why.extend(found.boundary.iter().map(|(place, what)| format!("not asked below {place}: {what}")));
    let mut text = if count == 0 { "owes no outcome".to_owned() } else { format!("owes {count} outcomes") };
    if let Err(e) = equality(tcx, *out, &mut HashSet::new()) {
        text += "; `==` of its answer is not equality of values";
        why.push(e);
    }
    (text, why)
}

/// Is the function one that the roots reach? The same graph as for effects.
fn reached(tcx: TyCtxt<'_>, d: DefId, roots: &[&str]) -> bool {
    let g = Graph::new(tcx);
    let roots: Vec<DefId> = roots.iter().flat_map(|r| named(tcx, r)).map(|r| r.to_def_id()).collect();
    let mut todo: Vec<_> = g.order.iter().filter(|i| roots.contains(&i.def_id())).copied().collect();
    assert!(!todo.is_empty(), "no root");
    let mut seen = HashSet::new();
    while let Some(i) = todo.pop() {
        if seen.insert(i) {
            let node = &g.nodes[&i];
            todo.extend(node.calls.iter().map(|c| c.1).chain(node.reify.iter().map(|r| r.0)));
        }
    }
    seen.iter().any(|i| i.def_id() == d)
}

/// The compiler's own record of the expansion, and not the attribute `automatically_derived`, which anybody can write.
fn standard_derive(tcx: TyCtxt<'_>, d: DefId) -> bool {
    let expansion = tcx.def_span(d).ctxt().outer_expn_data();
    matches!(expansion.kind, ExpnKind::Macro(MacroKind::Derive, _))
        && expansion.macro_def_id.is_some_and(|m| is_std(tcx, m))
}

/// Can a mutable reference leave the function in a value of this type?
fn lends<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> Result<bool, String> {
    let (mut seen, mut todo) = (HashSet::new(), vec![ty]);
    while let Some(t) = todo.pop() {
        match t.kind() {
            TyKind::Ref(_, _, Mutability::Mut) => return Ok(true),
            TyKind::Dynamic(..) | TyKind::Alias(..) | TyKind::Param(..) => return Err(format!("cannot see into {t}")),
            _ => {}
        }
        if seen.insert(t) {
            todo.extend(parts(tcx, t, true));
        }
        if seen.len() > MANY {
            return Err(format!("more than {MANY} types inside {ty}"));
        }
    }
    Ok(false)
}

#[derive(Default)]
struct Positions {
    owed: Vec<(String, Vec<String>)>,
    boundary: Vec<(String, &'static str)>,
    unknown: Option<String>,
}

impl Positions {
    /// Every `bool` and every enum on a way through the fields on which no type comes twice. `open` are the types on the way.
    fn walk<'tcx>(&mut self, tcx: TyCtxt<'tcx>, ty: Ty<'tcx>, place: String, open: &mut Vec<Ty<'tcx>>) {
        if self.unknown.is_some() {
            return;
        }
        if self.owed.len() > MANY || open.len() > MANY {
            self.unknown = Some(format!("more than {MANY} positions"));
            return;
        }
        match ty.kind() {
            TyKind::Bool => self.owed.push((place, vec!["false".into(), "true".into()])),
            TyKind::Ref(_, t, _) => self.walk(tcx, *t, place, open),
            TyKind::Tuple(ts) => {
                for (n, t) in ts.iter().enumerate() {
                    self.walk(tcx, t, format!("{place}.{n}"), open);
                }
            }
            TyKind::Array(..) | TyKind::Slice(..) => self.boundary.push((place, "a collection")),
            TyKind::Adt(adt, _) if adt.is_phantom_data() => {}
            TyKind::Adt(adt, args) if is_one_pointer(tcx, *adt) => self.walk(tcx, args.type_at(0), place, open),
            TyKind::Adt(adt, _) if is_collection(tcx, adt.did()) => self.boundary.push((place, "a collection")),
            TyKind::Adt(..) if open.contains(&ty) => self.boundary.push((place, "a type inside itself")),
            TyKind::Adt(adt, args) if !adt.is_union() => {
                // A type with one variant leaves nothing to choose.
                if adt.variants().len() > 1 {
                    self.owed.push((place.clone(), adt.variants().iter().map(|v| v.name.to_string()).collect()));
                }
                open.push(ty);
                for (place, t) in fields(tcx, *adt, args, &place) {
                    self.walk(tcx, t, place, open);
                }
                open.pop();
            }
            TyKind::Int(_) | TyKind::Uint(_) | TyKind::Float(_) | TyKind::Char | TyKind::Str | TyKind::Never => {}
            TyKind::RawPtr(..) | TyKind::Pat(..) | TyKind::FnDef(..) => {}
            _ => self.unknown = Some(format!("cannot see into {ty}")),
        }
    }
}

/// A pointer to exactly one value: the value is looked at, and not the pointer.
fn is_one_pointer(tcx: TyCtxt<'_>, adt: AdtDef<'_>) -> bool {
    adt.is_box() || is_std(tcx, adt.did()) && matches!(tcx.item_name(adt.did()).as_str(), "Rc" | "Arc")
}

fn fields<'tcx>(
    tcx: TyCtxt<'tcx>, adt: AdtDef<'tcx>, args: GenericArgsRef<'tcx>, place: &str,
) -> Vec<(String, Ty<'tcx>)> {
    let mut all = vec![];
    for v in adt.variants() {
        let variant = if adt.is_enum() { format!("{place}.{}", v.name) } else { place.to_owned() };
        for f in &v.fields {
            let declared = f.ty(tcx, args).skip_norm_wip();
            let t = if declared.has_param() { declared } else { normal(tcx, declared) };
            let only = v.ctor_kind() == Some(CtorKind::Fn) && v.fields.len() == 1 && adt.is_enum();
            all.push((if only { variant.clone() } else { format!("{variant}.{}", f.name) }, t));
        }
    }
    all
}

fn normal<'tcx>(tcx: TyCtxt<'tcx>, t: Ty<'tcx>) -> Ty<'tcx> {
    use rustc_middle::ty::{TypingEnv, Unnormalized};
    tcx.normalize_erasing_regions(TypingEnv::fully_monomorphized(), Unnormalized::new_wip(t))
}

/// 4.4: the form `out == e(x)` fixes the answer only where `==` holds of equal values and of no others: for the
/// language's own types except floats, and for a type whose `==` is derived, if it is so for every field. An error says
/// why not. A type without `==` is no error, since no law can have the form.
fn equality<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>, seen: &mut HashSet<Ty<'tcx>>) -> Result<(), String> {
    if !seen.insert(ty) {
        return Ok(());
    }
    match ty.kind() {
        TyKind::Float(_) => Err(format!("{ty}: 0.0 == -0.0")),
        TyKind::Ref(_, t, _) | TyKind::Array(t, _) | TyKind::Slice(t) => equality(tcx, *t, seen),
        TyKind::Tuple(ts) => ts.iter().try_for_each(|t| equality(tcx, t, seen)),
        TyKind::Adt(adt, args) => {
            let known = is_collection(tcx, adt.did())
                || is_one_pointer(tcx, *adt)
                || is_std(tcx, adt.did())
                    && matches!(tcx.item_name(adt.did()).as_str(), "Option" | "Result" | "Ordering");
            if known {
                return args.types().filter(|t| !is_std_state(tcx, *t)).try_for_each(|t| equality(tcx, t, seen));
            }
            let eq = tcx.lang_items().eq_trait().expect("PartialEq");
            let same = |i: &DefId| {
                let other = tcx.impl_trait_ref(*i).instantiate_identity().skip_norm_wip().args.type_at(1);
                other.ty_adt_def() == Some(*adt)
            };
            let Some(written) = tcx.non_blanket_impls_for_ty(eq, ty).find(same) else { return Ok(()) };
            if !standard_derive(tcx, written) {
                return Err(format!("{ty}: its `==` is written by hand"));
            }
            fields(tcx, *adt, args, "").into_iter().try_for_each(|(_, t)| equality(tcx, t, seen))
        }
        _ => Ok(()),
    }
}

/// The allocator and the hasher of a collection hold no part of its value.
fn is_std_state<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> bool {
    ty.ty_adt_def().is_some_and(|a| {
        is_std(tcx, a.did()) && matches!(tcx.item_name(a.did()).as_str(), "RandomState" | "Global")
    })
}

fn old(tcx: TyCtxt<'_>, q: &Query<'_>) -> Option<Answer> {
    Some(match q.rule {
        "decision" => decision(tcx, q.subject),
        _ => return None,
    })
}

/// Page 4, 4.3, as it was: a decision is a function whose return type has finitely many outcome classes.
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
