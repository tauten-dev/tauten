//! Page 4, rule NV: what is a decision, and its outcome classes. Family `n`.
//!
//! `old` is the rules of commit `7f12dd5`, frozen. `new` is page 4 as it stands. The query is
//! `decision:function:roots`; without roots the function is taken as one the artifact reaches. `form:law` asks whether a
//! law determines the answer by its form.
use super::constructs::closure::Findings;
use super::{Answer, Query, Rules, named, signature};
use crate::graph::Graph;
use crate::types::{is_collection, is_std, parts, path, reachable};
use rustc_hir::def_id::DefId;
use rustc_hir::def::CtorKind;
use rustc_middle::mir::visit::{PlaceContext, Visitor};
use rustc_middle::mir::{
    BinOp, Body, Local, Location, Operand, ProjectionElem, RETURN_PLACE, Rvalue, StatementKind, TerminatorKind,
};
use rustc_middle::ty::{AdtDef, GenericArgsRef, Instance, Mutability, Ty, TyCtxt, TyKind, TypeVisitableExt, TypingEnv};
use rustc_span::{ExpnKind, MacroKind};
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

pub fn ask<'tcx>(tcx: TyCtxt<'tcx>, rules: Rules, q: &Query<'_>) -> Option<Answer> {
    match rules {
        Rules::Old => old(tcx, q),
        Rules::New => new(tcx, q),
    }
}

fn new(tcx: TyCtxt<'_>, q: &Query<'_>) -> Option<Answer> {
    Some(match q.rule {
        "decision" => owed(tcx, q.subject, &q.listed),
        "form" => form(tcx, q.subject),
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
    let (mut search, mut found, mut unknown) = (Search::default(), Below::default(), None);
    for (place, t) in &answer {
        match lends(tcx, *t) {
            Ok(false) => unknown = unknown.or(search.below(tcx, *t, &mut vec![]).and_then(|b| found.take(place, &*b)).err()),
            Ok(true) => {
                why.push(format!("{place}: has a mutable reference in it"));
                return ("outside the fragment: hands out a mutable reference".into(), why);
            }
            Err(e) => unknown = unknown.or(Some(e)),
        }
    }
    if let Some(e) = unknown {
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

/// What is found below one type: the positions with their choices, and the places where the search stopped. Each place is
/// written from that type on, so that one summary serves wherever the type stands.
#[derive(Default)]
struct Below {
    owed: Vec<(String, Vec<String>)>,
    boundary: Vec<(String, &'static str)>,
}

impl Below {
    /// What `part` has, at the place `at` of this type.
    fn take(&mut self, at: &str, part: &Below) -> Result<(), String> {
        if self.owed.len() + part.owed.len() > MANY || self.boundary.len() + part.boundary.len() > MANY {
            return Err(format!("more than {MANY} positions"));
        }
        self.owed.extend(part.owed.iter().map(|(p, v)| (format!("{at}{p}"), v.clone())));
        self.boundary.extend(part.boundary.iter().map(|(p, w)| (format!("{at}{p}"), *w)));
        Ok(())
    }
}

/// The search for the positions of a type. A type inside is opened once for each set of types that are open around it and
/// that it can come back to: nothing else decides what is found below it. That bounds the work. A type that can come back
/// has a place where the search stops, each of those counts against `MANY`, and every other type is opened once.
#[derive(Default)]
struct Search<'tcx> {
    done: HashMap<(Ty<'tcx>, Vec<Ty<'tcx>>), Rc<Below>>,
    inside: HashMap<Ty<'tcx>, Rc<HashSet<Ty<'tcx>>>>,
}

impl<'tcx> Search<'tcx> {
    /// Every `bool` and every enum on a way through the fields on which no type comes twice. `open` are the types on the way.
    fn below(&mut self, tcx: TyCtxt<'tcx>, ty: Ty<'tcx>, open: &mut Vec<Ty<'tcx>>) -> Result<Rc<Below>, String> {
        let inside = self.inside.entry(ty).or_insert_with(|| Rc::new(reachable(tcx, ty, true).into_iter().collect())).clone();
        let key = (ty, open.iter().filter(|t| inside.contains(t)).copied().collect::<Vec<_>>());
        if let Some(known) = self.done.get(&key) {
            return Ok(known.clone());
        }
        let mut found = Below::default();
        match ty.kind() {
            TyKind::Bool => found.owed.push((String::new(), vec!["false".into(), "true".into()])),
            TyKind::Ref(_, t, _) => found.take("", &*self.below(tcx, *t, open)?)?,
            TyKind::Tuple(ts) => {
                for (n, t) in ts.iter().enumerate() {
                    found.take(&format!(".{n}"), &*self.below(tcx, t, open)?)?;
                }
            }
            TyKind::Array(..) | TyKind::Slice(..) => found.boundary.push((String::new(), "a collection")),
            TyKind::Adt(adt, _) if adt.is_phantom_data() => {}
            TyKind::Adt(adt, args) if is_one_pointer(tcx, *adt) => found.take("", &*self.below(tcx, args.type_at(0), open)?)?,
            TyKind::Adt(adt, _) if is_collection(tcx, adt.did()) => found.boundary.push((String::new(), "a collection")),
            TyKind::Adt(..) if open.contains(&ty) => found.boundary.push((String::new(), "a type inside itself")),
            TyKind::Adt(adt, args) if !adt.is_union() => {
                // A type with one variant leaves nothing to choose.
                if adt.variants().len() > 1 {
                    found.owed.push((String::new(), adt.variants().iter().map(|v| v.name.to_string()).collect()));
                }
                open.push(ty);
                for (place, t) in fields(tcx, *adt, args, "") {
                    found.take(&place, &*self.below(tcx, t, open)?)?;
                }
                open.pop();
            }
            TyKind::Int(_) | TyKind::Uint(_) | TyKind::Float(_) | TyKind::Char | TyKind::Str | TyKind::Never => {}
            TyKind::RawPtr(..) | TyKind::Pat(..) | TyKind::FnDef(..) => {}
            _ => return Err(format!("cannot see into {ty}")),
        }
        let found = Rc::new(found);
        self.done.insert(key, found.clone());
        Ok(found)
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
        TyKind::Dynamic(..) | TyKind::Param(..) | TyKind::Alias(..) => Err(format!("{ty}: its `==` is not known")),
        _ => Ok(()),
    }
}

/// 4.4: is a law of the form `out == e(x)`, and is its `==` equality of values? The answer is the last parameter. The body
/// is read, and not the text: which `==` runs is what the compiler resolved.
fn form(tcx: TyCtxt<'_>, law: &str) -> Answer {
    let d = named(tcx, law)[0].to_def_id();
    let body = tcx.optimized_mir(d);
    let mut found = Findings::default();
    let answer = Local::from_usize(body.arg_count);
    let Some((a, b, by)) = compared(tcx, body) else {
        return ("not of the form".into(), vec!["what it returns is not the result of one `==`".into()]);
    };
    // Which operand is the answer, whole, and whether the other one depends on it.
    let whole = [&a, &b].map(|o| of_the_answer(body, o, answer));
    let free = [&a, &b].map(|o| !depends(body, o, answer));
    if !(whole[0] && free[1] || whole[1] && free[0]) {
        return ("not of the form".into(), vec!["it does not compare the whole answer with something made from the input".into()]);
    }
    let [left, right] = [&a, &b].map(|o| {
        let mut t = o.ty(&body.local_decls, tcx);
        while let TyKind::Ref(_, inner, _) = t.kind() {
            t = *inner;
        }
        tcx.erase_and_anonymize_regions(t)
    });
    if left != right {
        found.refuse("eq-of-another-type", format!("it compares `{left}` with `{right}`, by {by}"));
    } else if let Err(e) = equality(tcx, left, &mut HashSet::new()) {
        found.refuse("eq-of-values", e);
    }
    let (answer, mut why) = found.answer("of the form", "its `==` is not equality of values");
    why.push(format!("compares `{left}` by {by}"));
    (answer, why)
}

/// The two sides of the `==` whose result a body returns, and the function that compares them.
fn compared<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>) -> Option<(Operand<'tcx>, Operand<'tcx>, String)> {
    let mut all = vec![];
    for data in body.basic_blocks.iter() {
        for s in &data.statements {
            if let StatementKind::Assign(a) = &s.kind
                && a.0.local == RETURN_PLACE
            {
                all.push(match &a.1 {
                    Rvalue::BinaryOp(BinOp::Eq, o) => Some((o.0.clone(), o.1.clone(), "the language".to_owned())),
                    _ => None,
                });
            }
        }
        if let TerminatorKind::Call { func, args, destination, .. } = &data.terminator().kind
            && destination.local == RETURN_PLACE
        {
            let eq = tcx.associated_item_def_ids(tcx.lang_items().eq_trait()?)[0];
            let TyKind::FnDef(d, a) = func.ty(&body.local_decls, tcx).kind() else { return None };
            let a = tcx.erase_and_anonymize_regions(tcx.instantiate_bound_regions_with_erased(*a));
            let run = Instance::try_resolve(tcx, TypingEnv::post_analysis(tcx, body.source.def_id()), *d, a).ok()??;
            all.push((*d == eq).then(|| (args[0].node.clone(), args[1].node.clone(), path(tcx, run.def_id()))));
        }
    }
    if all.len() == 1 { all.pop()? } else { None }
}

/// Is this the whole answer: the parameter, through references only?
fn of_the_answer<'tcx>(body: &Body<'tcx>, o: &Operand<'tcx>, answer: Local) -> bool {
    let (mut at, mut seen) = (o.place(), HashSet::new());
    while let Some(p) = at {
        if !p.projection.iter().all(|e| e == ProjectionElem::Deref) || !seen.insert(p.local) {
            return false;
        }
        if p.local == answer {
            return true;
        }
        let assigned = body.basic_blocks.iter().flat_map(|d| &d.statements).filter_map(|s| match &s.kind {
            StatementKind::Assign(a) if a.0.local == p.local => Some(a),
            _ => None,
        });
        // Assigned once, and as a whole. A local that a call fills has no assignment here.
        at = match &assigned.collect::<Vec<_>>()[..] {
            [a] if a.0.as_local().is_some() => match &a.1 {
                Rvalue::Use(Operand::Copy(p) | Operand::Move(p), _) | Rvalue::Ref(_, _, p) | Rvalue::CopyForDeref(p) => Some(*p),
                _ => None,
            },
            _ => None,
        };
    }
    false
}

#[derive(Default)]
struct Mentions(Vec<Local>);
impl Visitor<'_> for Mentions {
    fn visit_local(&mut self, l: Local, _: PlaceContext, _: Location) { self.0.push(l); }
}

/// Can this depend on the answer, by any way through the body? Whatever stands in one statement or one call with something
/// that does, does: a call can write to what it is given, and a reference leads back to what it was taken from. The call
/// that compares is left out.
fn depends<'tcx>(body: &Body<'tcx>, o: &Operand<'tcx>, answer: Local) -> bool {
    let mut groups = vec![];
    for data in body.basic_blocks.iter() {
        for s in &data.statements {
            if let StatementKind::Assign(a) = &s.kind
                && a.0.local != RETURN_PLACE
            {
                let mut seen = Mentions(vec![a.0.local]);
                seen.visit_rvalue(&a.1, Location::START);
                groups.push(seen.0);
            }
        }
        if let TerminatorKind::Call { args, destination, .. } = &data.terminator().kind
            && destination.local != RETURN_PLACE
        {
            let mut seen = Mentions(vec![destination.local]);
            args.iter().for_each(|a| seen.visit_operand(&a.node, Location::START));
            groups.push(seen.0);
        }
    }
    let mut reached = HashSet::from([answer]);
    while let Some(g) = groups.iter().find(|g| g.iter().any(|l| reached.contains(l)) && !g.iter().all(|l| reached.contains(l))) {
        reached.extend(g);
    }
    o.place().is_some_and(|p| reached.contains(&p.local))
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
        // The page took every law of this form, whatever its `==` was.
        "form" => ("determined by its form".into(), vec![]),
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
