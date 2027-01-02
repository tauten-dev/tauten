//! Page 4, rule NV: what is a decision, and its outcome classes. Family `n`.
//!
//! `old` is the rules of commit `7f12dd5`, frozen. `new` is page 4 as it stands. The query is
//! `decision:function:roots`; without roots the function is taken as one the artifact reaches. `form:law` asks whether a
//! law determines the answer by its form.
use super::constructs::closure::{Findings, target};
use super::effects::fragment;
use super::{Answer, Query, Rules, named, signature};
use crate::graph::Graph;
use crate::step::{Look, Resolved, Step, Written, as_written, derived, is_collection, lang, one_of, refused};
use crate::types::path;
use rustc_hir::def::CtorKind;
use rustc_hir::def_id::DefId;
use rustc_middle::mir::visit::{PlaceContext, Visitor};
use rustc_middle::mir::{
    BinOp, Body, Local, Location, Operand, ProjectionElem, RETURN_PLACE, Rvalue, StatementKind, TerminatorKind,
};
use rustc_middle::ty::{Mutability, Ty, TyCtxt, TyKind};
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

/// A type with more positions inside than this is not answered for.
const MANY: usize = 1000;

/// 4.3 and 4.6: which outcomes are owed for a function, and at which positions of its answer.
fn owed(tcx: TyCtxt<'_>, name: &str, roots: &[&str]) -> Answer {
    let d = named(tcx, name)[0].to_def_id();
    if !roots.is_empty() {
        match reached(tcx, d, roots) {
            Ok(true) => {}
            Ok(false) => {
                let why = format!("no call leads from {} to it", roots.join(", "));
                return ("a statement: owes no law and no outcome".into(), vec![why]);
            }
            Err(e) => return ("unknown".into(), vec![e]),
        }
    }
    if derived(tcx, d) {
        return ("written by a standard derive: owes nothing".into(), vec![]);
    }
    // The answer: what is returned, and what each `&mut` parameter points to after the call.
    let step = Step::within(tcx, d, "positions");
    let types = match step.signature(d) {
        Ok(types) => types,
        Err(e) => return ("unknown".into(), vec![e]),
    };
    let (out, inputs) = types.split_last().unwrap();
    let mut answer = vec![("returned".to_owned(), *out)];
    for (n, t) in inputs.iter().enumerate() {
        if let TyKind::Ref(_, inner, Mutability::Mut) = t.kind() {
            answer.push((format!("argument {} after the call", n + 1), *inner));
        }
    }
    let mut why: Vec<String> = answer.iter().map(|(place, t)| format!("{place}: {t}")).collect();
    let (mut search, mut found, mut unknown) = (Search::new(step), Below::default(), None);
    for (place, t) in &answer {
        match lends(step, *t) {
            Ok(false) => unknown = unknown.or(search.below(*t, &mut vec![]).and_then(|b| found.take(place, &*b)).err()),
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
    // A type without `==` is no error, since no law can have the form.
    let equal = step.by("equality");
    let has_one = equal.written(lang(tcx.lang_items().eq_trait()), &[*out, *out]) != Ok(Written::Missing);
    if let Some(e) = has_one.then(|| equality(equal, *out).err()).flatten() {
        text += "; `==` of its answer is not equality of values";
        why.push(e);
    }
    (text, why)
}

/// Is the function one that the roots reach? The same graph as for effects.
fn reached(tcx: TyCtxt<'_>, d: DefId, roots: &[&str]) -> Resolved<bool> {
    let g = Graph::new(tcx);
    Step::within(tcx, d, "reach").or(g.whole(), ())?;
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
    Ok(seen.iter().any(|i| i.def_id() == d))
}

/// Can a mutable reference leave the function in a value of this type?
fn lends<'tcx>(step: Step<'tcx>, ty: Ty<'tcx>) -> Resolved<bool> {
    let found = step.walk(ty, |t| match t.kind() {
        TyKind::Ref(_, _, Mutability::Mut) => Ok(Look::Found(())),
        TyKind::Dynamic(..) | TyKind::Alias(..) | TyKind::Param(..) => Err(format!("cannot see into {t}")),
        _ => Ok(Look::Fields),
    });
    Ok(step.or(found, None)?.is_some())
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
    fn take(&mut self, at: &str, part: &Below) -> Resolved<()> {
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
struct Search<'tcx> {
    step: Step<'tcx>,
    done: HashMap<(Ty<'tcx>, Vec<Ty<'tcx>>), Rc<Below>>,
    inside: HashMap<Ty<'tcx>, Rc<HashSet<Ty<'tcx>>>>,
}

impl<'tcx> Search<'tcx> {
    fn new(step: Step<'tcx>) -> Self { Search { step, done: HashMap::new(), inside: HashMap::new() } }

    /// The types inside one; an error where they have no end, or one of them does not resolve.
    fn inside(&mut self, ty: Ty<'tcx>) -> Resolved<Rc<HashSet<Ty<'tcx>>>> {
        if let Some(known) = self.inside.get(&ty) {
            return Ok(known.clone());
        }
        let mut all = HashSet::new();
        self.step.walk(ty, |t| {
            all.insert(t);
            Ok(Look::<()>::Inside)
        })?;
        Ok(self.inside.entry(ty).or_insert(Rc::new(all)).clone())
    }

    /// Every `bool` and every enum on a way through the fields on which no type comes twice. `open` are the types on the way.
    fn below(&mut self, ty: Ty<'tcx>, open: &mut Vec<Ty<'tcx>>) -> Resolved<Rc<Below>> {
        let (step, tcx) = (self.step, self.step.tcx);
        let Some(inside) = step.or(self.inside(ty).map(Some), None)? else { return Ok(Rc::default()) };
        let key = (ty, open.iter().filter(|t| inside.contains(t)).copied().collect::<Vec<_>>());
        if let Some(known) = self.done.get(&key) {
            return Ok(known.clone());
        }
        let mut found = Below::default();
        match ty.kind() {
            TyKind::Bool => found.owed.push((String::new(), vec!["false".into(), "true".into()])),
            TyKind::Ref(_, t, _) => found.take("", &*self.below(*t, open)?)?,
            TyKind::Tuple(ts) => {
                for (n, t) in ts.iter().enumerate() {
                    found.take(&format!(".{n}"), &*self.below(t, open)?)?;
                }
            }
            TyKind::Array(..) | TyKind::Slice(..) => found.boundary.push((String::new(), "a collection")),
            TyKind::Adt(adt, _) if adt.is_phantom_data() => {}
            TyKind::Adt(adt, args) if one_of(tcx, *adt, ONE_POINTER) => found.take("", &*self.below(args.type_at(0), open)?)?,
            TyKind::Adt(adt, _) if is_collection(tcx, *adt) => found.boundary.push((String::new(), "a collection")),
            TyKind::Adt(..) if open.contains(&ty) => found.boundary.push((String::new(), "a type inside itself")),
            TyKind::Adt(adt, args) if !adt.is_union() => {
                // A type with one variant leaves nothing to choose.
                if adt.variants().len() > 1 {
                    found.owed.push((String::new(), adt.variants().iter().map(|v| v.name.to_string()).collect()));
                }
                open.push(ty);
                for (v, f, t) in step.fields(*adt, args)? {
                    let variant = if adt.is_enum() { format!(".{}", v.name) } else { String::new() };
                    let only = v.ctor_kind() == Some(CtorKind::Fn) && v.fields.len() == 1 && adt.is_enum();
                    let place = if only { variant } else { format!("{variant}.{}", f.name) };
                    found.take(&place, &*self.below(t, open)?)?;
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
const ONE_POINTER: &[&str] = &["std::boxed::Box", "std::rc::Rc", "std::sync::Arc"];
/// Types of the library, beside these and the collections, whose `==` is that of what they hold.
const EQUAL_BY_PARTS: &[&str] = &["std::option::Option", "std::result::Result", "std::cmp::Ordering", "std::marker::PhantomData"];

/// 4.4: the form `out == e(x)` fixes the answer only where `==` holds of equal values and of no others. Asked is the
/// implementation that runs for each type inside: it is the language's own except for floats, or the library's for a listed
/// type, or derived; and then the same is asked of each part. Whatever is none of these is refused.
fn equality<'tcx>(step: Step<'tcx>, ty: Ty<'tcx>) -> Resolved<()> {
    let tcx = step.tcx;
    let found = step.walk(ty, |t| -> Resolved<Look<'tcx, ()>> {
        match t.kind() {
            TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Uint(_) | TyKind::Str | TyKind::Never => Ok(Look::Leaf),
            TyKind::Float(_) => Err(format!("{t}: 0.0 == -0.0")),
            TyKind::Ref(..) | TyKind::Array(..) | TyKind::Slice(_) | TyKind::Tuple(_) => Ok(Look::Inside),
            TyKind::Adt(adt, args) => match step.written(lang(tcx.lang_items().eq_trait()), &[t, t])? {
                Written::Derived => Ok(Look::Inside),
                Written::Library if is_collection(tcx, *adt) || [ONE_POINTER, EQUAL_BY_PARTS].iter().any(|l| one_of(tcx, *adt, l)) => {
                    Ok(Look::Inside)
                }
                Written::Library => Ok(Look::Into(step.derived_in_library(lang(tcx.lang_items().eq_trait()), *adt, args)?)),
                Written::ByHand => Err(format!("{t}: its `==` is written by hand")),
                Written::Missing => refused("no-equality", Look::Leaf, || format!("{t}: it has no `==` with itself")),
            },
            _ => Err(format!("{t}: its `==` is not known")),
        }
    });
    step.or(found, None).map(|_| ())
}

/// 4.4: is a law of the form `out == e(x)`, and is its `==` equality of values? The answer is the last parameter. The body
/// is read, and not the text: which `==` runs, and with which two types, is what the compiler resolved.
fn form(tcx: TyCtxt<'_>, law: &str) -> Answer {
    let d = named(tcx, law)[0].to_def_id();
    let body = tcx.optimized_mir(d);
    let step = Step::within(tcx, d, "equality");
    let mut found = Findings::default();
    let answer = Local::from_usize(body.arg_count);
    let Some(c) = compared(step, body) else {
        return ("not of the form".into(), vec!["what it returns is not the result of one `==`".into()]);
    };
    // Which operand is the answer, whole, and whether the other one depends on it.
    let whole = [&c.a, &c.b].map(|o| of_the_answer(body, o, answer));
    let free = [&c.a, &c.b].map(|o| !depends(body, o, answer));
    if !(whole[0] && free[1] || whole[1] && free[0]) {
        return ("not of the form".into(), vec!["it does not compare the whole answer with something made from the input".into()]);
    }
    for why in not_computed(body, answer) {
        found.refuse("dependence", why);
    }
    // What a law puts away, it can take out again. No statement leads from the one to the other.
    let kinds = fragment::judge(tcx, as_written(tcx, d)).kinds;
    if let Some((k, why)) = kinds.iter().find(|(k, _)| !matches!(**k, "panic" | "loops")) {
        found.refuse("law-effect", format!("the law has the effect `{k}`: {why}"));
    }
    match c.types {
        // The library compares two references by what they refer to, with the `==` of these two types.
        Ok((mut left, mut right)) => {
            while let (TyKind::Ref(_, a, _), TyKind::Ref(_, b, _)) = (left.kind(), right.kind()) {
                (left, right) = (*a, *b);
            }
            if left != right {
                found.refuse("eq-of-another-type", format!("it compares `{left}` with `{right}`, by {}", c.by));
            } else if let Err(e) = equality(step, left) {
                found.refuse("eq-of-values", e);
            }
            found.why.insert(format!("compares `{left}` by {}", c.by));
        }
        Err(e) => found.refuse("eq-of-values", e),
    }
    found.answer("of the form", "not determined by its form")
}

/// The `==` whose result a body returns: its two sides, their types as the implementation has them, and who compares.
struct Compared<'tcx> {
    a: Operand<'tcx>,
    b: Operand<'tcx>,
    types: Resolved<(Ty<'tcx>, Ty<'tcx>)>,
    by: String,
}

fn compared<'tcx>(step: Step<'tcx>, body: &Body<'tcx>) -> Option<Compared<'tcx>> {
    let tcx = step.tcx;
    let mut all = vec![];
    for data in body.basic_blocks.iter() {
        for s in &data.statements {
            if let StatementKind::Assign(a) = &s.kind
                && a.0.local == RETURN_PLACE
            {
                all.push(match &a.1 {
                    Rvalue::BinaryOp(BinOp::Eq, o) => {
                        let types = step.of(body, &o.0).and_then(|a| Ok((a, step.of(body, &o.1)?)));
                        Some(Compared { a: o.0.clone(), b: o.1.clone(), types, by: "the language".to_owned() })
                    }
                    _ => None,
                });
            }
        }
        if let TerminatorKind::Call { func, args, destination, .. } = &data.terminator().kind
            && destination.local == RETURN_PLACE
        {
            let eq = tcx.associated_item_def_ids(lang(tcx.lang_items().eq_trait()))[0];
            let (d, a) = target(tcx, body, func)?;
            all.push((d == eq).then(|| {
                let run = step.code(d, a);
                let by = run.as_ref().map_or_else(|e| e.clone(), |i| path(tcx, i.def_id()));
                let types = run.and_then(|_| Ok((step.normal(a.type_at(0))?, step.normal(a.type_at(1))?)));
                Compared { a: args[0].node.clone(), b: args[1].node.clone(), types, by }
            }));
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

/// Where the dependence is not computed. A branch on the answer chooses what runs after it, and no assignment shows that. A law
/// of the form needs none, so every one is refused, and no set of blocks has to be found that would be right. The same for an
/// ending of a block that is on no list.
fn not_computed(body: &Body<'_>, answer: Local) -> Vec<String> {
    let mut all = vec![];
    for (b, data) in body.basic_blocks.iter_enumerated() {
        let kind = &data.terminator().kind;
        match kind {
            TerminatorKind::SwitchInt { discr, .. } if depends(body, discr, answer) => all.push(format!("{b:?}: a branch on the answer")),
            TerminatorKind::SwitchInt { .. }
            | TerminatorKind::Goto { .. }
            | TerminatorKind::Call { .. }
            | TerminatorKind::Drop { .. }
            // What does not hold here ends the law, and then it has not accepted the answer.
            | TerminatorKind::Assert { .. }
            | TerminatorKind::Return
            | TerminatorKind::Unreachable
            | TerminatorKind::UnwindResume
            | TerminatorKind::UnwindTerminate(_) => {}
            _ => all.push(format!("{b:?}: {} is not followed", crate::variants::terminator(kind))),
        }
    }
    all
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
