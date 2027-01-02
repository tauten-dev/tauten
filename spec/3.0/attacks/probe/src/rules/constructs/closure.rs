//! Page 3, 3.1 and 3.3 under the new rules: every body of the crate that makes a T, or changes one through a field, is
//! one of the construct's own functions; and while one of these has a T open, nothing else can see it or stop it.
//!
//! A T has private fields, so only bodies of its own crate can do either. Each is read as written, before any type
//! argument is filled in: functions, closures, constants, statics, and the values that the compiler promotes.
use crate::rules::effects::fragment;
use crate::rules::{Answer, adt_named};
use crate::types::{is_std, parts, path, reachable};
use rustc_hir::def::DefKind;
use rustc_hir::def_id::{DefId, LocalDefId};
use rustc_hir::intravisit::{self, Visitor};
use rustc_middle::mir::{
    AggregateKind, AssertKind, BasicBlock, Body, BorrowKind, Operand, Place, ProjectionElem, Rvalue, StatementKind, Terminator,
    TerminatorKind,
};
use rustc_middle::ty::{self, GenericArgsRef, Instance, Ty, TyCtxt, TyKind, TypeVisitableExt, TypingEnv};
use rustc_span::{ExpnKind, MacroKind, Span};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::sync::LazyLock;

/// `attacks/conditions.tsv`: the conditions of page 3, and whether each refuses or allows.
static CONDITIONS: LazyLock<HashMap<&str, bool>> = LazyLock::new(|| {
    let lines = include_str!("../../../../conditions.tsv").lines().filter(|l| !l.starts_with("# ") && !l.is_empty());
    lines.map(|l| l.split('\t').collect::<Vec<_>>()).map(|c| (c[0], c[2] == "refuses")).collect()
});

/// Does this condition stand? Always, except while `conditions.sh` looks at what happens without it.
pub fn stands(name: &str) -> bool {
    let refuses = *CONDITIONS.get(name).unwrap_or_else(|| panic!("conditions.tsv has no line `{name}`"));
    !fragment::turned("condition", name, refuses)
}

/// What a rule found: the conditions that fail, each with the places.
#[derive(Default)]
pub struct Findings {
    failed: BTreeSet<String>,
    pub why: BTreeSet<String>,
}

impl Findings {
    pub fn refuse(&mut self, condition: &'static str, why: String) {
        if stands(condition) {
            self.failed.insert(condition.to_owned());
            self.why.insert(format!("{condition}: {why}"));
        }
    }

    /// The same for one line of a list: the answer names it, so that no line hides behind another.
    pub fn refuse_line(&mut self, condition: &'static str, line: &str, why: String) {
        if stands(condition) {
            self.failed.insert(format!("{condition} {line}"));
            self.why.insert(format!("{condition}: {why}"));
        }
    }

    /// The answer names what failed. Only when `conditions.sh` asks whether a condition matters does it not: there one
    /// counts if without it the program would pass, and not if its name would be missing.
    pub fn answer(self, holds: &str, fails: &str) -> Answer {
        let bare = std::env::var_os("ATTACKS_LINES").is_some();
        let failed: Vec<_> = self.failed.iter().filter(|f| !bare || f.contains(' ')).cloned().collect();
        if bare && !self.failed.is_empty() && failed.is_empty() {
            return (fails.to_owned(), vec![]);
        }
        let answer = if failed.is_empty() { holds.to_owned() } else { format!("{fails}: {}", failed.join(", ")) };
        (answer, self.why.into_iter().collect())
    }
}

/// Every body of the crate, with what it is the body of.
pub fn bodies<'tcx>(tcx: TyCtxt<'tcx>) -> Vec<(LocalDefId, &'static str, &'tcx Body<'tcx>)> {
    let mut all = vec![];
    for d in tcx.hir_body_owners() {
        match tcx.def_kind(d) {
            DefKind::Fn | DefKind::AssocFn => all.push((d, "function", tcx.optimized_mir(d))),
            DefKind::Closure => all.push((d, "closure", tcx.optimized_mir(d))),
            _ => all.push((d, "constant", tcx.mir_for_ctfe(d))),
        }
        all.extend(tcx.promoted_mir(d).iter().map(|b| (d, "promoted value", b)));
    }
    all
}

/// Was this written by a macro of the library? The compiler keeps which macro each token came from.
pub fn written_by_library(tcx: TyCtxt<'_>, d: DefId) -> bool {
    let by = tcx.def_span(d).ctxt().outer_expn_data().macro_def_id;
    by.is_some_and(|m| is_library(tcx, m) && tcx.item_name(m).as_str() == "refined")
}

/// The library of the design. In the tool it is the package that the checker was built with.
pub fn is_library(tcx: TyCtxt<'_>, d: DefId) -> bool { tcx.crate_name(d.krate).as_str() == "stand_ins" }

/// The type an inherent function belongs to.
pub fn owner(tcx: TyCtxt<'_>, d: DefId) -> Option<DefId> {
    let i = tcx.inherent_impl_of_assoc(d)?;
    tcx.type_of(i).instantiate_identity().skip_norm_wip().ty_adt_def().map(|a| a.did())
}

/// The hand-written implementation of the library's marker makes a type a subject; it vouches for nothing.
pub fn is_refined(tcx: TyCtxt<'_>, t: DefId) -> bool { !refined_impls(tcx, t).is_empty() }

fn refined_impls(tcx: TyCtxt<'_>, t: DefId) -> Vec<DefId> {
    let all = tcx.all_local_trait_impls(()).iter();
    let marker = all.filter(|(tr, _)| is_library(tcx, **tr) && tcx.item_name(**tr).as_str() == "Refined");
    let of_t = |i: &&LocalDefId| {
        let ty = tcx.type_of(**i).instantiate_identity().skip_norm_wip();
        ty.ty_adt_def().is_some_and(|a| a.did() == t)
    };
    marker.flat_map(|(_, i)| i).filter(of_t).map(|i| i.to_def_id()).collect()
}

/// Did a derive of the standard library write this function? By the compiler's record of the expansion, and not by the
/// attribute `automatically_derived`, which anybody can write.
pub fn derived(tcx: TyCtxt<'_>, d: DefId) -> bool {
    let expansion = tcx.def_span(d).ctxt().outer_expn_data();
    let derive = matches!(expansion.kind, ExpnKind::Macro(MacroKind::Derive, _));
    derive && expansion.macro_def_id.is_some_and(|m| is_std(tcx, m))
}

/// The first `unsafe` that the crate itself writes. What a macro of the standard library writes is that library's.
struct Unsafe<'tcx> {
    tcx: TyCtxt<'tcx>,
    found: Option<Span>,
}
impl<'tcx> Unsafe<'tcx> {
    fn see(&mut self, span: Span) {
        let by = span.ctxt().outer_expn_data().macro_def_id;
        if !by.is_some_and(|m| is_std(self.tcx, m)) {
            self.found.get_or_insert(span);
        }
    }
}
impl<'tcx> Visitor<'tcx> for Unsafe<'tcx> {
    fn visit_block(&mut self, b: &'tcx rustc_hir::Block<'tcx>) {
        if matches!(b.rules, rustc_hir::BlockCheckMode::UnsafeBlock(rustc_hir::UnsafeSource::UserProvided)) {
            self.see(b.span);
        }
        intravisit::walk_block(self, b);
    }
}
pub fn no_unsafe(tcx: TyCtxt<'_>, found: &mut Findings) {
    let mut v = Unsafe { tcx, found: None };
    for d in tcx.hir_body_owners() {
        let of_function = matches!(tcx.def_kind(d), DefKind::Fn | DefKind::AssocFn);
        if of_function && tcx.fn_sig(d).skip_binder().safety().is_unsafe() {
            v.see(tcx.def_span(d));
        }
        v.visit_expr(tcx.hir_body_owned_by(d).value);
    }
    for i in tcx.all_local_trait_impls(()).values().flatten() {
        if tcx.impl_trait_header(*i).safety.is_unsafe() {
            v.see(tcx.def_span(*i));
        }
    }
    if let Some(s) = v.found {
        found.refuse("no-unsafe", tcx.sess.source_map().span_to_diagnostic_string(s));
    }
}

/// How a body makes a T or changes one.
struct Row {
    condition: &'static str,
    block: BasicBlock,
    /// It is the last thing the block does, so what follows is in the next ones.
    at_end: bool,
}

fn is(t: DefId, ty: Ty<'_>) -> bool { ty.ty_adt_def().is_some_and(|a| a.did() == t) }

/// The function that builds a tuple struct T, used as a value: `.map(UserPort)`.
fn constructor_of(tcx: TyCtxt<'_>, t: DefId, o: &Operand<'_>) -> bool {
    let Operand::Constant(c) = o else { return false };
    let TyKind::FnDef(d, _) = c.const_.ty().kind() else { return false };
    matches!(tcx.def_kind(*d), DefKind::Ctor(..)) && {
        let parent = tcx.parent(*d);
        parent == t || tcx.parent(parent) == t
    }
}

fn operands<'a, 'tcx>(r: &'a Rvalue<'tcx>) -> Vec<&'a Operand<'tcx>> {
    match r {
        Rvalue::Use(o, _) | Rvalue::Repeat(o, _) | Rvalue::UnaryOp(_, o) | Rvalue::Cast(_, o, _) => vec![o],
        Rvalue::WrapUnsafeBinder(o, _) => vec![o],
        Rvalue::BinaryOp(_, o) => vec![&o.0, &o.1],
        Rvalue::Aggregate(_, os) => os.iter().collect(),
        _ => vec![],
    }
}

fn rows<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>, t: DefId) -> Vec<Row> {
    // Any T on the way to the place counts, and not only the one that has the last field.
    let through = |p: &Place<'tcx>| {
        p.iter_projections().any(|(b, e)| matches!(e, ProjectionElem::Field(..)) && is(t, b.ty(&body.local_decls, tcx).ty))
    };
    let mut rows = vec![];
    for (block, data) in body.basic_blocks.iter_enumerated() {
        let mut row = |condition, at_end| rows.push(Row { condition, block, at_end });
        for s in &data.statements {
            let StatementKind::Assign(a) = &s.kind else { continue };
            if through(&a.0) {
                row("written", false);
            }
            match &a.1 {
                Rvalue::Aggregate(k, _) if matches!(**k, AggregateKind::Adt(d, ..) if d == t) => row("made", false),
                Rvalue::Ref(_, BorrowKind::Mut { .. }, p) if through(p) => row("lent", false),
                r if operands(r).into_iter().any(|o| constructor_of(tcx, t, o)) => row("constructor", false),
                _ => {}
            }
        }
        if let TerminatorKind::Call { func, args, destination, .. } = &data.terminator().kind {
            if through(destination) {
                row("written", true);
            }
            if constructor_of(tcx, t, func) || args.iter().any(|a| constructor_of(tcx, t, &a.node)) {
                row("constructor", true);
            }
        }
    }
    rows
}

/// A call's function with the arguments of its type, if it is known.
pub fn target<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>, func: &Operand<'tcx>) -> Option<(DefId, GenericArgsRef<'tcx>)> {
    match func.ty(&body.local_decls, tcx).kind() {
        TyKind::FnDef(d, a) => {
            Some((*d, tcx.erase_and_anonymize_regions(tcx.instantiate_bound_regions_with_erased(*a))))
        }
        _ => None,
    }
}

/// The kinds of effect of what this terminator runs, as page 2 computes them, each with a reason. Code that an open
/// parameter would bring is `unknown`.
pub fn effects_of<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>, t: &Terminator<'tcx>) -> BTreeMap<&'static str, String> {
    let kinds = |i| fragment::judge(tcx, i).kinds;
    let unknown = |why: &str| BTreeMap::from([("unknown", why.to_owned())]);
    let env = TypingEnv::fully_monomorphized();
    match &t.kind {
        TerminatorKind::Call { func, .. } => match target(tcx, body, func) {
            Some((d, a)) => match Instance::try_resolve(tcx, env, d, a) {
                Ok(Some(i)) if !matches!(i.def, ty::InstanceKind::Virtual(..)) => {
                    let mut all = kinds(i);
                    // What the function itself does is on its line, which is read where a product calls it.
                    if is_std(tcx, i.def_id()) {
                        let name = path(tcx, i.def_id());
                        match fragment::ENTRIES.get(name.as_str()) {
                            Some(e) => all.extend(e.kinds.iter().map(|k| (*k, name.clone()))),
                            None => all.extend(unknown(&format!("no entry for {name}"))),
                        }
                    }
                    all
                }
                _ => unknown("a call that nothing settles"),
            },
            None => unknown("a call through a pointer"),
        },
        TerminatorKind::Drop { place, .. } => {
            let ty = tcx.erase_and_anonymize_regions(place.ty(&body.local_decls, tcx).ty);
            if !ty.needs_drop(tcx, env) {
                BTreeMap::new()
            } else if ty.has_param() || matches!(ty.kind(), TyKind::Dynamic(..)) {
                unknown("drop code of an open type")
            } else {
                kinds(Instance::resolve_drop_glue(tcx, ty))
            }
        }
        TerminatorKind::Assert { msg, .. } => {
            let check = matches!(**msg, AssertKind::MisalignedPointerDereference { .. } | AssertKind::NullPointerDereference);
            if check { BTreeMap::new() } else { BTreeMap::from([("panic", "an assertion".to_owned())]) }
        }
        TerminatorKind::Goto { .. }
        | TerminatorKind::SwitchInt { .. }
        | TerminatorKind::Return
        | TerminatorKind::Unreachable
        | TerminatorKind::FalseEdge { .. }
        | TerminatorKind::UnwindResume
        | TerminatorKind::UnwindTerminate(_) => BTreeMap::new(),
        _ => unknown("a construct that list 1 refuses"),
    }
}

/// The types whose own drop code runs when a value of this type ends: itself and what it owns, however deep. Drop code of
/// the standard library is not among them: it ends what it owns, and looks at nothing behind a reference.
fn drop_code<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> Vec<Ty<'tcx>> {
    let (mut seen, mut todo, mut found) = (HashSet::new(), vec![ty], vec![]);
    while let Some(t) = todo.pop() {
        if !seen.insert(t) {
            continue;
        }
        match t.kind() {
            TyKind::Dynamic(..) => found.push(t),
            TyKind::Ref(..) | TyKind::RawPtr(..) => {}
            TyKind::Adt(a, args) if is_std(tcx, a.did()) => todo.extend(args.types()),
            _ => {
                if t.ty_adt_def().is_some_and(|a| tcx.adt_destructor(a.did()).is_some()) {
                    found.push(t);
                }
                todo.extend(parts(tcx, t, true));
            }
        }
    }
    found
}

/// A value of this type cannot carry a unique loan, or hide one.
fn carries_a_loan<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> bool {
    let mut flags = BTreeSet::new();
    fragment::data(tcx, ty, &mut flags);
    // An open parameter was there before the loan was. Only a call through its bounds could put the loan into it, and
    // such a call has no known target.
    flags.iter().any(|f| !matches!(*f, "param" | "float"))
}

/// One of the construct's own functions: from the first change to the end, nobody else sees the T, and nothing stops.
fn keeps_it_to_itself<'tcx>(tcx: TyCtxt<'tcx>, d: LocalDefId, body: &Body<'tcx>, t: DefId, rows: &[Row], found: &mut Findings) {
    let who = path(tcx, d.to_def_id());
    let (mut open, mut todo) = (HashSet::new(), vec![]);
    for r in rows {
        if r.at_end { todo.extend(body[r.block].terminator().successors()) } else { todo.push(r.block) }
    }
    while let Some(b) = todo.pop() {
        // A path that a panic began is there only if something could panic, and that is refused below.
        if !body[b].is_cleanup && open.insert(b) {
            todo.extend(body[b].terminator().successors());
        }
    }
    let mut blocks: Vec<_> = open.into_iter().collect();
    blocks.sort();
    for b in blocks {
        let terminator = body[b].terminator();
        let effects = effects_of(tcx, body, terminator);
        if let Some((k, why)) = effects.iter().find(|(k, _)| **k != "loops") {
            let name = crate::variants::terminator(&terminator.kind);
            found.refuse("stops-while-open", format!("{who}: {name} with the effect `{k}` after the first change: {why}"));
        }
        if let TerminatorKind::Call { func, args, .. } = &terminator.kind {
            let mut types: Vec<_> = args.iter().map(|a| a.node.ty(&body.local_decls, tcx)).collect();
            types.extend(target(tcx, body, func).iter().flat_map(|(_, a)| a.types()));
            let sees = |ty: &Ty<'tcx>| reachable(tcx, tcx.erase_and_anonymize_regions(*ty), true).iter().any(|p| is(t, *p));
            if types.iter().any(sees) {
                found.refuse("seen-while-open", format!("{who}: a call is given the value after the first change"));
            }
        }
        if let TerminatorKind::Drop { place, .. } = &terminator.kind {
            let ty = tcx.erase_and_anonymize_regions(place.ty(&body.local_decls, tcx).ty);
            for d in drop_code(tcx, ty) {
                if reachable(tcx, d, true).iter().any(|p| is(t, *p) || matches!(p.kind(), TyKind::Dynamic(..))) {
                    found.refuse("dropped-while-open", format!("{who}: the drop code of `{d}` can see the value after the first change"));
                }
            }
        }
    }
    if rows.iter().any(|r| r.condition == "lent") {
        let all = crate::rules::signature(tcx, d.to_def_id());
        let (out, inputs) = all.split_last().unwrap();
        if carries_a_loan(tcx, *out) {
            found.refuse("loan-returned", format!("{who}: `{out}` can carry the loan of a part"));
        }
        for i in inputs {
            let inner = if let TyKind::Ref(_, t, _) = i.kind() { *t } else { *i };
            if carries_a_loan(tcx, inner) {
                found.refuse("loan-in-argument", format!("{who}: `{i}` can carry away the loan of a part"));
            }
        }
    }
}

/// Does `clone` of this type give an equal value? By the derive for every part, down to types with a line in list 2.
fn clones_faithfully<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> bool {
    let (mut seen, mut todo) = (HashSet::new(), vec![ty]);
    while let Some(t) = todo.pop() {
        if !seen.insert(t) {
            continue;
        }
        match t.kind() {
            TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Uint(_) | TyKind::Float(_) | TyKind::Str | TyKind::Never => {}
            TyKind::Ref(_, _, m) if m.is_not() => {}
            TyKind::Tuple(ts) => todo.extend(ts.iter()),
            TyKind::Array(t, _) | TyKind::Slice(t) => todo.push(*t),
            TyKind::Adt(a, _) if a.is_phantom_data() => {}
            TyKind::Adt(a, args) if is_std(tcx, a.did()) => {
                let mut flags = BTreeSet::new();
                fragment::data(tcx, t, &mut flags);
                if flags.iter().any(|f| *f != "float") {
                    return false;
                }
                todo.extend(args.types());
            }
            TyKind::Adt(a, args) => {
                let Some(clone) = tcx.lang_items().clone_trait() else { return false };
                let of_a = |i: &DefId| is(a.did(), tcx.type_of(*i).instantiate_identity().skip_norm_wip());
                let mut impls = tcx.all_impls(clone).filter(of_a);
                if !impls.next().is_some_and(|i| derived(tcx, i)) {
                    return false;
                }
                todo.extend(a.all_fields().map(|f| f.ty(tcx, args).skip_norm_wip()));
            }
            _ => return false,
        }
    }
    true
}

/// Is a function one of the construct's own? `Forged`: it has the name, and the library's macro did not write it.
/// `Scope`: it makes the one token of a brand and hands it on, which is what it is for.
#[derive(Clone, Copy, PartialEq)]
enum Own { Yes, Forged, Scope, No }

/// The rows of every body, for one type: each in a function of its own, and quiet while the value is open.
fn bodies_closed<'tcx>(tcx: TyCtxt<'tcx>, t: DefId, own: &dyn Fn(DefId) -> Own, found: &mut Findings) {
    for (d, kind, body) in bodies(tcx) {
        let rows = rows(tcx, body, t);
        let root = tcx.typeck_root_def_id(d.to_def_id());
        let who = path(tcx, d.to_def_id());
        if rows.is_empty() {
            continue;
        }
        let derived = derived(tcx, tcx.parent(root));
        let clone = tcx.trait_impl_of_assoc(root).is_some_and(|i| Some(tcx.impl_trait_id(i)) == tcx.lang_items().clone_trait());
        if derived && clone && stands("derived-clone") {
            let args = ty::GenericArgs::identity_for_item(tcx, t);
            for f in tcx.adt_def(t).all_fields().map(|f| f.ty(tcx, args).skip_norm_wip()) {
                if !clones_faithfully(tcx, f) {
                    found.refuse("clone-of-parts", format!("{who}: nothing says that a clone of `{f}` is equal to it"));
                }
            }
            continue;
        }
        match own(root) {
            Own::No => {
                let skipped = match kind {
                    "constant" => !stands("in-constants"),
                    "promoted value" => !stands("in-promoted"),
                    "closure" => !stands("in-closures"),
                    _ => false,
                };
                for r in rows.iter().filter(|_| !skipped) {
                    found.refuse(r.condition, format!("{who}, a {kind} that is not the construct's own"));
                }
            }
            Own::Forged => found.refuse("origin", format!("{who} has the name, and the library's macro did not write it")),
            Own::Scope => {
                let again = |r: &Row| crate::rules::successors(body, r.block).contains(&r.block);
                if rows.len() != 1 || rows.iter().any(again) {
                    found.refuse("one-token", format!("{who} can make more than one token"));
                }
            }
            Own::Yes if kind == "closure" => {
                found.refuse("own-closure", format!("{who}: the function around it goes on with a value that it opened"));
            }
            Own::Yes if kind == "function" => keeps_it_to_itself(tcx, d, body, t, &rows, found),
            Own::Yes => {}
        }
    }
}

/// Nothing but the crate's own bodies can reach the inside of a T, and nothing in it changes behind a shared reference.
fn sealed(tcx: TyCtxt<'_>, t: DefId, open_parameter: bool, found: &mut Findings) {
    let (name, adt) = (path(tcx, t), tcx.adt_def(t));
    if !adt.is_struct() || adt.all_fields().next().is_none() || adt.all_fields().any(|f| f.vis.is_public()) {
        found.refuse("private-fields", format!("{name} can be made or changed by whoever can name it"));
    }
    let mut flags = BTreeSet::new();
    fragment::data(tcx, tcx.type_of(t).instantiate_identity().skip_norm_wip(), &mut flags);
    flags.remove("float");
    if flags.remove("param") && !open_parameter {
        found.refuse("open-parameter", format!("{name}: what fills the parameter is not known here"));
    }
    if !flags.is_empty() {
        let flags: Vec<_> = flags.into_iter().collect();
        found.refuse("frozen", format!("{name} has a part that no line of list 2 calls data: {}", flags.join(", ")));
    }
}

/// `closed:T:a,b`: may only the functions `a` and `b` of T make or change one?
pub fn closed(tcx: TyCtxt<'_>, name: &str, listed: &[&str]) -> Answer {
    let (t, mut found) = (adt_named(tcx, name), Findings::default());
    let refined = is_refined(tcx, t);
    let own = |d: DefId| {
        if owner(tcx, d) != Some(t) || !listed.contains(&tcx.item_name(d).as_str()) {
            Own::No
        } else if refined && !written_by_library(tcx, d) {
            Own::Forged
        } else {
            Own::Yes
        }
    };
    bodies_closed(tcx, t, &own, &mut found);
    sealed(tcx, t, false, &mut found);
    no_unsafe(tcx, &mut found);
    for i in refined_impls(tcx, t) {
        for f in tcx.associated_item_def_ids(i) {
            let kinds = fragment::judge(tcx, fragment::as_written(tcx, *f)).kinds;
            if let Some((k, why)) = kinds.iter().find(|(k, _)| !matches!(**k, "panic" | "loops")) {
                found.refuse("predicate", format!("the predicate of {name} has the effect `{k}`: {why}"));
            }
        }
    }
    found.answer("closed", "not closed")
}

/// `brand:VECTOR+TOKEN+INDEX+SCOPE:new,push`: one vector for each token, and one token for each call of SCOPE.
pub fn brand(tcx: TyCtxt<'_>, names: &str, listed: &[&str]) -> Answer {
    let names: Vec<_> = names.split('+').collect();
    let [vector, token, index] = [0, 1, 2].map(|i| adt_named(tcx, names[i]));
    let scope = crate::rules::named(tcx, names[3])[0].to_def_id();
    let mut found = Findings::default();
    let of_vector = |d: DefId| {
        let own = owner(tcx, d) == Some(vector) && listed.contains(&tcx.item_name(d).as_str());
        if own { Own::Yes } else { Own::No }
    };
    bodies_closed(tcx, vector, &of_vector, &mut found);
    bodies_closed(tcx, index, &of_vector, &mut found);
    bodies_closed(tcx, token, &|d| if d == scope { Own::Scope } else { Own::No }, &mut found);
    for t in [vector, token, index] {
        // What fills the parameter of the vector is no part of the invariant, which is about its length.
        sealed(tcx, t, t == vector, &mut found);
        // The compiler computes for each parameter whether a longer lifetime may stand for a shorter one, or the reverse.
        let generics = tcx.generics_of(t);
        for p in generics.own_params.iter().filter(|p| matches!(p.kind, ty::GenericParamDefKind::Lifetime)) {
            let v = tcx.variances_of(t)[p.index as usize];
            if v != ty::Variance::Invariant {
                found.refuse("invariant-marker", format!("{} is {v:?} in `{}`", path(tcx, t), p.name));
            }
        }
    }
    no_unsafe(tcx, &mut found);
    if let Some(clone) = tcx.lang_items().clone_trait() {
        for (t, condition) in [(vector, "vector-clone"), (token, "token-clone")] {
            if tcx.all_impls(clone).any(|i| is(t, tcx.type_of(i).instantiate_identity().skip_norm_wip())) {
                found.refuse(condition, format!("{} can be cloned", path(tcx, t)));
            }
        }
    }
    if !tcx.adt_def(vector).all_fields().any(|f| is(token, tcx.type_of(f.did).instantiate_identity().skip_norm_wip())) {
        found.refuse("token-held", format!("{} does not hold its token", path(tcx, vector)));
    }
    // `for<'b> FnOnce(Brand<'b>)`: the lifetime is bound in the clause, so the caller cannot choose it.
    let for_every = tcx.param_env(scope).caller_bounds().any(|c| {
        c.as_trait_clause().is_some_and(|t| {
            t.skip_binder().trait_ref.args.types().any(|a| {
                a.walk().filter_map(|x| x.as_type()).any(|x| is(token, x) && x.has_escaping_bound_vars())
            })
        })
    });
    if !for_every {
        found.refuse("every-lifetime", format!("{}: the caller can choose the lifetime", path(tcx, scope)));
    }
    found.answer("closed", "not closed")
}
