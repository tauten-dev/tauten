//! Page 3, 3.4 under the new rules: nothing is lost. Each owned place that holds an obligation is moved on, into a
//! finisher, into another place or back to the caller, before it can end.
//!
//! The type has drop code, so the compiler itself keeps track: where a place can still hold a value when its scope ends,
//! or when a panic passes, the compiled form has a `Drop`. That leaves the ways that end a value without one, and each is
//! refused unless a line allows it. This says nothing of whether a value that is handed on is ever finished.
use crate::rules::constructs::closure::{Findings, bodies, effects_of, no_unsafe, owner, stands, target};
use crate::rules::effects::fragment;
use crate::rules::{Answer, adt_named};
use crate::graph::INSTANCES;
use crate::step::{Look, Step, has_body, library};
use crate::types::{path, too_large};
use rustc_hir::def::DefKind;
use rustc_hir::def_id::DefId;
use rustc_middle::mir::{
    Body, CastKind, Local, Operand, Rvalue, StatementKind, START_BLOCK, TerminatorKind, UnwindAction,
};
use rustc_middle::ty::adjustment::PointerCoercion;
use rustc_middle::ty::{GenericArgsRef, Instance, InstanceKind, Ty, TyCtxt, TyKind, TypeVisitableExt};
use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::sync::LazyLock;

/// `attacks/owned.tsv`: what a function of the standard library does with an argument that it owns.
static OWNED: LazyLock<HashMap<&str, bool>> = LazyLock::new(|| {
    let lines = include_str!("../../../../owned.tsv").lines().filter(|l| !l.starts_with("# ") && !l.is_empty());
    lines.map(|l| l.split('\t').collect::<Vec<_>>()).map(|c| (c[0], c[1] != "refused")).collect()
});

/// Does a value of this type own a T? Behind a reference it does not: whoever is borrowed from still has it. A type without an
/// end, or one that does not resolve, may own one.
fn owns<'tcx>(step: Step<'tcx>, ty: Ty<'tcx>, t: DefId) -> bool {
    let step = step.by("owner");
    let found = step.walk(ty, |p| {
        Ok(match p.kind() {
            TyKind::Adt(a, _) if a.did() == t => Look::Found(()),
            TyKind::Ref(..) | TyKind::RawPtr(..) => Look::Leaf,
            TyKind::Adt(a, _) if a.is_phantom_data() => Look::Leaf,
            // No T becomes a trait object: that is refused where it would (`erased`). And what fills a parameter is asked where
            // it is filled in (`in-instances`).
            TyKind::Dynamic(..) | TyKind::Param(_) | TyKind::Alias(..) => Look::Leaf,
            _ => Look::Inside,
        })
    });
    step.or(found, None) != Ok(None)
}

/// A finisher takes one T by value, gives none back, and holds no other.
fn finisher<'tcx>(step: Step<'tcx>, d: DefId, body: &Body<'tcx>, t: DefId) -> bool {
    let first = Local::from_usize(1);
    let has = |l: Local| owns(step, body.local_decls[l].ty, t);
    let takes_it = body.arg_count >= 1 && body.local_decls[first].ty.ty_adt_def().is_some_and(|a| a.did() == t);
    // A copy of the argument on its way into a call is the argument.
    let same = |l: Local| {
        let mut moved = false;
        for data in body.basic_blocks.iter() {
            for s in &data.statements {
                if let StatementKind::Assign(a) = &s.kind
                    && a.0.local == l
                {
                    let from = match &a.1 {
                        Rvalue::Use(Operand::Move(p), _) => p.as_local(),
                        _ => None,
                    };
                    if from != Some(first) {
                        return false;
                    }
                    moved = true;
                }
            }
            if let TerminatorKind::Call { destination, .. } = &data.terminator().kind
                && destination.local == l
            {
                return false;
            }
        }
        moved
    };
    owner(step.tcx, d) == Some(t)
        && takes_it
        && body.local_decls.indices().filter(|l| *l != first && has(*l)).all(same)
}

struct Walk<'tcx> {
    tcx: TyCtxt<'tcx>,
    t: DefId,
    found: Findings,
    /// What `owns` said of a type, in the body that is read now.
    known: RefCell<HashMap<Ty<'tcx>, bool>>,
    /// Functions of any crate but the standard library that are given an owner through a type argument.
    todo: Vec<(Instance<'tcx>, Step<'tcx>)>,
}

/// `finished:T:a,b`: is every T moved on until it is moved into `a` or `b`? That each of these finishes what it takes is assumed,
/// and the answer names it. `a=l`: the product has a law `l` about what `a` returns. That changes nothing: the law can hold of a
/// finisher that loses the value, and nothing here has shown that it holds. What takes an assumption off the list is a run or a
/// proof of a law that somebody has read, and that is no matter of a type or a name.
pub fn kept(tcx: TyCtxt<'_>, name: &str, listed: &[&str]) -> Answer {
    let t = adt_named(tcx, name);
    let finishers: Vec<&str> = listed.iter().map(|f| f.split_once('=').map_or(*f, |(f, _)| f)).collect();
    let mut w = Walk { tcx, t, found: Findings::default(), known: RefCell::default(), todo: vec![] };
    if tcx.adt_destructor(t).is_none() {
        w.found.refuse("drop-code", format!("{name} has no `Drop`, so the compiler does not say where a value ends"));
    }
    for d in tcx.hir_crate_items(()).definitions() {
        if matches!(tcx.def_kind(d), DefKind::Static { .. }) {
            let step = Step::within(tcx, d.to_def_id(), "owner");
            if !step.item(d.to_def_id()).is_ok_and(|ty| !owns(step, ty, t)) {
                w.found.refuse("static", format!("{}: a static never ends", path(tcx, d.to_def_id())));
            }
        }
    }
    no_unsafe(tcx, &mut w.found);
    for (d, kind, body) in bodies(tcx) {
        let d = d.to_def_id();
        let (who, step) = (path(tcx, d), Step::within(tcx, d, "given"));
        if kind != "promoted value" && tcx.opt_item_name(d).is_some_and(|n| finishers.contains(&n.as_str())) && owner(tcx, d) == Some(t) {
            if !finisher(step, d, body, t) {
                w.found.refuse("finisher", format!("{who} does not take one value, or has another, or gives one back"));
            }
            if stands("in-finisher") {
                continue;
            }
        }
        if tcx.is_coroutine(d) && body.local_decls.iter().any(|l| owns(step, l.ty, t)) {
            w.found.refuse("coroutine", format!("{who} can be left for ever at an await"));
        }
        w.body(&who, step, body);
    }
    let mut seen = HashSet::new();
    while let Some((i, step)) = w.todo.pop() {
        if !seen.insert(i) {
            continue;
        }
        let who = format!("{}, given an owner", path(tcx, i.def_id()));
        let known = match i.def {
            InstanceKind::Item(d) => has_body(tcx, d),
            InstanceKind::Shim(_) => true,
            _ => false,
        };
        if !known {
            w.found.refuse("no-target", format!("{who}: there is no body to read"));
            continue;
        }
        if too_large(i.args) || seen.len() > INSTANCES {
            if let Err(why) = step.or(Err("instances without end".to_owned()), ()) {
                w.found.refuse("no-target", format!("{who}: {why}"));
            }
            continue;
        }
        w.body(&who, step, &step.body(i, tcx.instance_mir(i.def)));
    }
    let holds = match finishers.len() {
        _ if !stands("finisher-assumed") => "nothing is lost".to_owned(),
        n => format!("nothing is lost, and {n} assumed to finish: {}", finishers.join(", ")),
    };
    w.found.answer(&holds, "can be lost")
}

impl<'tcx> Walk<'tcx> {
    fn owns(&self, step: Step<'tcx>, ty: Ty<'tcx>) -> bool {
        *self.known.borrow_mut().entry(ty).or_insert_with(|| owns(step, ty, self.t))
    }

    fn body(&mut self, who: &str, step: Step<'tcx>, body: &Body<'tcx>) {
        let tcx = self.tcx;
        self.known.borrow_mut().clear();
        let holds = body.local_decls.iter().any(|l| self.owns(step, l.ty));
        let aborts = !tcx.sess.panic_strategy().unwinds();
        // The blocks that can run: a path that begins with a panic counts only if something there can panic.
        let (mut seen, mut todo, mut causes) = (HashSet::new(), vec![START_BLOCK], vec![]);
        while let Some(b) = todo.pop() {
            if !seen.insert(b) {
                continue;
            }
            let t = body[b].terminator();
            let unwind = match t.unwind() {
                Some(UnwindAction::Cleanup(c)) => Some(*c),
                _ => None,
            };
            todo.extend(t.successors().filter(|s| Some(*s) != unwind));
            if !holds || (unwind.is_none() && !aborts) {
                todo.extend(unwind);
                continue;
            }
            let effects = effects_of(tcx, body, t);
            if let Some(why) = effects.get("panic").or(effects.get("unknown")) {
                causes.push(why.clone());
                todo.extend(unwind);
                if aborts {
                    self.found.refuse("abort", format!("{who} has a value, and can panic where a panic ends the program"));
                }
            }
        }
        for (b, data) in body.basic_blocks.iter_enumerated().filter(|(b, _)| seen.contains(b)) {
            for s in &data.statements {
                if let StatementKind::Assign(a) = &s.kind {
                    self.rvalue(who, step, body, &a.1);
                }
            }
            match &data.terminator().kind {
                TerminatorKind::Drop { place, .. } => {
                    let ty = place.ty(&body.local_decls, tcx).ty;
                    if self.owns(step, ty) {
                        if body[b].is_cleanup {
                            self.found.refuse("dropped-by-panic", format!("{who}: `{ty}`, after {}", causes.join("; or ")));
                        } else {
                            self.found.refuse("dropped", format!("{who}: `{ty}`"));
                        }
                    }
                }
                TerminatorKind::Call { func, args, .. } | TerminatorKind::TailCall { func, args, .. } => {
                    args.iter().for_each(|a| self.operand(who, step, &a.node));
                    self.operand(who, step, func);
                    let given = args.iter().any(|a| self.owns(step, a.node.ty(&body.local_decls, tcx)));
                    if given && target(tcx, body, func).is_none() {
                        self.found.refuse("no-target", format!("{who}: a value goes into a call through a pointer"));
                    }
                }
                _ => {}
            }
        }
    }

    fn rvalue(&mut self, who: &str, step: Step<'tcx>, body: &Body<'tcx>, r: &Rvalue<'tcx>) {
        match r {
            Rvalue::Cast(kind, o, to) => {
                self.operand(who, step, o);
                let from = o.ty(&body.local_decls, self.tcx);
                if matches!(kind, CastKind::PointerCoercion(PointerCoercion::Unsize, _)) && self.owns(step, from) && !self.owns(step, *to) {
                    self.found.refuse("erased", format!("{who}: `{from}` becomes `{to}`, which does not say what it holds"));
                }
            }
            Rvalue::Use(o, _) | Rvalue::Repeat(o, _) | Rvalue::UnaryOp(_, o) => self.operand(who, step, o),
            Rvalue::Aggregate(_, os) => os.iter().for_each(|o| self.operand(who, step, o)),
            _ => {}
        }
    }

    /// Every mention of a function counts as a call: whoever gets it may call it.
    fn operand(&mut self, who: &str, step: Step<'tcx>, o: &Operand<'tcx>) {
        let tcx = self.tcx;
        let Operand::Constant(c) = o else { return };
        let TyKind::FnDef(d, a) = c.const_.ty().kind() else { return };
        let a: GenericArgsRef<'tcx> = tcx.erase_and_anonymize_regions(tcx.instantiate_bound_regions_with_erased(*a));
        let generic = a.types().any(|t| self.owns(step, t));
        // What a generic function holds shows only when its arguments are filled in, and it may hold it in a function that
        // it calls. So each instance is read, whether an argument owns something or not.
        let open = !generic && !a.has_param() && a.non_erasable_generics().next().is_some() && stands("in-instances");
        let sig = tcx.instantiate_bound_regions_with_erased(tcx.fn_sig(*d).instantiate(tcx, a).skip_norm_wip());
        let given = generic || sig.inputs().iter().any(|t| self.owns(step, *t));
        if matches!(tcx.def_kind(*d), DefKind::Ctor(..)) {
            return;
        }
        let i = match step.code(*d, a) {
            Ok(i) => i,
            Err(why) if given => {
                if let Err(why) = step.or(Err(why), ()) {
                    self.found.refuse("no-target", format!("{who}: {why}"));
                }
                return;
            }
            _ => return,
        };
        if matches!(i.def, InstanceKind::Shim(_)) && (given || open) {
            self.todo.push((i, step));
            return;
        }
        if !library(tcx, i.def_id()) {
            // A body of this crate without open parameters was read as it is written.
            if generic || open || (given && !i.def_id().is_local()) {
                self.todo.push((i, step));
            }
            return;
        }
        // A function of the library has from its arguments what its bounds promise of them, and nothing else: an iterator its
        // items, a function what it returns. So each of these is asked, for the receiver as it is.
        let name = path(tcx, i.def_id());
        if !given && !(stands("handed-out") && step.promised(i).iter().any(|t| self.owns(step, *t))) {
            return;
        }
        let allowed = OWNED.get(name.as_str()) == Some(&true);
        if allowed == fragment::turned("owned", &name, !allowed) {
            self.found.refuse_line("library", &name, format!("{who}: no line of owned.tsv allows {name}"));
        }
    }
}
