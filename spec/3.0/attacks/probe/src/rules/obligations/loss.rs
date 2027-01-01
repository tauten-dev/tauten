//! Page 3, 3.4 under the new rules: nothing is lost. Each owned place that holds an obligation is moved on, into a
//! finisher, into another place or back to the caller, before it can end.
//!
//! The type has drop code, so the compiler itself keeps track: where a place can still hold a value when its scope ends,
//! or when a panic passes, the compiled form has a `Drop`. That leaves the ways that end a value without one, and each is
//! refused unless a line allows it. This says nothing of whether a value that is handed on is ever finished.
use crate::rules::constructs::closure::{Findings, bodies, effects_of, no_unsafe, owner, stands, target};
use crate::rules::effects::fragment;
use crate::rules::{Answer, adt_named};
use crate::types::{is_std, path, too_large};
use rustc_hir::def::DefKind;
use rustc_hir::def_id::DefId;
use rustc_middle::mir::{
    Body, CastKind, Local, Operand, Rvalue, StatementKind, START_BLOCK, TerminatorKind, UnwindAction,
};
use rustc_middle::ty::adjustment::PointerCoercion;
use rustc_middle::ty::{
    self, EarlyBinder, GenericArgsRef, Instance, InstanceKind, Ty, TyCtxt, TyKind, TypeVisitableExt, TypingEnv,
};
use std::collections::{HashMap, HashSet};
use std::sync::LazyLock;

/// `attacks/owned.tsv`: what a function of the standard library does with an argument that it owns.
static OWNED: LazyLock<HashMap<&str, bool>> = LazyLock::new(|| {
    let lines = include_str!("../../../../owned.tsv").lines().filter(|l| !l.starts_with("# ") && !l.is_empty());
    lines.map(|l| l.split('\t').collect::<Vec<_>>()).map(|c| (c[0], c[1] != "refused")).collect()
});

/// Does a value of this type own a T? Behind a reference it does not: whoever is borrowed from still has it.
fn owns<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>, t: DefId) -> bool {
    let (mut seen, mut todo) = (HashSet::new(), vec![tcx.erase_and_anonymize_regions(ty)]);
    while let Some(p) = todo.pop() {
        if !seen.insert(p) {
            continue;
        }
        match p.kind() {
            TyKind::Adt(a, _) if a.did() == t => return true,
            TyKind::Adt(a, _) if a.is_phantom_data() => {}
            TyKind::Adt(_, args) if too_large(args) => return true,
            TyKind::Adt(a, args) if is_std(tcx, a.did()) => todo.extend(args.types()),
            TyKind::Adt(a, args) => todo.extend(a.all_fields().map(|f| {
                let f = f.ty(tcx, args).skip_norm_wip();
                if f.has_param() || f.has_escaping_bound_vars() {
                    f
                } else {
                    tcx.normalize_erasing_regions(TypingEnv::fully_monomorphized(), ty::Unnormalized::new_wip(f))
                }
            })),
            TyKind::Closure(_, args) => todo.extend(args.as_closure().upvar_tys()),
            TyKind::Coroutine(_, args) => todo.extend(args.as_coroutine().upvar_tys()),
            TyKind::Tuple(ts) => todo.extend(ts.iter()),
            TyKind::Array(e, _) | TyKind::Slice(e) | TyKind::Pat(e, _) => todo.push(*e),
            _ => {}
        }
    }
    false
}

/// A finisher takes one T by value, gives none back, and holds no other.
fn finisher<'tcx>(tcx: TyCtxt<'tcx>, d: DefId, body: &Body<'tcx>, t: DefId) -> bool {
    let first = Local::from_usize(1);
    let has = |l: Local| owns(tcx, body.local_decls[l].ty, t);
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
    owner(tcx, d) == Some(t)
        && takes_it
        && body.local_decls.indices().filter(|l| *l != first && has(*l)).all(same)
}

struct Walk<'tcx> {
    tcx: TyCtxt<'tcx>,
    t: DefId,
    found: Findings,
    /// Functions of any crate but the standard library that are given an owner through a type argument.
    todo: Vec<(Instance<'tcx>, TypingEnv<'tcx>)>,
}

/// `finished:T:a,b`: is every T moved on until it is moved into `a` or `b`?
pub fn kept(tcx: TyCtxt<'_>, name: &str, finishers: &[&str]) -> Answer {
    let t = adt_named(tcx, name);
    let mut w = Walk { tcx, t, found: Findings::default(), todo: vec![] };
    if tcx.adt_destructor(t).is_none() {
        w.found.refuse("drop-code", format!("{name} has no `Drop`, so the compiler does not say where a value ends"));
    }
    for d in tcx.hir_crate_items(()).definitions() {
        if matches!(tcx.def_kind(d), DefKind::Static { .. }) {
            let ty = tcx.type_of(d).instantiate_identity().skip_norm_wip();
            if owns(tcx, ty, t) {
                w.found.refuse("static", format!("{}: a static never ends", path(tcx, d.to_def_id())));
            }
        }
    }
    no_unsafe(tcx, &mut w.found);
    for (d, kind, body) in bodies(tcx) {
        let d = d.to_def_id();
        let who = path(tcx, d);
        if kind != "promoted value" && tcx.opt_item_name(d).is_some_and(|n| finishers.contains(&n.as_str())) && owner(tcx, d) == Some(t) {
            if !finisher(tcx, d, body, t) {
                w.found.refuse("finisher", format!("{who} does not take one value, or has another, or gives one back"));
            }
            if stands("in-finisher") {
                continue;
            }
        }
        if tcx.is_coroutine(d) && body.local_decls.iter().any(|l| owns(tcx, l.ty, t)) {
            w.found.refuse("coroutine", format!("{who} can be left for ever at an await"));
        }
        w.body(&who, TypingEnv::post_analysis(tcx, d), body);
    }
    let mut seen = HashSet::new();
    while let Some((i, env)) = w.todo.pop() {
        if !seen.insert(i) {
            continue;
        }
        let who = format!("{}, given an owner", path(tcx, i.def_id()));
        let known = match i.def {
            InstanceKind::Item(d) => !tcx.is_foreign_item(d) && tcx.is_mir_available(d),
            InstanceKind::Shim(_) => true,
            _ => false,
        };
        if !known || too_large(i.args) {
            w.found.refuse("no-target", format!("{who}: there is no body to read"));
            continue;
        }
        let body = EarlyBinder::bind(tcx, tcx.instance_mir(i.def).clone());
        let body = i.instantiate_mir_and_normalize_erasing_regions(tcx, env, body);
        w.body(&who, env, &body);
    }
    w.found.answer("nothing is lost", "can be lost")
}

impl<'tcx> Walk<'tcx> {
    fn owns(&self, ty: Ty<'tcx>) -> bool { owns(self.tcx, ty, self.t) }

    fn body(&mut self, who: &str, env: TypingEnv<'tcx>, body: &Body<'tcx>) {
        let tcx = self.tcx;
        let holds = body.local_decls.iter().any(|l| self.owns(l.ty));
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
                    self.rvalue(who, env, body, &a.1);
                }
            }
            match &data.terminator().kind {
                TerminatorKind::Drop { place, .. } => {
                    let ty = place.ty(&body.local_decls, tcx).ty;
                    if self.owns(ty) {
                        if body[b].is_cleanup {
                            self.found.refuse("dropped-by-panic", format!("{who}: `{ty}`, after {}", causes.join("; or ")));
                        } else {
                            self.found.refuse("dropped", format!("{who}: `{ty}`"));
                        }
                    }
                }
                TerminatorKind::Call { func, args, .. } | TerminatorKind::TailCall { func, args, .. } => {
                    args.iter().for_each(|a| self.operand(who, env, &a.node));
                    self.operand(who, env, func);
                    let given = args.iter().any(|a| self.owns(a.node.ty(&body.local_decls, tcx)));
                    if given && target(tcx, body, func).is_none() {
                        self.found.refuse("no-target", format!("{who}: a value goes into a call through a pointer"));
                    }
                }
                _ => {}
            }
        }
    }

    fn rvalue(&mut self, who: &str, env: TypingEnv<'tcx>, body: &Body<'tcx>, r: &Rvalue<'tcx>) {
        match r {
            Rvalue::Cast(kind, o, to) => {
                self.operand(who, env, o);
                let from = o.ty(&body.local_decls, self.tcx);
                if matches!(kind, CastKind::PointerCoercion(PointerCoercion::Unsize, _)) && self.owns(from) && !self.owns(*to) {
                    self.found.refuse("erased", format!("{who}: `{from}` becomes `{to}`, which does not say what it holds"));
                }
            }
            Rvalue::Use(o, _) | Rvalue::Repeat(o, _) | Rvalue::UnaryOp(_, o) => self.operand(who, env, o),
            Rvalue::Aggregate(_, os) => os.iter().for_each(|o| self.operand(who, env, o)),
            _ => {}
        }
    }

    /// Every mention of a function counts as a call: whoever gets it may call it.
    fn operand(&mut self, who: &str, env: TypingEnv<'tcx>, o: &Operand<'tcx>) {
        let tcx = self.tcx;
        let Operand::Constant(c) = o else { return };
        let TyKind::FnDef(d, a) = c.const_.ty().kind() else { return };
        let a: GenericArgsRef<'tcx> = tcx.erase_and_anonymize_regions(tcx.instantiate_bound_regions_with_erased(*a));
        let generic = a.types().any(|t| self.owns(t));
        let sig = tcx.instantiate_bound_regions_with_erased(tcx.fn_sig(*d).instantiate(tcx, a).skip_norm_wip());
        if !generic && !sig.inputs().iter().any(|t| self.owns(*t)) {
            return;
        }
        if matches!(tcx.def_kind(*d), DefKind::Ctor(..)) {
            return;
        }
        match Instance::try_resolve(tcx, env, *d, a) {
            Ok(Some(i)) if matches!(i.def, InstanceKind::Shim(_)) => self.todo.push((i, env)),
            Ok(Some(i)) if !matches!(i.def, InstanceKind::Virtual(..)) => {
                if !is_std(tcx, i.def_id()) {
                    // A body of this crate without open parameters was read as it is written.
                    if generic || !i.def_id().is_local() {
                        self.todo.push((i, env));
                    }
                    return;
                }
                let name = path(tcx, i.def_id());
                let allowed = OWNED.get(name.as_str()) == Some(&true);
                if allowed == fragment::turned("owned", &name, !allowed) {
                    self.found.refuse_line("library", &name, format!("{who}: no line of owned.tsv allows {name}"));
                }
            }
            _ => self.found.refuse("no-target", format!("{who}: a call of {} that nothing settles", path(tcx, *d))),
        }
    }
}
