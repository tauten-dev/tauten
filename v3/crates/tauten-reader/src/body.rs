//! Reads one body: what stands in it, if it is the product's, and where it leads in any case.
use crate::step::{Resolved, Runs, Step, derived, diagnostic, has_body, library};
use crate::unit::{Node, Unit};
use crate::variants;
use facts::{Condition, Open, What};
use rustc_data_structures::graph::is_cyclic;
use rustc_hir::def::DefKind;
use rustc_hir::def_id::DefId;
use rustc_middle::mir::{
    AggregateKind, Body, CastKind, Const, Local, Operand, Place, Promoted, RawPtrKind, RuntimeChecks, Rvalue, StatementKind, TerminatorKind,
    UnOp,
};
use rustc_middle::ty::adjustment::PointerCoercion;
use rustc_middle::ty::{self, GenericArgsRef, Instance, InstanceKind, Ty, TyCtxt, TyKind, TypingEnv};
use rustc_span::{Span, sym};
use tauten_facts as facts;

/// The body of a node, if the compiler has one.
fn body_of<'tcx>(step: Step<'tcx>, n: Node<'tcx>) -> Option<Body<'tcx>> {
    let tcx = step.tcx;
    let (body, i) = match n {
        Node::Code(i) => {
            let body = match i.def {
                InstanceKind::Item(d) if matches!(tcx.def_kind(d), DefKind::Static { .. }) => {
                    if tcx.is_foreign_item(d) {
                        return None;
                    }
                    tcx.mir_for_ctfe(d.as_local()?)
                }
                InstanceKind::Item(d) if !has_body(tcx, d) && !matches!(tcx.def_kind(d), DefKind::Ctor(..)) => return None,
                InstanceKind::Intrinsic(_) | InstanceKind::LlvmIntrinsic(_) | InstanceKind::Virtual(..) => return None,
                def => tcx.instance_mir(def),
            };
            (body, i)
        }
        Node::Constant(d, args, Some(p)) => (tcx.promoted_mir(d).get(p)?, Instance::new_raw(d, args)),
        // The constant of a type parameter, which a trait only declares.
        Node::Constant(d, ..) if tcx.trait_of_assoc(d).is_some() && !tcx.defaultness(d).has_value() => return None,
        Node::Constant(d, args, None) if !library(tcx, d) => (tcx.mir_for_ctfe(d), Instance::new_raw(d, args)),
        Node::Constant(..) => return None,
    };
    Some(step.filled(i, body))
}

pub fn read<'tcx>(unit: &mut Unit<'tcx>, owner: Option<DefId>, n: Node<'tcx>, mut row: facts::Body) -> Resolved<facts::Body> {
    let tcx = unit.tcx;
    // A constant of another crate that is one written value: the compiler keeps the value and no body.
    if matches!(n, Node::Constant(d, _, None) if !d.is_local() && tcx.is_trivial_const(d)) {
        row.code = facts::Code::Value;
        return Ok(row);
    }
    let env = match owner {
        Some(d) => TypingEnv::post_analysis(tcx, d),
        None => TypingEnv::fully_monomorphized(),
    };
    let step = Step { tcx, env };
    let Some(body) = body_of(step, n) else {
        row.code = facts::Code::Missing;
        return Ok(row);
    };
    row.code = facts::Code::Read;
    let product = !library(tcx, n.def());
    if product {
        row.derived = tcx.opt_parent(n.def()).is_some_and(|p| derived(tcx, p));
        row.cyclic = is_cyclic(&body.basic_blocks);
    }
    let mut r = Reader { unit, step, owner, body: &body, row, product, at: body.span };
    if product {
        r.locals();
    }
    for data in body.basic_blocks.iter() {
        for s in &data.statements {
            r.at = s.source_info.span;
            r.statement(&s.kind)?;
        }
        if let Some(t) = &data.terminator {
            r.at = t.source_info.span;
            r.terminator(&t.kind)?;
        }
    }
    Ok(r.row)
}

/// A constant that a body names. One that a trait declares is the one of the implementation, as soon as the compiler can settle which.
fn constant<'tcx>(step: Step<'tcx>, d: DefId, args: GenericArgsRef<'tcx>, promoted: Option<Promoted>) -> Node<'tcx> {
    if promoted.is_none()
        && step.tcx.trait_of_assoc(d).is_some()
        && let Ok(args) = step.arguments(args)
        && let Ok(Some(i)) = Instance::try_resolve(step.tcx, step.env, d, args)
    {
        return Node::Constant(i.def_id(), i.args, None);
    }
    Node::Constant(d, args, promoted)
}

struct Reader<'a, 'tcx> {
    unit: &'a mut Unit<'tcx>,
    step: Step<'tcx>,
    owner: Option<DefId>,
    body: &'a Body<'tcx>,
    row: facts::Body,
    product: bool,
    /// Where the operation stands that is being read.
    at: Span,
}

/// Is every value of this raw pointer one that the compiler wrote, for the content of a `Box` or the length of a slice?
fn compiler_pointer(body: &Body<'_>, l: Local) -> bool {
    let mut made = false;
    for data in body.basic_blocks.iter() {
        for s in &data.statements {
            let StatementKind::Assign(a) = &s.kind else { continue };
            if a.0.local == l && a.0.projection.is_empty() {
                let fine = matches!(
                    a.1,
                    Rvalue::Cast(CastKind::BoxDerefTransmute, ..) | Rvalue::RawPtr(RawPtrKind::FakeForPtrMetadata, _)
                );
                if !fine {
                    return false;
                }
                made = true;
            }
        }
        if let Some(TerminatorKind::Call { destination, .. }) = data.terminator.as_ref().map(|t| &t.kind)
            && destination.local == l
        {
            return false;
        }
    }
    made
}

/// Before it reads a `Box`, a build with debug assertions checks the address: it casts the pointer of its own to
/// `*const ()` and that to a number, which only the two assertions below it read. Nobody can write such a pointer.
fn check_of_a_box(body: &Body<'_>, o: &Operand<'_>) -> bool {
    let Some(l) = o.place().and_then(|p| p.as_local()) else { return false };
    let cast_from_box = |s: &StatementKind<'_>| match s {
        StatementKind::Assign(a) if a.0.as_local() == Some(l) => match &a.1 {
            Rvalue::Cast(CastKind::PtrToPtr, o, _) => o.place().and_then(|p| p.as_local()).is_some_and(|l| compiler_pointer(body, l)),
            _ => false,
        },
        _ => false,
    };
    compiler_pointer(body, l) || body.basic_blocks.iter().flat_map(|b| &b.statements).any(|s| cast_from_box(&s.kind))
}

/// `&[T; N]` to `&[T]`, and the same in a `Box`.
fn slice_of_array<'tcx>(from: Ty<'tcx>, to: Ty<'tcx>) -> bool {
    let inner = |t: Ty<'tcx>| t.builtin_deref(true).or_else(|| t.boxed_ty());
    matches!((inner(from), inner(to)), (Some(f), Some(t)) if f.is_array() && t.is_slice())
}

fn erased<'tcx>(tcx: TyCtxt<'tcx>, a: &ty::Binder<'tcx, GenericArgsRef<'tcx>>) -> GenericArgsRef<'tcx> {
    a.no_bound_vars().unwrap_or_else(|| tcx.erase_and_anonymize_regions(tcx.instantiate_bound_regions_with_erased(*a)))
}

fn scalar(t: Ty<'_>) -> bool { t.is_integral() || t.is_bool() || t.is_char() }

impl<'tcx> Reader<'_, 'tcx> {
    fn add(&mut self, what: What) {
        let at = self.unit.place(self.at);
        self.row.uses.push(facts::Use { what, at });
    }

    fn lead(&mut self, n: Node<'tcx>) {
        let edge = facts::Edge { to: self.unit.node(self.owner, n), at: self.unit.place(self.at), call: false };
        self.row.next.push(edge);
    }

    fn unsettled(&mut self, what: Open, why: String) { self.add(What::Unsettled { what, why }); }

    fn ty(&self, o: &Operand<'tcx>) -> Ty<'tcx> { o.ty(&self.body.local_decls, self.unit.tcx) }

    fn construct(&mut self, kind: &str, name: &str, holds: &[(Condition, bool)]) {
        if self.product {
            let holds = holds.iter().filter(|(_, is)| *is).map(|(c, _)| *c).collect();
            let c = self.unit.construct(facts::Construct { name: format!("{kind}::{name}"), holds });
            self.add(What::Construct(c));
        }
    }

    /// The types of the body's locals, down to the arguments of every type.
    fn locals(&mut self) {
        for local in &self.body.local_decls {
            self.at = local.source_info.span;
            match self.written_with(local.ty) {
                Ok(all) => {
                    let all = all.into_iter().map(|t| facts::LocalType { ty: self.unit.ty(self.owner, t), own_pointer: self.own_pointer(t) });
                    let all = all.collect();
                    self.add(What::Local(all));
                }
                Err(why) => self.unsettled(Open::Type, why),
            }
        }
    }

    /// The compiler reads a `Box` through a raw pointer of its own.
    fn own_pointer(&self, t: Ty<'tcx>) -> bool {
        let own = |l| compiler_pointer(self.body, l) || check_of_a_box(self.body, &Operand::Copy(Place::from(l)));
        t.is_raw_ptr() && self.body.local_decls.iter_enumerated().filter(|(_, l)| l.ty == t).all(|(l, _)| own(l))
    }

    /// A type with everything it is written with, and what that brings into a type of the library; a struct of the product is not
    /// opened, its fields are seen when used.
    fn written_with(&self, ty: Ty<'tcx>) -> Resolved<Vec<Ty<'tcx>>> {
        let (mut seen, mut todo) = (vec![], vec![ty]);
        while let Some(t) = todo.pop() {
            if seen.contains(&t) {
                continue;
            }
            seen.push(t);
            match t.kind() {
                TyKind::Adt(a, args) if !a.is_phantom_data() => {
                    todo.extend(args.types());
                    if library(self.unit.tcx, a.did()) {
                        todo.extend(self.step.brought(*a, args)?);
                    }
                }
                TyKind::Ref(_, t, _) | TyKind::RawPtr(t, _) | TyKind::Array(t, _) | TyKind::Slice(t) => todo.push(*t),
                TyKind::Tuple(ts) => todo.extend(ts.iter()),
                _ => {}
            }
        }
        Ok(seen)
    }

    fn statement(&mut self, s: &StatementKind<'tcx>) -> Resolved<()> {
        self.construct("StatementKind", variants::statement(s), &[]);
        match s {
            StatementKind::Assign(a) => {
                self.place(&a.0);
                self.rvalue(&a.1)?;
            }
            StatementKind::Intrinsic(i) => self.construct("NonDivergingIntrinsic", variants::intrinsic(i), &[]),
            _ => {}
        }
        Ok(())
    }

    fn place(&mut self, p: &Place<'tcx>) {
        let tcx = self.unit.tcx;
        for (base, e) in p.iter_projections() {
            let t = base.ty(&self.body.local_decls, tcx).ty;
            let own = || base.projection.is_empty() && compiler_pointer(self.body, base.local);
            let maybe = || t.ty_adt_def().is_some_and(|a| tcx.lang_items().maybe_uninit() == Some(a.did()));
            let holds = [(Condition::NotARawPointer, !t.is_raw_ptr() || own()), (Condition::NotAUnion, !t.is_union() || maybe())];
            self.construct("ProjectionElem", variants::projection(&e), &holds);
        }
    }

    fn operand(&mut self, o: &Operand<'tcx>) -> Resolved<()> {
        self.construct("Operand", variants::operand(o), &[]);
        let tcx = self.unit.tcx;
        match o {
            Operand::Copy(p) | Operand::Move(p) => self.place(p),
            Operand::Constant(c) => {
                if let Some(d) = c.check_static_ptr(tcx) {
                    match self.step.item(d) {
                        Err(why) => self.unsettled(Open::Type, why),
                        Ok(ty) => {
                            if self.product {
                                let (mutable, frozen) = (tcx.is_mutable_static(d), ty.is_freeze(tcx, self.step.env));
                                let def = self.unit.def(d);
                                self.add(What::Static { def, mutable, frozen });
                            }
                            self.lead(Node::Code(Instance::new_raw(d, ty::List::empty())));
                        }
                    }
                } else if let Const::Unevaluated(u, _) = c.const_ {
                    self.lead(constant(self.step, u.def, u.args, u.promoted));
                }
                // A function handed on by its type: whoever gets it may call it, from a body that is only walked.
                if let TyKind::FnDef(d, a) = c.const_.ty().kind()
                    && let Some(hidden) = self.callee(*d, erased(tcx, a))?
                {
                    self.hidden(hidden);
                }
            }
            Operand::RuntimeChecks(RuntimeChecks::OverflowChecks) => self.shared_check(),
            Operand::RuntimeChecks(_) => {}
        }
        Ok(())
    }

    /// An overflow check in a body of the library is the one of the crate that compiled the copy.
    fn shared_check(&mut self) { self.row.shared_check |= !self.product; }

    fn hidden(&mut self, d: DefId) {
        if self.product {
            let def = self.unit.def(d);
            self.add(What::Hidden(def));
        }
    }

    /// A function that is called here, or handed to somebody who may call it. Gives the method if a trait object hides the code.
    fn callee(&mut self, d: DefId, a: GenericArgsRef<'tcx>) -> Resolved<Option<DefId>> {
        match self.step.runs(d, a) {
            Ok(Runs::Code(i)) => {
                if self.product && library(self.unit.tcx, i.def_id()) {
                    let what = What::Calls {
                        def: self.unit.def(i.def_id()),
                        given: self.unit.given(self.step, self.owner, i.args)?,
                        lookups: self.lookups(i)?,
                    };
                    self.add(what);
                }
                self.lead(Node::Code(i));
                Ok(None)
            }
            Ok(Runs::Hidden(i)) => {
                self.lead(Node::Code(i));
                Ok(Some(i.def_id()))
            }
            Err(why) => {
                self.unsettled(Open::Call, why);
                Ok(None)
            }
        }
    }

    /// The keys that the function looks up by something else.
    fn lookups(&self, i: Instance<'tcx>) -> Resolved<Vec<facts::Lookup>> {
        let borrow = diagnostic(self.unit.tcx, sym::Borrow)?;
        let each = self.step.bounds(i, borrow).into_iter().map(|t| match self.step.arguments(t) {
            Ok(t) => facts::Lookup {
                key: t.type_at(0).to_string(),
                by: t.type_at(1).to_string(),
                borrow: self.step.written(borrow, &[t.type_at(0), t.type_at(1)]),
            },
            Err(why) => facts::Lookup { key: t.type_at(0).to_string(), by: t.type_at(1).to_string(), borrow: facts::Written::Unsettled(why) },
        });
        Ok(each.collect())
    }

    fn rvalue(&mut self, r: &Rvalue<'tcx>) -> Resolved<()> {
        let tcx = self.unit.tcx;
        let length = matches!(r, Rvalue::RawPtr(RawPtrKind::FakeForPtrMetadata, _));
        self.construct("Rvalue", variants::rvalue(r), &[(Condition::LengthOnly, length)]);
        match r {
            Rvalue::Use(o, _) | Rvalue::Repeat(o, _) | Rvalue::WrapUnsafeBinder(o, _) => self.operand(o)?,
            Rvalue::UnaryOp(op, o) => {
                let t = self.ty(o);
                let of = t.builtin_deref(true).unwrap_or(t);
                let slice = matches!(op, UnOp::PtrMetadata) && (of.is_slice() || of.is_str());
                self.construct("UnOp", variants::unop(op), &[(Condition::Scalars, scalar(t)), (Condition::Slice, slice)]);
                self.operand(o)?;
            }
            Rvalue::BinaryOp(op, o) => {
                let is = scalar(self.ty(&o.0));
                let constants = is && [&o.0, &o.1].iter().all(|o| matches!(o, Operand::Constant(_)));
                self.construct("BinOp", variants::binop(op), &[(Condition::Scalars, is), (Condition::Constants, constants)]);
                self.operand(&o.0)?;
                self.operand(&o.1)?;
            }
            Rvalue::Aggregate(k, os) => {
                let union = matches!(**k, AggregateKind::Adt(d, ..) if tcx.def_kind(d) == DefKind::Union);
                self.construct("AggregateKind", variants::aggregate(k), &[(Condition::NotAUnion, !union)]);
                match **k {
                    AggregateKind::Closure(d, a) => self.lead(Node::Code(self.step.closure(d, a, None))),
                    AggregateKind::Coroutine(d, a) | AggregateKind::CoroutineClosure(d, a) => self.lead(Node::Code(Instance::new_raw(d, a))),
                    _ => {}
                }
                os.iter().try_for_each(|o| self.operand(o))?;
            }
            Rvalue::Ref(_, _, p) | Rvalue::CopyForDeref(p) | Rvalue::Discriminant(p) | Rvalue::RawPtr(_, p) => self.place(p),
            Rvalue::ThreadLocalRef(_) | Rvalue::Reborrow(..) => {}
            Rvalue::Cast(kind, o, to) => self.cast(kind, o, *to)?,
        }
        Ok(())
    }

    fn cast(&mut self, kind: &CastKind, o: &Operand<'tcx>, to: Ty<'tcx>) -> Resolved<()> {
        let tcx = self.unit.tcx;
        let from = self.ty(o);
        let holds = [
            (Condition::ArrayToSlice, slice_of_array(from, to)),
            (Condition::NoFunctionPointer, !(from.is_fn_ptr() || to.is_fn_ptr())),
            (Condition::CheckOfABox, check_of_a_box(self.body, o)),
        ];
        self.construct("CastKind", variants::cast(kind), &holds);
        match (kind, from.kind()) {
            (CastKind::PointerCoercion(PointerCoercion::ReifyFnPointer(_), _), TyKind::FnDef(d, a)) => {
                if let Some(d) = self.callee(*d, erased(tcx, a))? {
                    self.hidden(d);
                }
            }
            (CastKind::PointerCoercion(PointerCoercion::ClosureFnPointer(_), _), TyKind::Closure(d, a)) => {
                self.lead(Node::Code(self.step.closure(*d, a, Some(ty::ClosureKind::FnOnce))));
            }
            // Making a trait object leads to each function of its table, and to the code at its end.
            (CastKind::PointerCoercion(PointerCoercion::Unsize, _), _) => match self.step.table(from, to) {
                Ok(all) => all.into_iter().for_each(|i| self.lead(Node::Code(i))),
                Err(why) => self.unsettled(Open::EndOrTable, why),
            },
            _ => {}
        }
        self.operand(o)
    }

    fn terminator(&mut self, t: &TerminatorKind<'tcx>) -> Resolved<()> {
        let tcx = self.unit.tcx;
        let name = variants::terminator(t);
        match t {
            TerminatorKind::Call { func, args, .. } | TerminatorKind::TailCall { func, args, .. } => {
                let named = match self.ty(func).kind() {
                    TyKind::FnDef(d, a) => Some((*d, erased(tcx, a))),
                    _ => None,
                };
                let known = named.is_some_and(|(d, a)| !matches!(self.step.runs(d, a), Ok(Runs::Hidden(_))));
                self.construct("TerminatorKind", name, &[(Condition::KnownTarget, known)]);
                if let Some((d, a)) = named {
                    let before = self.row.next.len();
                    self.callee(d, a)?;
                    self.row.next[before..].iter_mut().for_each(|e| e.call = true);
                }
                args.iter().try_for_each(|a| self.operand(&a.node))?;
                // A function that its type names is led to above. A constant that holds a pointer to one is read like any other.
                if named.is_none() || !matches!(func, Operand::Constant(_)) {
                    self.operand(func)?;
                }
            }
            TerminatorKind::Drop { place, .. } => {
                self.construct("TerminatorKind", name, &[]);
                match self.step.drop_code(place.ty(&self.body.local_decls, tcx).ty) {
                    Ok(Some(i)) => self.lead(Node::Code(i)),
                    Ok(None) => {}
                    Err(why) => self.unsettled(Open::EndOrTable, why),
                }
            }
            TerminatorKind::Assert { msg, cond, .. } => {
                self.construct("TerminatorKind", name, &[]);
                self.construct("AssertKind", variants::assertion(msg), &[]);
                self.operand(cond)?;
                if msg.is_optional_overflow_check() {
                    self.shared_check();
                }
            }
            TerminatorKind::SwitchInt { discr, .. } => {
                self.construct("TerminatorKind", name, &[]);
                self.operand(discr)?;
            }
            _ => self.construct("TerminatorKind", name, &[]),
        }
        Ok(())
    }
}
