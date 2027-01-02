//! The instance graph of page 1 and the effect sets of page 2.
//!
//! The old rules and the new ones read the same graph, and the old ones never change. So what the new ones see beside it is read
//! only for them (`seen`): the table of an object at the end of a struct, the value of a constant, and the value of a static of
//! another crate. Each of these is taken as the compiler itself takes it when it collects the code of a program.
use crate::rules::Rules;
use crate::step::Step;
use crate::types::{flags, is_std, path, too_large};
use rustc_hir::def::DefKind;
use rustc_hir::def_id::DefId;
use rustc_middle::mir::{
    self, Body, CastKind, ConstValue, Operand, ProjectionElem, Rvalue, StatementKind, TerminatorKind,
};
use rustc_middle::mir::interpret::{AllocId, Allocation, GlobalAlloc, Scalar};
use rustc_middle::mir::visit::Visitor;
use rustc_middle::ty::adjustment::PointerCoercion;
use rustc_middle::ty::{self, EarlyBinder, Instance, InstanceKind, Ty, TyCtxt, TyKind, TypingEnv};
use std::collections::{BTreeMap, HashMap, HashSet};

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Shape<'tcx> {
    Pointer(Ty<'tcx>),
    Method(DefId),
}

pub struct Node<'tcx> {
    pub own: Vec<(&'static str, String)>,
    pub calls: Vec<(usize, Instance<'tcx>)>,
    pub indirect: Vec<Shape<'tcx>>,
    pub reify: Vec<(Instance<'tcx>, Shape<'tcx>)>,
    pub body: Option<Body<'tcx>>,
}

pub struct Graph<'tcx> {
    pub tcx: TyCtxt<'tcx>,
    pub nodes: HashMap<Instance<'tcx>, Node<'tcx>>,
    pub order: Vec<Instance<'tcx>>,
    pub catalog: HashMap<String, Vec<&'static str>>,
    /// Why the graph was not read to its end.
    cut: Option<String>,
    /// For the new rules: the step that they take.
    seen: Option<Step<'tcx>>,
}

/// As many instances a graph may have.
pub const INSTANCES: usize = 20_000;

const KINDS: &[&str] = &[
    "fs_read", "fs_write", "net", "clock", "process", "random", "env", "state", "panic", "unknown",
];

fn env<'tcx>() -> TypingEnv<'tcx> {
    TypingEnv::fully_monomorphized()
}

fn catalog() -> HashMap<String, Vec<&'static str>> {
    let Some(file) = std::env::var_os("ATTACKS_CATALOG") else {
        return HashMap::new();
    };
    let text = std::fs::read_to_string(file).expect("catalog.tsv");
    text.lines()
        .filter(|l| !l.starts_with('#') && !l.trim().is_empty())
        .map(|l| {
            let mut c = l.split('\t');
            let (name, kinds) = (c.next().unwrap(), c.next().expect("effects"));
            let kinds = kinds.split(',').filter(|k| *k != "-");
            (
                name.to_owned(),
                kinds
                    .map(|k| *KINDS.iter().find(|x| **x == k).expect("a kind of page 2"))
                    .collect(),
            )
        })
        .collect()
}

/// What a piece of memory points to.
fn pointed(memory: &Allocation) -> Vec<AllocId> { memory.provenance().ptrs().values().map(|p| p.alloc_id()).collect() }

struct Constants<'tcx>(Vec<mir::ConstOperand<'tcx>>);
impl<'tcx> Visitor<'tcx> for Constants<'tcx> {
    fn visit_const_operand(&mut self, c: &mir::ConstOperand<'tcx>, _: mir::Location) { self.0.push(*c); }
}

impl<'tcx> Graph<'tcx> {
    /// V: what the unit's roots can reach. Every function of the crate without type arguments is taken as a root.
    pub fn new(tcx: TyCtxt<'tcx>, rules: Rules) -> Self {
        let mut g = Graph {
            tcx,
            nodes: HashMap::new(),
            order: vec![],
            catalog: catalog(),
            cut: None,
            seen: (rules == Rules::New).then(|| Step::new(tcx, env(), "reach")),
        };
        let roots = tcx.hir_body_owners().filter(|d| {
            matches!(tcx.def_kind(*d), DefKind::Fn | DefKind::AssocFn)
                && !tcx.generics_of(*d).requires_monomorphization(tcx)
        });
        let mut todo: Vec<_> = roots.map(|d| Instance::mono(tcx, d.to_def_id())).collect();
        todo.reverse();
        while let Some(i) = todo.pop() {
            if g.nodes.contains_key(&i) {
                continue;
            }
            // A function that calls itself with a larger type has instances without end.
            if too_large(i.args) || g.nodes.len() >= INSTANCES {
                g.cut.get_or_insert_with(|| format!("instances without end, as of {}", path(tcx, i.def_id())));
                g.nodes.insert(i, Node { own: vec![], calls: vec![], indirect: vec![], reify: vec![], body: None });
                continue;
            }
            let mut node = g.read(i);
            if let Some(step) = g.seen
                && let Err(why) = g.more(step, i, &mut node)
            {
                g.cut.get_or_insert(why);
            }
            todo.extend(node.calls.iter().map(|c| c.1));
            todo.extend(node.reify.iter().map(|r| r.0));
            g.order.push(i);
            g.nodes.insert(i, node);
        }
        g
    }

    /// Was it read to its end?
    pub fn whole(&self) -> Result<(), String> { self.cut.clone().map_or(Ok(()), Err) }

    /// Everything that can run once one of these does: what it calls, and what it takes the address of.
    pub fn reached(&self, roots: &[DefId]) -> HashSet<Instance<'tcx>> {
        let mut todo: Vec<_> = self.order.iter().filter(|i| roots.contains(&i.def_id())).copied().collect();
        assert!(!todo.is_empty(), "no root");
        let mut seen = HashSet::new();
        while let Some(i) = todo.pop() {
            if seen.insert(i) {
                let node = &self.nodes[&i];
                todo.extend(node.calls.iter().map(|c| c.1).chain(node.reify.iter().map(|r| r.0)));
            }
        }
        seen
    }

    fn body(&self, i: Instance<'tcx>) -> Option<Body<'tcx>> {
        let tcx = self.tcx;
        let body = match i.def {
            InstanceKind::Item(d) => {
                if matches!(tcx.def_kind(d), DefKind::Static { .. }) {
                    // One of another crate has a value, which `more` reads, and no body.
                    d.as_local().map(|d| tcx.mir_for_ctfe(d))?
                } else if tcx.is_foreign_item(d) || !tcx.is_mir_available(d) {
                    return None;
                } else {
                    tcx.instance_mir(i.def)
                }
            }
            InstanceKind::Intrinsic(_) | InstanceKind::LlvmIntrinsic(_) | InstanceKind::Virtual(..) => {
                return None;
            }
            InstanceKind::Shim(_) => tcx.instance_mir(i.def),
        };
        Some(i.instantiate_mir_and_normalize_erasing_regions(
            tcx,
            env(),
            EarlyBinder::bind(tcx, body.clone()),
        ))
    }

    fn read(&self, i: Instance<'tcx>) -> Node<'tcx> {
        let mut n = Node {
            own: vec![],
            calls: vec![],
            indirect: vec![],
            reify: vec![],
            body: self.body(i),
        };
        let Some(body) = n.body.take() else { return n };
        self.edges(&body, &mut n);
        n.body = Some(body);
        n
    }

    fn edges(&self, body: &Body<'tcx>, n: &mut Node<'tcx>) {
        let tcx = self.tcx;
        for (bb, data) in body.basic_blocks.iter_enumerated() {
            for s in &data.statements {
                if let StatementKind::Assign(a) = &s.kind {
                    self.place(body, a.0, n);
                    self.rvalue(body, &a.1, n);
                }
            }
            let Some(t) = &data.terminator else { continue };
            match &t.kind {
                TerminatorKind::Assert { msg, .. } => n
                    .own
                    .push(("panic", format!("assert({})", crate::variants::assertion(msg)))),
                TerminatorKind::InlineAsm { .. } => n.own.push(("unknown", "asm".into())),
                TerminatorKind::Drop { place, .. } => {
                    let ty = place.ty(&body.local_decls, tcx).ty;
                    if let TyKind::Dynamic(..) = ty.kind() {
                        n.own.push(("unknown", "drop of a trait object".into()));
                    } else if ty.needs_drop(tcx, env()) {
                        n.calls.push((bb.index(), Instance::resolve_drop_glue(tcx, ty)));
                    }
                }
                TerminatorKind::Call {
                    func, args, target, ..
                } => {
                    for a in args {
                        self.operand(&a.node, n);
                    }
                    self.operand(func, n);
                    match func.ty(&body.local_decls, tcx).kind() {
                        TyKind::FnDef(d, a) => {
                            let a = a.no_bound_vars().expect("erased");
                            let callee = Instance::expect_resolve(tcx, env(), *d, a, t.source_info.span);
                            match callee.def {
                                InstanceKind::Virtual(m, _) => n.indirect.push(Shape::Method(m)),
                                _ => n.calls.push((bb.index(), callee)),
                            }
                        }
                        TyKind::FnPtr(..) => n.indirect.push(Shape::Pointer(func.ty(&body.local_decls, tcx))),
                        _ => {}
                    }
                    if target.is_none() {
                        n.own.push(("panic", "a call that does not return".into()));
                    }
                }
                _ => {}
            }
        }
    }

    /// What the new rules see of a body beside that: code that a constant, a static, a tail call or assembly brings in, and
    /// the table of an object behind any number of structs.
    fn more(&self, step: Step<'tcx>, i: Instance<'tcx>, n: &mut Node<'tcx>) -> Result<(), String> {
        let tcx = self.tcx;
        if let InstanceKind::Item(d) = i.def
            && matches!(tcx.def_kind(d), DefKind::Static { .. })
            && !tcx.is_foreign_item(d)
            && let Ok(value) = tcx.eval_static_initializer(d)
        {
            self.values(step, pointed(value.inner()), n)?;
        }
        let Some(body) = n.body.take() else { return Ok(()) };
        let found = self.constants(step, &body, n);
        for data in body.basic_blocks.iter() {
            for s in &data.statements {
                if let StatementKind::Assign(a) = &s.kind
                    && let Rvalue::Cast(CastKind::PointerCoercion(PointerCoercion::Unsize, _), o, to) = &a.1
                {
                    let table = step.table(o.ty(&body.local_decls, tcx), *to)?;
                    n.reify.extend(table.into_iter().map(|f| (f, Shape::Method(f.def_id()))));
                }
            }
            match data.terminator.as_ref().map(|t| &t.kind) {
                Some(TerminatorKind::TailCall { func, .. }) => {
                    if let TyKind::FnDef(d, a) = func.ty(&body.local_decls, tcx).kind() {
                        n.calls.push((0, step.code(*d, a.no_bound_vars().expect("erased"))?));
                    }
                }
                Some(TerminatorKind::InlineAsm { operands, .. }) => {
                    for o in operands {
                        if let mir::InlineAsmOperand::SymFn { value } = o
                            && let TyKind::FnDef(d, a) = value.const_.ty().kind()
                        {
                            n.calls.push((0, step.code(*d, a.no_bound_vars().expect("erased"))?));
                        }
                    }
                }
                _ => {}
            }
        }
        n.body = Some(body);
        found
    }

    /// What the constants that a body names point to, the promoted ones too. Each is evaluated, as it is when its code is made.
    fn constants(&self, step: Step<'tcx>, body: &Body<'tcx>, n: &mut Node<'tcx>) -> Result<(), String> {
        let (mut named, mut values) = (Constants(vec![]), vec![]);
        named.visit_body(body);
        for c in named.0 {
            match step.value(&c)? {
                ConstValue::Scalar(Scalar::Ptr(p, _)) => values.push(p.provenance.alloc_id()),
                ConstValue::Indirect { alloc_id, .. } | ConstValue::Slice { alloc_id, .. } => values.push(alloc_id),
                _ => {}
            }
        }
        self.values(step, values, n)
    }

    /// Everything that a value in memory points to: functions, statics, and the tables of trait objects.
    fn values(&self, step: Step<'tcx>, mut todo: Vec<AllocId>, n: &mut Node<'tcx>) -> Result<(), String> {
        let mut seen = HashSet::new();
        while let Some(a) = todo.pop() {
            if !seen.insert(a) {
                continue;
            }
            match self.tcx.global_alloc(a) {
                GlobalAlloc::Function { instance } => n.calls.push((0, instance)),
                GlobalAlloc::Static(d) => n.calls.push((0, Instance::new_raw(d, ty::List::empty()))),
                GlobalAlloc::Memory(m) => todo.extend(pointed(m.inner())),
                GlobalAlloc::VTable(of, preds) => n.calls.extend(step.entries(of, preds)?.into_iter().map(|f| (0, f))),
                _ => {}
            }
        }
        Ok(())
    }

    fn place(&self, body: &Body<'tcx>, p: mir::Place<'tcx>, n: &mut Node<'tcx>) {
        for (base, e) in p.iter_projections() {
            let t = base.ty(&body.local_decls, self.tcx).ty;
            if matches!(e, ProjectionElem::Deref) && t.is_raw_ptr() {
                n.own.push(("unknown", "deref_raw".into()));
            }
            if matches!(e, ProjectionElem::Field(..)) && t.is_union() {
                n.own.push(("unknown", "union_read".into()));
            }
        }
    }

    fn operand(&self, o: &Operand<'tcx>, n: &mut Node<'tcx>) {
        if let Operand::Constant(c) = o
            && let Some(d) = c.check_static_ptr(self.tcx)
        {
            let ty = self.tcx.type_of(d).instantiate_identity().skip_norm_wip();
            let ty = self.tcx.erase_and_anonymize_regions(ty);
            if self.tcx.is_mutable_static(d) || flags(self.tcx, ty, true).contains("cell") {
                n.own.push(("state", format!("static {}", path(self.tcx, d))));
            }
            if d.is_local() {
                n.calls.push((0, Instance::new_raw(d, ty::List::empty())));
            }
        }
    }

    fn rvalue(&self, body: &Body<'tcx>, r: &Rvalue<'tcx>, n: &mut Node<'tcx>) {
        let tcx = self.tcx;
        match r {
            Rvalue::Use(o, _)
            | Rvalue::Repeat(o, _)
            | Rvalue::UnaryOp(_, o)
            | Rvalue::WrapUnsafeBinder(o, _) => self.used(body, o, n),
            Rvalue::BinaryOp(_, o) => {
                self.used(body, &o.0, n);
                self.used(body, &o.1, n);
            }
            Rvalue::Aggregate(_, os) => os.iter().for_each(|o| self.used(body, o, n)),
            Rvalue::Ref(_, _, p)
            | Rvalue::CopyForDeref(p)
            | Rvalue::Discriminant(p)
            | Rvalue::RawPtr(_, p) => self.place(body, *p, n),
            Rvalue::ThreadLocalRef(d) => n.own.push(("state", format!("thread-local {}", path(tcx, *d)))),
            Rvalue::Reborrow(..) => {}
            Rvalue::Cast(kind, o, to) => {
                self.used(body, o, n);
                let from = o.ty(&body.local_decls, tcx);
                match kind {
                    CastKind::Transmute => n.own.push(("unknown", "transmute".into())),
                    CastKind::PointerExposeProvenance => n.own.push(("random", "ptr_to_int".into())),
                    CastKind::PointerWithExposedProvenance => n.own.push(("unknown", "int_to_ptr".into())),
                    CastKind::PointerCoercion(PointerCoercion::ReifyFnPointer(_), _) => {
                        if let TyKind::FnDef(d, a) = from.kind()
                            && let Some(f) =
                                Instance::resolve_for_fn_ptr(tcx, env(), *d, a.no_bound_vars().unwrap())
                        {
                            n.reify.push((f, Shape::Pointer(*to)));
                        }
                    }
                    CastKind::PointerCoercion(PointerCoercion::ClosureFnPointer(_), _) => {
                        if let TyKind::Closure(d, a) = from.kind() {
                            n.reify.push((
                                Instance::resolve_closure(tcx, *d, a, ty::ClosureKind::FnOnce),
                                Shape::Pointer(*to),
                            ));
                        }
                    }
                    CastKind::PointerCoercion(PointerCoercion::Unsize, _) => self.vtable(from, *to, n),
                    _ => {}
                }
            }
        }
    }

    fn used(&self, body: &Body<'tcx>, o: &Operand<'tcx>, n: &mut Node<'tcx>) {
        self.operand(o, n);
        if let Operand::Copy(p) | Operand::Move(p) = o {
            self.place(body, *p, n);
        }
    }

    /// An entry of a trait object's table for each method, and its drop code.
    fn vtable(&self, from: Ty<'tcx>, to: Ty<'tcx>, n: &mut Node<'tcx>) {
        let tcx = self.tcx;
        let inner = |t: Ty<'tcx>| match t.kind() {
            TyKind::Adt(_, a) => a.types().next(),
            _ => t.builtin_deref(true),
        };
        let (Some(f), Some(t)) = (inner(from), inner(to)) else {
            return;
        };
        let (TyKind::Dynamic(preds, _), false) = (t.kind(), matches!(f.kind(), TyKind::Dynamic(..))) else {
            return;
        };
        if f.needs_drop(tcx, env()) {
            let glue = Instance::resolve_drop_glue(tcx, f);
            n.reify.push((glue, Shape::Method(glue.def_id())));
        }
        if let Some(principal) = preds.principal() {
            let tr = tcx.instantiate_bound_regions_with_erased(principal.with_self_ty(tcx, f));
            for entry in tcx.vtable_entries(tr) {
                if let ty::VtblEntry::Method(m) = entry {
                    // The shape is the trait's method; the target is the implementation.
                    let shape = match tcx.trait_item_of(m.def_id()) {
                        Some(d) => d,
                        None => m.def_id(),
                    };
                    n.reify.push((*m, Shape::Method(shape)));
                }
            }
        }
    }

    pub fn targets(&self, s: Shape<'tcx>) -> Vec<Instance<'tcx>> {
        let all = self.order.iter().flat_map(|i| &self.nodes[i].reify);
        all.filter(|(_, t)| *t == s).map(|(i, _)| *i).collect()
    }

    /// The least fixed point, as reachability (E1): each kind with the first place it comes from.
    pub fn effect(&self, f: Instance<'tcx>) -> BTreeMap<&'static str, String> {
        let (mut seen, mut out) = (HashSet::new(), BTreeMap::new());
        // `audited`: below a catalogue entry, where the standard library's own operations are not charged again.
        let mut todo = vec![(f, false)];
        while let Some((i, audited)) = todo.pop() {
            if !seen.insert((i, audited)) {
                continue;
            }
            let name = path(self.tcx, i.def_id());
            let mut audited = audited && is_std(self.tcx, i.def_id());
            if let Some(kinds) = self.catalog.get(&name) {
                for k in kinds {
                    out.entry(*k).or_insert_with(|| format!("catalogue: {name}"));
                }
                audited = true;
            }
            let Some(node) = self.nodes.get(&i) else { continue };
            if node.body.is_none() && !audited {
                out.entry("unknown").or_insert_with(|| format!("no body: {name}"));
            }
            if !audited {
                for (k, why) in &node.own {
                    out.entry(k).or_insert_with(|| format!("{why} in {name}"));
                }
            }
            todo.extend(node.calls.iter().map(|c| (c.1, audited)));
            if !audited {
                for s in &node.indirect {
                    todo.extend(self.targets(*s).into_iter().map(|t| (t, false)));
                }
            }
        }
        out
    }

    /// Which catalogue entries the answer rests on.
    pub fn entries_used(&self, f: Instance<'tcx>) -> Vec<String> {
        let (mut seen, mut out) = (HashSet::new(), vec![]);
        let mut todo = vec![f];
        while let Some(i) = todo.pop() {
            if !seen.insert(i) {
                continue;
            }
            let name = path(self.tcx, i.def_id());
            if self.catalog.contains_key(&name) {
                if !out.contains(&name) {
                    out.push(name);
                }
                continue;
            }
            if let Some(node) = self.nodes.get(&i) {
                todo.extend(node.calls.iter().map(|c| c.1));
            }
        }
        out.sort();
        out
    }
}
