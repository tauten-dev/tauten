//! The tables of one unit: every function of the crate, every body that one leads to, and every type that a signature holds.
//!
//! A body of the product (or of any crate that did not come with the compiler) is written down operation by operation. A body of
//! the library is only walked, to find the code that the product supplied: a `clone`, a comparison, a closure, a drop.
use crate::body;
use crate::step::{Resolved, Step, as_written, came_with_the_compiler, derived, diagnostic, library, printed, too_large};
use crate::variants;
use rustc_hir::def::DefKind;
use rustc_hir::def_id::{CrateNum, DefId, LOCAL_CRATE};
use rustc_middle::middle::codegen_fn_attrs::CodegenFnAttrFlags;
use rustc_middle::middle::privacy::Level;
use rustc_middle::mir::Promoted;
use rustc_middle::mir::interpret::ErrorHandled;
use rustc_middle::ty::{self, EarlyBinder, GenericArgsRef, Instance, InstanceKind, ShimKind, Ty, TyCtxt, TyKind, TypeVisitableExt};
use rustc_span::{LocalExpnId, Span, Symbol, sym};
use std::collections::{HashMap, HashSet};
use std::hash::Hash;
use tauten_facts as facts;

/// One body: an instance, or a constant (with the number of the value that the compiler promoted out of it).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Node<'tcx> {
    Code(Instance<'tcx>),
    Constant(DefId, GenericArgsRef<'tcx>, Option<Promoted>),
}

impl<'tcx> Node<'tcx> {
    pub fn def(self) -> DefId {
        match self {
            Node::Code(i) => i.def_id(),
            Node::Constant(d, ..) => d,
        }
    }
    pub fn args(self) -> GenericArgsRef<'tcx> {
        match self {
            Node::Code(i) => i.args,
            Node::Constant(_, args, _) => args,
        }
    }
}

/// The function whose parameters are open in a body or a type; none where nothing is open. What is not open is read once for all.
type Owner = Option<DefId>;

/// Rows that are written once, each with a number.
struct Table<K, R> {
    known: HashMap<K, u32>,
    rows: Vec<R>,
}
impl<K: Hash + Eq, R> Table<K, R> {
    fn new() -> Self { Table { known: HashMap::new(), rows: vec![] } }
    fn add(&mut self, key: K, row: impl FnOnce() -> R) -> u32 {
        *self.known.entry(key).or_insert_with(|| {
            self.rows.push(row());
            u32::try_from(self.rows.len() - 1).expect("fewer rows than 2^32")
        })
    }
}

pub struct Unit<'tcx> {
    pub tcx: TyCtxt<'tcx>,
    files: Table<String, String>,
    crates: Table<CrateNum, facts::Crate>,
    defs: Table<DefId, facts::Def>,
    types: Table<(Owner, Ty<'tcx>), facts::Type>,
    /// Of each row of `types`, what it stands for.
    typed: Vec<(Owner, Ty<'tcx>)>,
    constructs: Table<facts::Construct, facts::Construct>,
    given: Table<(Owner, Vec<Ty<'tcx>>), Vec<facts::Given>>,
    bodies: Table<(Owner, Node<'tcx>), facts::Body>,
    nodes: Vec<(Owner, Node<'tcx>)>,
}

impl<'tcx> Unit<'tcx> {
    pub fn read(tcx: TyCtxt<'tcx>, mut header: facts::Header) -> Resolved<facts::Facts> {
        let mut u = Unit {
            tcx,
            files: Table::new(),
            crates: Table::new(),
            defs: Table::new(),
            types: Table::new(),
            typed: vec![],
            constructs: Table::new(),
            given: Table::new(),
            bodies: Table::new(),
            nodes: vec![],
        };
        u.krate(LOCAL_CRATE);
        for c in tcx.crates(()).iter().filter(|c| !came_with_the_compiler(tcx, **c)) {
            header.beside.push(u.krate(*c));
        }
        let mut functions = vec![];
        let mut constants = vec![];
        // Every body that the compiler has. A closure in a function, and a constant without a name in one, the function leads to.
        for d in tcx.hir_body_owners() {
            let d = d.to_def_id();
            match tcx.def_kind(d) {
                DefKind::Fn | DefKind::AssocFn => functions.push(u.function(d)?),
                DefKind::Closure if !matches!(tcx.def_kind(tcx.typeck_root_def_id(d)), DefKind::Fn | DefKind::AssocFn) => functions.push(u.closure(d)?),
                DefKind::Const { .. } | DefKind::AssocConst { .. } | DefKind::Static { .. } => constants.push(u.constant(d)?),
                _ => {}
            }
        }
        let mut written = vec![];
        for d in tcx.hir_crate_items(()).definitions() {
            if let Some(spot) = u.spot(d.to_def_id()) {
                written.push((u.def(d.to_def_id()), spot));
            }
        }
        let mut direct = vec![];
        for f in functions.iter().filter(|f| f.marked) {
            u.direct(f.body, &mut direct);
        }
        let implementations = u.implementations();
        let items = u.items();
        Ok(facts::Facts {
            header,
            functions,
            constants,
            direct,
            implementations,
            written,
            items,
            files: u.files.rows,
            crates: u.crates.rows,
            defs: u.defs.rows,
            types: u.types.rows,
            constructs: u.constructs.rows,
            given: u.given.rows,
            bodies: u.bodies.rows,
        })
    }

    fn function(&mut self, d: DefId) -> Resolved<facts::Function> {
        let tcx = self.tcx;
        let root = as_written(tcx, d);
        let body = self.node(Some(d), Node::Code(root));
        self.walk(body)?;
        let step = Step::within(tcx, d);
        let sig = tcx.instantiate_bound_regions_with_erased(tcx.fn_sig(d).instantiate_identity().skip_norm_wip());
        let owner = Some(d);
        let all: Vec<_> = sig.inputs_and_output.iter().map(|t| self.signed(step, owner, t)).collect::<Resolved<_>>()?;
        let (returns, takes) = all.split_last().ok_or("a signature without a result")?;
        self.answer(step, *returns, takes)?;
        Ok(facts::Function {
            body,
            at: self.place(tcx.def_span(d)),
            derived: derived(tcx, d),
            exported: of_a_trait(tcx, d) || d.as_local().is_some_and(|d| tcx.effective_visibilities(()).is_public_at_level(d, Level::ReachableThroughImplTrait)),
            marked: tcx.get_attrs_by_path(d, &[Symbol::intern("tauten"), Symbol::intern("law")]).next().is_some(),
            open: tcx.generics_of(d).requires_monomorphization(tcx),
            takes: takes.to_vec(),
            returns: *returns,
        })
    }

    /// A closure that stands in a constant. Whoever takes the constant can call it.
    fn closure(&mut self, d: DefId) -> Resolved<facts::Function> {
        let tcx = self.tcx;
        let TyKind::Closure(_, args) = tcx.type_of(d).instantiate_identity().skip_norm_wip().kind() else { return Err("a closure without its type".into()) };
        let args = tcx.erase_and_anonymize_regions(*args);
        let step = Step::within(tcx, d);
        let body = self.node(Some(d), Node::Code(step.closure(d, args, None)));
        self.walk(body)?;
        let sig = tcx.instantiate_bound_regions_with_erased(args.as_closure().sig());
        let all: Vec<_> = sig.inputs_and_output.iter().map(|t| self.signed(step, Some(d), t)).collect::<Resolved<_>>()?;
        let (returns, takes) = all.split_last().ok_or("a signature without a result")?;
        self.answer(step, *returns, takes)?;
        Ok(facts::Function {
            body,
            at: self.place(tcx.def_span(d)),
            derived: false,
            // No constant can call a closure, so it is there to be handed on. The facts say so too, for each way that is known.
            exported: true,
            marked: false,
            open: tcx.generics_of(tcx.typeck_root_def_id(d)).requires_monomorphization(tcx),
            takes: takes.to_vec(),
            returns: *returns,
        })
    }

    fn constant(&mut self, d: DefId) -> Resolved<facts::Constant> {
        let tcx = self.tcx;
        let node = match tcx.def_kind(d) {
            DefKind::Static { .. } => Node::Code(Instance::new_raw(d, ty::List::empty())),
            _ => Node::Constant(d, as_written(tcx, d).args, None),
        };
        let body = self.node(Some(d), node);
        self.walk(body)?;
        let holds = self.signed(Step::within(tcx, d), Some(d), tcx.type_of(d).instantiate_identity().skip_norm_wip())?;
        // The compiler can compute a constant that stands in something with a parameter, if it does not ask for the parameter.
        let open = !matches!(tcx.def_kind(d), DefKind::Static { .. }) && tcx.generics_of(d).requires_monomorphization(tcx) && matches!(tcx.const_eval_poly(d), Err(ErrorHandled::TooGeneric(_)));
        Ok(facts::Constant { body, at: self.place(tcx.def_span(d)), holds, open })
    }

    /// What the function of a law leads to itself. The library is passed through, since it calls what it is given; the end of a value is
    /// left out, since nothing that a law can ask for changes with it.
    fn direct(&self, law: facts::BodyId, all: &mut Vec<facts::Direct>) {
        let own = self.bodies.rows[law.index()].within;
        let (mut seen, mut todo) = (HashSet::from([law]), vec![law]);
        while let Some(n) = todo.pop() {
            let from = &self.bodies.rows[n.index()];
            for to in from.next.iter().map(|e| e.to).filter(|to| seen.insert(*to)).collect::<Vec<_>>() {
                let (row, (owner, node)) = (&self.bodies.rows[to.index()], self.nodes[to.index()]);
                let Node::Code(i) = node else { continue };
                if matches!(i.def, InstanceKind::Shim(ShimKind::DropGlue(..))) {
                    continue;
                }
                let library = library(self.tcx, i.def_id());
                if row.within == own || library {
                    todo.push(to);
                }
                // Of the library only what the law itself calls: how that does it, its specification says.
                if row.within != own && (!library || from.within == own) {
                    let step = owner.map_or_else(|| Step { tcx: self.tcx, env: ty::TypingEnv::fully_monomorphized() }, |d| Step::within(self.tcx, d));
                    let unique = self.tcx.fn_sig(i.def_id());
                    let unique = if matches!(i.def, InstanceKind::Item(_)) && self.tcx.def_kind(i.def_id()).is_fn_like() && !self.tcx.is_closure_like(i.def_id()) {
                        EarlyBinder::bind(self.tcx, unique.skip_binder()).instantiate(self.tcx, i.args).skip_norm_wip().skip_binder().inputs().iter().map(|t| matches!(step.normal(*t).unwrap_or(*t).kind(), TyKind::Ref(_, _, m) if m.is_mut())).collect()
                    } else {
                        vec![]
                    };
                    all.push(facts::Direct { law, to, source: in_source(step, i), unique });
                }
            }
        }
    }

    fn implementations(&mut self) -> Vec<facts::Implementation> {
        let tcx = self.tcx;
        let all = tcx.hir_crate_items(()).definitions().filter(|d| matches!(tcx.def_kind(*d), DefKind::Impl { .. }));
        let mut found = vec![];
        for d in all {
            let span = tcx.def_span(d);
            if !span.from_expansion() {
                found.push(facts::Implementation { at: self.byte(span), of: tcx.impl_opt_trait_id(d).map(|t| self.def(t)) });
            }
        }
        found
    }

    fn byte(&mut self, span: Span) -> facts::Spot {
        let at = self.tcx.sess.source_map().lookup_byte_offset(span.lo());
        let name = at.sf.name.prefer_local_unconditionally().to_string();
        facts::Spot { file: facts::FileId(self.files.add(name.clone(), || name)), byte: at.sf.original_relative_byte_pos(span.lo()).0 }
    }

    /// Where the name of a definition stands, if the product wrote it there and no macro did.
    fn spot(&mut self, d: DefId) -> Option<facts::Spot> {
        let span = self.tcx.def_ident_span(d).filter(|s| !s.from_expansion())?;
        Some(self.byte(span))
    }

    // Bodies.

    pub fn node(&mut self, owner: Owner, n: Node<'tcx>) -> facts::BodyId {
        let owner = owner.filter(|_| n.args().has_param());
        let (def, within) = (self.def(n.def()), self.def(self.tcx.typeck_root_def_id(n.def())));
        let id = self.bodies.add((owner, n), || facts::Body {
            def,
            within,
            constant: matches!(n, Node::Constant(..)),
            code: facts::Code::Unread,
            derived: false,
            cyclic: false,
            shared_check: false,
            uses: vec![],
            next: vec![],
        });
        if id as usize == self.nodes.len() {
            self.nodes.push((owner, n));
        }
        facts::BodyId(id)
    }

    /// Reads everything below a body, up to the limit.
    fn walk(&mut self, root: facts::BodyId) -> Resolved<()> {
        let (mut seen, mut todo) = (HashSet::from([root]), vec![root]);
        while let Some(n) = todo.pop() {
            if self.bodies.rows[n.index()].code == facts::Code::Unread {
                let (owner, node) = self.nodes[n.index()];
                let row = match too_large(node.args()) {
                    true => facts::Body { code: facts::Code::PastTheLimit, ..self.bodies.rows[n.index()].clone() },
                    false => body::read(self, owner, node, self.bodies.rows[n.index()].clone())?,
                };
                self.bodies.rows[n.index()] = row;
            }
            for e in &self.bodies.rows[n.index()].next {
                if seen.len() < facts::BODIES && seen.insert(e.to) {
                    todo.push(e.to);
                }
            }
        }
        Ok(())
    }

    // Types.

    /// The row of a type that is as the compiler takes it.
    pub fn ty(&mut self, owner: Owner, t: Ty<'tcx>) -> facts::TypeId {
        let owner = owner.filter(|_| t.has_param());
        if let Some(id) = self.types.known.get(&(owner, t)) {
            return facts::TypeId(*id);
        }
        let adt = t.ty_adt_def().map(|a| facts::Adt {
            def: self.def(a.did()),
            union: a.is_union(),
            cell: a.is_unsafe_cell(),
            variants: if a.is_enum() { u32::try_from(a.variants().len()).unwrap_or(u32::MAX) } else { 1 },
            arguments: vec![],
            fields: None,
            order: None,
        });
        let row = facts::Type {
            kind: format!("TyKind::{}", variants::ty(t.kind())),
            printed: ty::print::with_no_trimmed_paths!(t.to_string()),
            source: in_this_crate(t),
            adt,
            unique: matches!(t.kind(), TyKind::Ref(_, _, m) if m.is_mut()),
            parts: None,
        };
        self.typed.push((owner, t));
        facts::TypeId(self.types.add((owner, t), || row))
    }

    /// The row of a type of a signature, with everything below it, up to the limit.
    fn signed(&mut self, step: Step<'tcx>, owner: Owner, t: Ty<'tcx>) -> Resolved<facts::TypeId> {
        let root = match step.normal(t) {
            Ok(t) => self.ty(owner, t),
            Err(why) => {
                let id = self.ty(owner, self.tcx.erase_and_anonymize_regions(t));
                self.types.rows[id.index()].parts = Some(facts::Parts::Unsettled(why));
                return Ok(id);
            }
        };
        let (mut seen, mut todo) = (HashSet::from([root]), vec![root]);
        while let Some(id) = todo.pop() {
            if self.types.rows[id.index()].parts.is_none() {
                self.open(step, id)?;
            }
            let row = &self.types.rows[id.index()];
            let parts = match &row.parts {
                Some(facts::Parts::Are(all)) => all.as_slice(),
                _ => &[],
            };
            let arguments = row.adt.iter().flat_map(|a| &a.arguments);
            for p in parts.iter().chain(arguments) {
                if seen.len() < facts::TYPES && seen.insert(*p) {
                    todo.push(*p);
                }
            }
        }
        Ok(root)
    }

    /// What a function answers, and leaves behind a parameter: there the fields of the library's types are looked into as well, since a
    /// choice can stand in a private one.
    fn answer(&mut self, step: Step<'tcx>, returns: facts::TypeId, takes: &[facts::TypeId]) -> Resolved<()> {
        let after = takes.iter().filter(|t| self.types.rows[t.index()].unique);
        for root in std::iter::once(&returns).chain(after).copied().collect::<Vec<_>>() {
            let (mut seen, mut todo) = (HashSet::from([root]), vec![root]);
            while let Some(id) = todo.pop() {
                if self.types.rows[id.index()].parts.is_none() {
                    self.open(step, id)?;
                }
                let (owner, t) = self.typed[id.index()];
                if let TyKind::Adt(a, args) = t.kind()
                    && self.types.rows[id.index()].adt.as_ref().is_some_and(|a| a.fields.is_none())
                {
                    let (tcx, mut fields) = (self.tcx, vec![]);
                    for f in a.all_fields().filter(|_| library(tcx, a.did()) && !too_large(args)) {
                        let of = f.ty(tcx, args).skip_norm_wip();
                        fields.push(match step.normal(of) {
                            Ok(t) => self.ty(owner, t),
                            Err(why) => {
                                let id = self.ty(owner, self.tcx.erase_and_anonymize_regions(of));
                                self.types.rows[id.index()].parts = Some(facts::Parts::Unsettled(why));
                                id
                            }
                        });
                    }
                    self.types.rows[id.index()].adt.as_mut().ok_or("a struct without its row")?.fields = Some(fields);
                }
                let row = &self.types.rows[id.index()];
                let parts = match &row.parts {
                    Some(facts::Parts::Are(all)) => all.as_slice(),
                    _ => &[],
                };
                let inside = row.adt.iter().flat_map(|a| a.arguments.iter().chain(a.fields.iter().flatten()));
                for p in parts.iter().chain(inside) {
                    if seen.len() < facts::TYPES && seen.insert(*p) {
                        todo.push(*p);
                    }
                }
            }
        }
        Ok(())
    }

    fn open(&mut self, step: Step<'tcx>, id: facts::TypeId) -> Resolved<()> {
        let (owner, t) = self.typed[id.index()];
        let parts = match step.inside(t, true) {
            Ok(all) => facts::Parts::Are(all.into_iter().map(|t| self.ty(owner, t)).collect()),
            Err(why) => facts::Parts::Unsettled(why),
        };
        if let TyKind::Adt(a, args) = t.kind() {
            let order = step.written(diagnostic(self.tcx, sym::Ord)?, &[t]);
            let arguments = match library(self.tcx, a.did()) && !too_large(args) {
                true => args.types().map(|t| self.ty(owner, step.normal(t).unwrap_or(t))).collect(),
                false => vec![],
            };
            let adt = self.types.rows[id.index()].adt.as_mut().ok_or("a struct without its row")?;
            (adt.order, adt.arguments) = (Some(order), arguments);
        }
        self.types.rows[id.index()].parts = Some(parts);
        Ok(())
    }

    /// What the types hold that a function of the library is given: an iterator that the product wrote, or one of the library, by
    /// itself or as what a type of the product is made into. `&T` is asked beside `T`.
    pub fn given(&mut self, step: Step<'tcx>, owner: Owner, args: GenericArgsRef<'tcx>) -> Resolved<facts::GivenId> {
        let types: Vec<_> = args.types().collect();
        let owner = owner.filter(|_| types.iter().any(|t| t.has_param()));
        let key = (owner, types);
        if let Some(id) = self.given.known.get(&key) {
            return Ok(facts::GivenId(*id));
        }
        let mut found = vec![];
        for t in &key.1 {
            self.given_by(step, *t, &mut found)?;
        }
        Ok(facts::GivenId(self.given.add(key, || found)))
    }

    fn given_by(&mut self, step: Step<'tcx>, root: Ty<'tcx>, found: &mut Vec<facts::Given>) -> Resolved<()> {
        let (iterator, into) = (diagnostic(self.tcx, sym::Iterator)?, diagnostic(self.tcx, sym::IntoIterator)?);
        let (mut seen, mut todo) = (HashSet::new(), vec![root]);
        let mut add = |g| if !found.contains(&g) { found.push(g) };
        while let Some(t) = todo.pop() {
            let t = match step.normal(t) {
                Ok(t) => t,
                Err(why) => return Ok(add(facts::Given::Unsettled(why))),
            };
            if !seen.insert(t) {
                continue;
            }
            if seen.len() > facts::TYPES {
                return Ok(add(facts::Given::Unsettled(format!("more than {} types inside `{root}`", facts::TYPES))));
            }
            if matches!(t.kind(), TyKind::Param(_) | TyKind::Alias(..)) {
                add(facts::Given::Open(t.to_string()));
                continue;
            }
            if let Some(a) = t.ty_adt_def().filter(|a| library(self.tcx, a.did())) {
                add(facts::Given::Library(self.def(a.did())));
            }
            match step.written(iterator, &[t]) {
                facts::Written::ByHand | facts::Written::Derived => {
                    add(facts::Given::OwnIterator(t.to_string()));
                    continue;
                }
                facts::Written::Unsettled(why) => return Ok(add(facts::Given::Unsettled(why))),
                facts::Written::Library | facts::Written::Missing => {}
            }
            let inside = match step.written(into, &[t]) {
                // A type of the product that is made into an iterator: what it is made into, and no more of the type itself.
                facts::Written::ByHand => step.associated(into, "IntoIter", t).map(|t| vec![t]).ok_or_else(|| format!("nothing settles what `{t}` is made into")),
                facts::Written::Unsettled(why) => Err(why),
                _ => step.inside(t, false),
            };
            match inside {
                Ok(all) => todo.extend(all),
                Err(why) => return Ok(add(facts::Given::Unsettled(why))),
            }
        }
        Ok(())
    }

    // Names and places.

    pub fn krate(&mut self, c: CrateNum) -> facts::CrateId {
        let tcx = self.tcx;
        facts::CrateId(self.crates.add(c, || facts::Crate {
            name: tcx.crate_name(c).to_string(),
            id: tcx.stable_crate_id(c).as_u64(),
            came_with_the_compiler: came_with_the_compiler(tcx, c),
        }))
    }

    pub fn def(&mut self, d: DefId) -> facts::DefId {
        let (tcx, krate) = (self.tcx, self.krate(d.krate));
        facts::DefId(self.defs.add(d, || facts::Def { krate, path: definition(tcx, d), printed: printed(tcx, d) }))
    }

    pub fn construct(&mut self, c: facts::Construct) -> facts::ConstructId {
        if let Some(id) = self.constructs.known.get(&c) {
            return facts::ConstructId(*id);
        }
        facts::ConstructId(self.constructs.add(c.clone(), || c))
    }

    /// Where the product's text stands that a span comes from: for what a macro wrote, the line that calls the macro.
    pub fn place(&mut self, span: Span) -> facts::Place {
        let at = self.tcx.sess.source_map().lookup_char_pos(span.source_callsite().lo());
        let name = at.file.name.prefer_local_unconditionally().to_string();
        let line = u32::try_from(at.line).unwrap_or(u32::MAX);
        facts::Place { file: facts::FileId(self.files.add(name.clone(), || name)), line }
    }

    /// What the crate has that no body holds.
    fn items(&mut self) -> Vec<facts::Item> {
        let tcx = self.tcx;
        let mut found: Vec<(&str, Option<Span>)> = vec![];
        if !tcx.sess.edition().at_least_rust_2024() {
            found.push(("edition-2024", None));
        }
        for d in tcx.hir_crate_items(()).definitions() {
            let at = Some(tcx.def_span(d));
            match tcx.def_kind(d) {
                DefKind::GlobalAsm => found.push(("global_asm", at)),
                DefKind::Fn | DefKind::AssocFn | DefKind::Static { .. } => {
                    let a = tcx.codegen_fn_attrs(d);
                    let has = |flags| a.flags.intersects(flags);
                    let all = [
                        ("link_section", a.link_section.is_some()),
                        ("export_name", a.symbol_name.is_some()),
                        ("no_mangle", has(CodegenFnAttrFlags::NO_MANGLE)),
                        ("used", has(CodegenFnAttrFlags::USED_COMPILER | CodegenFnAttrFlags::USED_LINKER)),
                    ];
                    found.extend(all.into_iter().filter(|(_, has)| *has).map(|(name, _)| (name, at)));
                }
                _ => {}
            }
        }
        if std::iter::once(LOCAL_CRATE).chain(tcx.crates(()).iter().copied()).any(|c| tcx.has_global_allocator(c)) {
            found.push(("global_allocator", None));
        }
        found.extend(read_the_build(tcx));
        found.into_iter().map(|(name, at)| facts::Item { name: name.to_owned(), at: at.map(|s| self.place(s)) }).collect()
    }
}

/// The macros of the compiler that read the place or the environment of the build.
const OF_THE_BUILD: [&str; 9] = ["file!", "line!", "column!", "module_path!", "env!", "option_env!", "include!", "include_str!", "include_bytes!"];

/// Each call of one of them that the compiler expanded, whatever macro wrote it and whatever name it had there.
///
/// The compiler keeps a table with a row for each macro that it expanded, and the row names the definition of the macro. The chain of
/// expansions behind a span would not do: the value of `file!()`, `line!()` and `column!()` has the span of the outermost call, as if
/// it were written there (`rustc_builtin_macros::source_util`).
fn read_the_build(tcx: TyCtxt<'_>) -> Vec<(&'static str, Option<Span>)> {
    // A new row has the number of the rows before it.
    let count = LocalExpnId::fresh_empty().as_u32();
    (0..count).filter_map(|n| {
        let row = LocalExpnId::from_u32(n).expn_data();
        let name = row.macro_def_id.filter(|m| library(tcx, *m)).map(|m| tcx.item_name(m))?;
        let name = OF_THE_BUILD.iter().find(|b| b.strip_suffix('!') == Some(name.as_str()))?;
        Some((*name, Some(row.call_site)))
    }).collect()
}

/// A type with the whole path of each name, as a source of this crate can write it.
fn in_this_crate(t: impl std::fmt::Display) -> String { ty::print::with_crate_prefix!(ty::print::with_no_trimmed_paths!(t.to_string())) }

/// The function with its arguments, as a source of this crate can write it; none for one that has no such name.
fn in_source<'tcx>(step: Step<'tcx>, i: Instance<'tcx>) -> Option<String> {
    let (tcx, d) = (step.tcx, i.def_id());
    let InstanceKind::Item(_) = i.def else { return None };
    if !matches!(tcx.def_kind(d), DefKind::Fn | DefKind::AssocFn) || too_large(i.args) {
        return None;
    }
    let named = |t: Ty<'tcx>| !t.walk().filter_map(|a| a.as_type()).any(|t| matches!(t.kind(), TyKind::Closure(..) | TyKind::FnDef(..) | TyKind::Alias(..) | TyKind::Param(_)));
    let filled = |t: Ty<'tcx>| step.normal(EarlyBinder::bind(tcx, t).instantiate(tcx, i.args).skip_norm_wip()).ok().filter(|t| named(*t)).map(in_this_crate);
    let listed = |args: &[ty::GenericArg<'tcx>]| -> Option<Vec<String>> {
        let args = args.iter().filter(|a| a.as_region().is_none());
        args.map(|a| match a.as_type() {
            Some(t) => filled(t),
            None => Some(in_this_crate(a.as_const()?)),
        }).collect()
    };
    let generics = tcx.generics_of(d);
    // What stands for `impl Trait` in a parameter nobody can name.
    if generics.own_params.iter().any(|p| matches!(p.kind, ty::GenericParamDefKind::Type { synthetic: true, .. })) {
        return None;
    }
    let own = listed(&i.args[generics.parent_count..])?;
    let own = if own.is_empty() { String::new() } else { format!("::<{}>", own.join(", ")) };
    let of_trait = |t: DefId, args: &[ty::GenericArg<'tcx>]| -> Option<String> {
        let all = listed(args)?;
        let (this, with) = all.split_first()?;
        let with = if with.is_empty() { String::new() } else { format!("<{}>", with.join(", ")) };
        Some(format!("<{this} as {}{with}>", ty::print::with_crate_prefix!(ty::print::with_no_trimmed_paths!(tcx.def_path_str(t)))))
    };
    let name = tcx.item_name(d);
    Some(if let Some(t) = tcx.trait_impl_of_assoc(d) {
        let of = tcx.impl_trait_ref(t).instantiate(tcx, i.args).skip_norm_wip();
        format!("{}::{name}{own}", of_trait(of.def_id, of.args)?)
    } else if let Some(t) = tcx.trait_of_assoc(d) {
        format!("{}::{name}{own}", of_trait(t, &i.args[..generics.parent_count])?)
    } else if let Some(of) = tcx.inherent_impl_of_assoc(d) {
        format!("<{}>::{name}{own}", filled(tcx.type_of(of).instantiate_identity().skip_norm_wip())?)
    } else {
        format!("{}{own}", ty::print::with_crate_prefix!(ty::print::with_no_trimmed_paths!(tcx.def_path_str(d))))
    })
}

/// Is it a function of a trait, or of an implementation of one?
fn of_a_trait(tcx: TyCtxt<'_>, d: DefId) -> bool { tcx.trait_of_assoc(d).is_some() || tcx.trait_impl_of_assoc(d).is_some() }

/// The name of a definition in its crate: the compiler's own path, in which each implementation has its number.
pub fn definition(tcx: TyCtxt<'_>, d: DefId) -> String {
    let path = tcx.def_path(d).to_string_no_crate_verbose();
    path.strip_prefix("::").unwrap_or(&path).to_owned()
}
