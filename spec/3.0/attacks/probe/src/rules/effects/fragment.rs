//! The fragment `K` of page 2: what a kernel function may be made of, read from four lists.
//!
//! The lists are `spec/3.0/fragment/*.tsv`. Whatever is on none of them is `unknown`, so a construct, a type or a
//! function of the standard library that nobody thought of is refused and not missed.
//!
//! A body of the product (or of any crate that is not the standard library) is judged operation by operation. A call
//! into the standard library is judged once, by the line of the function that is called; the bodies below it are then
//! only walked, to find the code that the product supplied: a `clone`, a comparison, a closure, a drop.
use crate::types::{is_std, path, too_large};
use crate::variants;
use rustc_hir::def::DefKind;
use rustc_hir::def_id::{CrateNum, DefId, LOCAL_CRATE};
use rustc_middle::middle::codegen_fn_attrs::CodegenFnAttrFlags;
use rustc_middle::mir::{
    AggregateKind, AssertKind, BasicBlock, Body, CastKind, Const, Operand, Place, Promoted,
    RawPtrKind, RuntimeChecks, Rvalue, StatementKind, TerminatorKind, UnOp,
};
use rustc_middle::ty::adjustment::PointerCoercion;
use rustc_middle::ty::{
    self, EarlyBinder, GenericArgsRef, Instance, InstanceKind, Ty, TyCtxt, TyKind, TypeVisitableExt, TypingEnv,
};
use rustc_span::sym;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::sync::LazyLock;

/// The lines of a list, each cut at its tabs. `ATTACKS_FRAGMENT` names a folder with other lists, for a control.
fn list(name: &str, built_in: &'static str) -> Vec<Vec<&'static str>> {
    let text = match std::env::var_os("ATTACKS_FRAGMENT") {
        Some(folder) => std::fs::read_to_string(std::path::Path::new(&folder).join(name)).expect(name).leak(),
        None => built_in,
    };
    let lines = text.lines().filter(|l| !l.starts_with("# ") && !l.is_empty());
    lines.map(|l| l.split('\t').collect()).collect()
}

pub struct Entry {
    /// Kinds of effect; `unknown` for a function that is refused by name.
    pub kinds: Vec<&'static str>,
    /// `never`, or `iterator`: it runs for ever if an iterator it is given has no end.
    pub loops: &'static str,
    /// How many operations of the system one call is.
    pub operations: &'static str,
}

/// Of each construct: allowed (`yes`, `when`, `unknown`) and the name of the condition.
static CONSTRUCTS: LazyLock<HashMap<&str, (&str, &str)>> = LazyLock::new(|| {
    let lines = list("constructs.tsv", include_str!("../../../../../fragment/constructs.tsv"));
    lines.into_iter().map(|c| (c[0], (c[1], c[2]))).collect()
});
/// Of each item: whether the probe decides it. The others need Cargo or the whole program.
static ITEMS: LazyLock<HashMap<&str, bool>> = LazyLock::new(|| {
    let lines = list("items.tsv", include_str!("../../../../../fragment/items.tsv"));
    lines.into_iter().map(|c| (c[0], c[2] == "probe")).collect()
});

thread_local! {
    /// The lines that are turned round for now, and the lines that were asked with what they say: `true` refuses.
    /// Only `lines.rs` turns a line round.
    static TURNED: RefCell<BTreeSet<String>> = const { RefCell::new(BTreeSet::new()) };
    static ASKED: RefCell<BTreeMap<String, bool>> = const { RefCell::new(BTreeMap::new()) };
}

/// Runs `f` with these lines turned round: what refuses allows, also without its condition, and what allows refuses.
/// Returns also the lines that were asked, as `list:name`, and whether each refuses as it is written.
pub fn with_turned<T>(lines: &BTreeSet<String>, f: impl FnOnce() -> T) -> (T, BTreeMap<String, bool>) {
    TURNED.set(lines.clone());
    ASKED.take();
    let result = f();
    TURNED.take();
    (result, ASKED.take())
}

/// Is this line turned round? `refuses` is what it says as written.
pub fn turned(list: &str, name: &str, refuses: bool) -> bool {
    let key = format!("{list}:{name}");
    let turned = TURNED.with_borrow(|t| t.contains(&key));
    ASKED.with_borrow_mut(|a| a.insert(key, refuses));
    turned
}

/// `traits.tsv`: the traits of the standard library of which an implementation by the product is read like any function.
static TRAITS: LazyLock<HashSet<&str>> = LazyLock::new(|| {
    let lines = list("traits.tsv", include_str!("../../../../../fragment/traits.tsv"));
    lines.into_iter().filter(|c| c[2] == "read").map(|c| c[0]).collect()
});

/// Is this function of the product read because its line in `traits.tsv` says so? It always is, except while that line is
/// turned round. A function in no implementation of a trait has no line.
fn read_by_its_trait(tcx: TyCtxt<'_>, d: DefId) -> bool {
    let Some(i) = tcx.trait_impl_of_assoc(d).filter(|_| !is_std(tcx, d)) else { return true };
    let of = tcx.impl_trait_id(i);
    let name = path(tcx, of);
    let line = match TRAITS.contains(name.as_str()) {
        true => name.as_str(),
        false if is_std(tcx, of) => "any other trait of the standard library",
        false => "a trait of a crate",
    };
    assert!(TRAITS.contains(line), "fragment/traits.tsv has no line `{line}`");
    !turned("trait", line, true)
}

/// What the line of a type says in one of its two columns; `None` when there is no line. A line with a condition allows
/// here, and [`keys_in_order`] asks the condition.
fn type_line(column: &str, name: &str) -> Option<bool> {
    // A type of the standard library without a line is not data. That can be turned round like a line.
    let Some(line) = TYPES.get(name) else {
        return (column == "data" && turned(column, name, true)).then_some(true);
    };
    if column == "data" && line.0 == "when" {
        return Some(true);
    }
    let allows = if column == "data" { line.0 == "yes" } else { line.1 };
    Some(allows != turned(column, name, !allows))
}

/// The condition of a line of list 2: a tree is the list of its entries only if the order of its keys is one.
fn keys_in_order<'tcx>(tcx: TyCtxt<'tcx>, name: &str, args: GenericArgsRef<'tcx>) -> bool {
    TYPES.get(name).is_none_or(|l| l.0 != "when") || ordered(tcx, args.type_at(0)) || turned("data", name, true)
}

/// Is the order of this type known: the language's own or the library's, or derived for every part? `Ord` is a promise that
/// the compiler does not check. A type that is not data is refused for that, whatever its order is.
fn ordered<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> bool {
    let (mut seen, mut todo) = (HashSet::new(), vec![ty]);
    while let Some(t) = todo.pop() {
        if !seen.insert(t) {
            continue;
        }
        match t.kind() {
            TyKind::Adt(a, args) if is_std(tcx, a.did()) => todo.extend(args.types()),
            TyKind::Adt(a, args) => {
                let Some(ord) = tcx.get_diagnostic_item(sym::Ord) else { return false };
                let of_a = |i: &DefId| {
                    let of = tcx.type_of(*i).instantiate_identity().skip_norm_wip();
                    of.ty_adt_def().is_some_and(|b| b.did() == a.did())
                };
                if !tcx.all_impls(ord).find(of_a).is_some_and(|i| super::super::constructs::closure::derived(tcx, i)) {
                    return false;
                }
                todo.extend(a.all_fields().map(|f| f.ty(tcx, args).skip_norm_wip()));
            }
            TyKind::Ref(_, t, _) | TyKind::Array(t, _) | TyKind::Slice(t) => todo.push(*t),
            TyKind::Tuple(ts) => todo.extend(ts.iter()),
            _ => {}
        }
    }
    true
}

/// Every item that the probe finds is refused, as long as its line stands as it is written.
fn item_refused(name: &'static str) -> bool {
    assert!(ITEMS.get(name).is_some_and(|probe| *probe), "fragment/items.tsv does not say that the probe decides `{name}`");
    !turned("item", name, true)
}
/// Of each kind of type, and of each listed type of the standard library: data, and allowed in a body.
static TYPES: LazyLock<HashMap<&str, (&str, bool)>> = LazyLock::new(|| {
    let lines = list("types.tsv", include_str!("../../../../../fragment/types.tsv"));
    lines.into_iter().map(|c| (c[0], (c[1], c[2] == "yes"))).collect()
});
pub static ENTRIES: LazyLock<HashMap<&str, Entry>> = LazyLock::new(|| {
    let lines = list("entries.tsv", include_str!("../../../../../fragment/entries.tsv"));
    let entry = |c: Vec<&'static str>| Entry {
        kinds: if c[1] == "refused" { vec!["unknown"] } else { c[2].split(',').filter(|k| *k != "-").collect() },
        loops: c[3],
        operations: c[4],
    };
    lines.into_iter().map(|c| (c[0], entry(c))).collect()
});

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

    fn args(self) -> GenericArgsRef<'tcx> {
        match self {
            Node::Code(i) => i.args,
            Node::Constant(_, args, _) => args,
        }
    }
}

/// What one body does by itself, and where it leads.
#[derive(Default)]
struct Row<'tcx> {
    own: Vec<(&'static str, String)>,
    next: Vec<Node<'tcx>>,
}

/// The answer of the rules about one function.
#[derive(Default)]
pub struct Judged {
    pub kinds: BTreeMap<&'static str, String>,
    /// The functions of the standard library that bodies of the product call, each with one that calls it.
    pub entries: BTreeMap<String, String>,
    /// The same, by identity: one printed path can stand for several definitions, as `std::cmp::impls::cmp` does.
    pub definitions: HashSet<DefId>,
    /// The constructs that bodies of the product hold.
    pub constructs: BTreeSet<String>,
}

pub struct Walk<'tcx> {
    tcx: TyCtxt<'tcx>,
    env: TypingEnv<'tcx>,
    judged: Judged,
}

/// Judges a function with its type arguments filled in; one that has open parameters is read as it was written.
pub fn judge<'tcx>(tcx: TyCtxt<'tcx>, f: Instance<'tcx>) -> Judged {
    let env = if f.args.has_param() {
        TypingEnv::post_analysis(tcx, f.def_id())
    } else {
        TypingEnv::fully_monomorphized()
    };
    let mut walk = Walk { tcx, env, judged: Judged::default() };
    walk.run(Node::Code(f));
    walk.judged
}

/// The function as written, its own parameters as its arguments.
pub fn as_written<'tcx>(tcx: TyCtxt<'tcx>, d: DefId) -> Instance<'tcx> {
    Instance::new_raw(d, ty::GenericArgs::identity_for_item(tcx, d))
}

impl<'tcx> Walk<'tcx> {
    fn run(&mut self, root: Node<'tcx>) {
        let mut rows: HashMap<Node<'tcx>, Row<'tcx>> = HashMap::new();
        let mut order = vec![];
        let mut todo = vec![root];
        while let Some(n) = todo.pop() {
            if rows.contains_key(&n) {
                continue;
            }
            // A generic function that calls itself with a larger type has instances without end.
            if too_large(n.args()) {
                let why = "an instance whose type arguments grow past the limit,".into();
                rows.insert(n, Row { own: vec![("unknown", why)], ..Row::default() });
                order.push(n);
                continue;
            }
            let row = self.read(n);
            todo.extend(row.next.iter().copied());
            order.push(n);
            rows.insert(n, row);
        }
        for n in &order {
            let name = path(self.tcx, n.def());
            for (kind, why) in &rows[n].own {
                // What a constant computes is over before the program runs.
                if matches!(n, Node::Constant(..)) && *kind != "unknown" {
                    continue;
                }
                self.judged.kinds.entry(kind).or_insert_with(|| format!("{why} in {name}"));
            }
            if matches!(n, Node::Code(_)) && self.is_product(*n) && reaches_itself(&rows, *n) {
                self.judged.kinds.entry("loops").or_insert_with(|| format!("a cycle of calls through {name}"));
            }
        }
    }

    fn is_product(&self, n: Node<'tcx>) -> bool { !is_std(self.tcx, n.def()) }

    fn body(&self, n: Node<'tcx>) -> Option<Body<'tcx>> {
        let tcx = self.tcx;
        let (body, args) = match n {
            Node::Code(i) => match i.def {
                InstanceKind::Item(d) if matches!(tcx.def_kind(d), DefKind::Static { .. }) => {
                    (d.is_local().then(|| tcx.mir_for_ctfe(d))?, i.args)
                }
                InstanceKind::Item(d) if tcx.is_foreign_item(d) || !tcx.is_mir_available(d) => return None,
                InstanceKind::Intrinsic(_) | InstanceKind::LlvmIntrinsic(_) | InstanceKind::Virtual(..) => return None,
                def => return Some(i.instantiate_mir_and_normalize_erasing_regions(
                    tcx,
                    self.env,
                    EarlyBinder::bind(tcx, tcx.instance_mir(def).clone()),
                )),
            },
            Node::Constant(d, args, Some(p)) => (tcx.promoted_mir(d).get(p)?, args),
            Node::Constant(d, args, None) if !is_std(tcx, d) => (tcx.mir_for_ctfe(d), args),
            Node::Constant(..) => return None,
        };
        let i = Instance::new_raw(n.def(), args);
        Some(i.instantiate_mir_and_normalize_erasing_regions(tcx, self.env, EarlyBinder::bind(tcx, body.clone())))
    }

    fn read(&mut self, n: Node<'tcx>) -> Row<'tcx> {
        let mut row = Row::default();
        // A constant of another crate that is one written value: the compiler keeps the value and no body.
        if matches!(n, Node::Constant(d, _, None) if !d.is_local() && self.tcx.is_trivial_const(d)) {
            return row;
        }
        let judge = self.is_product(n);
        let Some(body) = self.body(n) else {
            if judge {
                row.own.push(("unknown", "no body".into()));
            }
            return row;
        };
        let derived = self.tcx.is_automatically_derived(self.tcx.parent(n.def()));
        if judge {
            self.locals(&body, derived, &mut row);
            let cyclic = |b: BasicBlock| super::super::successors(&body, b).contains(&b);
            if body.basic_blocks.indices().any(cyclic) {
                row.own.push(("loops", "a loop".into()));
            }
        }
        let mut b = Reader { walk: self, body: &body, row: &mut row, judge, derived };
        for data in body.basic_blocks.iter() {
            for s in &data.statements {
                b.statement(&s.kind);
            }
            if let Some(t) = &data.terminator {
                b.terminator(&t.kind);
            }
        }
        row
    }

    /// The types of a body's locals: each kind is on the list, down to the arguments of every type.
    fn locals(&self, body: &Body<'tcx>, derived: bool, row: &mut Row<'tcx>) {
        for local in &body.local_decls {
            for t in self.inside(local.ty) {
                let kind = format!("TyKind::{}", variants::ty(t.kind()));
                let debug = derived && matches!(t.kind(), TyKind::Dynamic(..));
                let refused = t.ty_adt_def().is_some_and(|a| {
                    is_std(self.tcx, a.did()) && type_line("body", &path(self.tcx, a.did())) == Some(false)
                });
                let listed = type_line("body", &kind) == Some(true) && !refused;
                if !listed && !debug && !self.content_of_box(body, t) {
                    row.own.push(("unknown", format!("a local with the type `{t}`, {kind},")));
                }
            }
        }
    }

    /// The compiler reads a `Box` through a raw pointer of its own; no other raw pointer may be there.
    fn content_of_box(&self, body: &Body<'tcx>, t: Ty<'tcx>) -> bool {
        let own = |l| compiler_pointer(body, l) || check_of_a_box(body, &Operand::Copy(Place::from(l)));
        t.is_raw_ptr() && body.local_decls.iter_enumerated().filter(|(_, l)| l.ty == t).all(|(l, _)| own(l))
    }

    /// A type with everything it is written with; a struct of the product is not opened, its fields are seen when used.
    fn inside(&self, ty: Ty<'tcx>) -> Vec<Ty<'tcx>> {
        let (mut seen, mut todo) = (vec![], vec![ty]);
        while let Some(t) = todo.pop() {
            if seen.contains(&t) {
                continue;
            }
            seen.push(t);
            match t.kind() {
                TyKind::Adt(a, args) if !a.is_phantom_data() => todo.extend(args.types()),
                TyKind::Ref(_, t, _) | TyKind::RawPtr(t, _) | TyKind::Array(t, _) | TyKind::Slice(t) => todo.push(*t),
                TyKind::Tuple(ts) => todo.extend(ts.iter()),
                _ => {}
            }
        }
        seen
    }

    /// Can an iterator among these types run for ever: one that the product wrote, or a range without an end?
    fn endless(&self, args: GenericArgsRef<'tcx>) -> bool {
        let Some(iterator) = self.tcx.get_diagnostic_item(sym::Iterator) else { return true };
        let by_product = |t| self.tcx.non_blanket_impls_for_ty(iterator, t).next().is_some();
        args.types().flat_map(|t| self.inside(t)).any(|t| match t.kind() {
            TyKind::Param(_) | TyKind::Alias(..) => true,
            TyKind::Adt(a, _) if is_std(self.tcx, a.did()) => {
                ["RangeFrom", "Repeat", "Cycle", "Successors", "FromFn", "RepeatWith"]
                    .contains(&self.tcx.item_name(a.did()).as_str())
            }
            TyKind::Adt(..) => by_product(t) && !turned("trait", "an iterator of the product", true),
            _ => false,
        })
    }
}

fn reaches_itself<'tcx>(rows: &HashMap<Node<'tcx>, Row<'tcx>>, n: Node<'tcx>) -> bool {
    let (mut seen, mut todo) = (HashSet::new(), rows[&n].next.clone());
    while let Some(m) = todo.pop() {
        if m == n {
            return true;
        }
        if seen.insert(m) {
            todo.extend(rows[&m].next.iter().copied());
        }
    }
    false
}

/// Is every value of this raw pointer one that the compiler wrote, for the content of a `Box` or the length of a slice?
fn compiler_pointer(body: &Body<'_>, l: rustc_middle::mir::Local) -> bool {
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
    let from_box = |body: &Body<'_>, l| compiler_pointer(body, l);
    let cast_from_box = |s: &StatementKind<'_>| match s {
        StatementKind::Assign(a) if a.0.as_local() == Some(l) => match &a.1 {
            Rvalue::Cast(CastKind::PtrToPtr, o, _) => o.place().and_then(|p| p.as_local()).is_some_and(|l| from_box(body, l)),
            _ => false,
        },
        _ => false,
    };
    from_box(body, l) || body.basic_blocks.iter().flat_map(|b| &b.statements).any(|s| cast_from_box(&s.kind))
}

/// Reads one body: judges it if it is the product's, and collects its edges in any case.
struct Reader<'a, 'tcx> {
    walk: &'a mut Walk<'tcx>,
    body: &'a Body<'tcx>,
    row: &'a mut Row<'tcx>,
    judge: bool,
    derived: bool,
}

impl<'tcx> Reader<'_, 'tcx> {
    /// Looks the construct up; `holds` decides the condition of a line that has one.
    fn construct(&mut self, kind: &str, name: &str, holds: impl FnOnce(&str) -> bool) {
        if !self.judge {
            return;
        }
        let name = format!("{kind}::{name}");
        let Some((allowed, condition)) = CONSTRUCTS.get(name.as_str()) else {
            panic!("fragment/constructs.tsv has no line `{name}`")
        };
        let turned = turned("construct", &name, *allowed != "yes");
        let fine = match *allowed {
            "yes" => !turned,
            "when" => holds(condition) || turned,
            _ => turned,
        };
        if !fine {
            self.row.own.push(("unknown", name.clone()));
        }
        self.walk.judged.constructs.insert(name);
    }

    fn ty(&self, o: &Operand<'tcx>) -> Ty<'tcx> { o.ty(&self.body.local_decls, self.walk.tcx) }

    fn statement(&mut self, s: &StatementKind<'tcx>) {
        self.construct("StatementKind", variants::statement(s), |_| false);
        match s {
            StatementKind::Assign(a) => {
                self.place(&a.0);
                self.rvalue(&a.1);
            }
            StatementKind::Intrinsic(i) => self.construct("NonDivergingIntrinsic", variants::intrinsic(i), |_| false),
            _ => {}
        }
    }

    fn place(&mut self, p: &Place<'tcx>) {
        let tcx = self.walk.tcx;
        for (base, e) in p.iter_projections() {
            let t = base.ty(&self.body.local_decls, tcx).ty;
            let pointer = base.projection.is_empty() && compiler_pointer(self.body, base.local);
            self.construct("ProjectionElem", variants::projection(&e), |condition| match condition {
                "not-a-raw-pointer" => !t.is_raw_ptr() || pointer,
                "not-a-union" => {
                    !t.is_union() || t.ty_adt_def().is_some_and(|a| tcx.lang_items().maybe_uninit() == Some(a.did()))
                }
                other => panic!("no condition `{other}`"),
            });
        }
    }

    fn operand(&mut self, o: &Operand<'tcx>) {
        self.construct("Operand", variants::operand(o), |_| false);
        let tcx = self.walk.tcx;
        match o {
            Operand::Copy(p) | Operand::Move(p) => self.place(p),
            Operand::Constant(c) => {
                if let Some(d) = c.check_static_ptr(tcx) {
                    let ty = tcx.erase_and_anonymize_regions(tcx.type_of(d).instantiate_identity().skip_norm_wip());
                    if self.judge && (tcx.is_mutable_static(d) || !ty.is_freeze(tcx, self.walk.env)) {
                        self.row.own.push(("state", format!("static {}", path(tcx, d))));
                    }
                    self.row.next.push(Node::Code(Instance::new_raw(d, ty::List::empty())));
                } else if let Const::Unevaluated(u, _) = c.const_ {
                    self.row.next.push(Node::Constant(u.def, u.args, u.promoted));
                }
                // A function handed on by its type: whoever gets it may call it, from a body that is not judged.
                if let TyKind::FnDef(d, a) = c.const_.ty().kind() {
                    let a = a.no_bound_vars().unwrap_or_else(|| tcx.erase_regions_of(a));
                    self.callee(*d, a);
                }
            }
            Operand::RuntimeChecks(RuntimeChecks::OverflowChecks) => self.shared_check(),
            Operand::RuntimeChecks(_) => {}
        }
    }

    /// An overflow check in a body of the standard library is the one of the crate that compiled the copy. The program
    /// may be linked to the copy of any of its crates, and the probe of one crate does not see the options of another.
    fn shared_check(&mut self) {
        let tcx = self.walk.tcx;
        // The crates that came with the compiler lie below its own directory.
        let sysroot = tcx.sess.opts.sysroot.path();
        let other = |c: &CrateNum| !tcx.used_crate_source(*c).paths().any(|p| p.starts_with(sysroot));
        if let Some(c) = tcx.crates(()).iter().find(|c| !self.judge && other(c)) {
            let name = tcx.crate_name(*c);
            let why = format!("an overflow check that may be the one of the crate `{name}`, whose options nobody compared,");
            self.row.own.push(("unknown", why));
        }
    }

    /// A function that is called here, or handed to somebody who may call it: judged by its line, and an edge.
    fn callee(&mut self, d: DefId, a: GenericArgsRef<'tcx>) {
        let tcx = self.walk.tcx;
        match Instance::try_resolve(tcx, self.walk.env, d, a) {
            Ok(Some(i)) => {
                if self.judge && is_std(tcx, i.def_id()) && !matches!(i.def, InstanceKind::Virtual(..)) {
                    self.entry(i);
                }
                if read_by_its_trait(tcx, i.def_id()) {
                    self.row.next.push(Node::Code(i));
                }
            }
            _ => self.row.own.push(("unknown", format!("a call of {} that no type argument settles", path(tcx, d)))),
        }
    }

    fn rvalue(&mut self, r: &Rvalue<'tcx>) {
        let tcx = self.walk.tcx;
        self.construct("Rvalue", variants::rvalue(r), |_| {
            matches!(r, Rvalue::RawPtr(RawPtrKind::FakeForPtrMetadata, _))
        });
        let scalar = |t: Ty<'tcx>| t.is_integral() || t.is_bool() || t.is_char();
        match r {
            Rvalue::Use(o, _) | Rvalue::Repeat(o, _) | Rvalue::WrapUnsafeBinder(o, _) => self.operand(o),
            Rvalue::UnaryOp(op, o) => {
                let t = self.ty(o);
                let of = t.builtin_deref(true).unwrap_or(t);
                self.construct("UnOp", variants::unop(op), |_| match op {
                    UnOp::PtrMetadata => of.is_slice() || of.is_str(),
                    _ => scalar(t),
                });
                self.operand(o);
            }
            Rvalue::BinaryOp(op, o) => {
                let t = self.ty(&o.0);
                self.construct("BinOp", variants::binop(op), |condition| match condition {
                    "scalars" => scalar(t),
                    "constants" => scalar(t) && [&o.0, &o.1].iter().all(|o| matches!(o, Operand::Constant(_))),
                    other => panic!("no condition `{other}`"),
                });
                self.operand(&o.0);
                self.operand(&o.1);
            }
            Rvalue::Aggregate(k, os) => {
                self.construct("AggregateKind", variants::aggregate(k), |_| {
                    !matches!(**k, AggregateKind::Adt(d, ..) if tcx.def_kind(d) == DefKind::Union)
                });
                match **k {
                    AggregateKind::Closure(d, a) => {
                        let i = Instance::resolve_closure(tcx, d, a, a.as_closure().kind());
                        self.row.next.push(Node::Code(i));
                    }
                    AggregateKind::Coroutine(d, a) | AggregateKind::CoroutineClosure(d, a) => {
                        self.row.next.push(Node::Code(Instance::new_raw(d, a)));
                    }
                    _ => {}
                }
                os.iter().for_each(|o| self.operand(o));
            }
            Rvalue::Ref(_, _, p) | Rvalue::CopyForDeref(p) | Rvalue::Discriminant(p) | Rvalue::RawPtr(_, p) => self.place(p),
            Rvalue::ThreadLocalRef(_) | Rvalue::Reborrow(..) => {}
            Rvalue::Cast(kind, o, to) => {
                let from = self.ty(o);
                let (slice, pointer) = (slice_of_array(from, *to), from.is_fn_ptr() || to.is_fn_ptr());
                let (derived, check) = (self.derived, check_of_a_box(self.body, o));
                self.construct("CastKind", variants::cast(kind), |condition| match condition {
                    "array-to-slice" => slice || derived,
                    "no-function-pointer" => !pointer,
                    "check-of-a-box" => check,
                    other => panic!("no condition `{other}`"),
                });
                match (kind, from.kind()) {
                    (CastKind::PointerCoercion(PointerCoercion::ReifyFnPointer(_), _), TyKind::FnDef(d, a)) => {
                        self.callee(*d, a.no_bound_vars().unwrap_or_else(|| tcx.erase_regions_of(a)));
                    }
                    (CastKind::PointerCoercion(PointerCoercion::ClosureFnPointer(_), _), TyKind::Closure(d, a)) => {
                        let i = Instance::resolve_closure(tcx, *d, a, ty::ClosureKind::FnOnce);
                        self.row.next.push(Node::Code(i));
                    }
                    (CastKind::PointerCoercion(PointerCoercion::Unsize, _), _) => self.table(from, *to),
                    _ => {}
                }
                self.operand(o);
            }
        }
    }

    /// Making a trait object is an edge to each function of its table, and to the drop code.
    fn table(&mut self, from: Ty<'tcx>, to: Ty<'tcx>) {
        let (tcx, env) = (self.walk.tcx, self.walk.env);
        let inner = |t: Ty<'tcx>| t.builtin_deref(true).or_else(|| t.ty_adt_def().and(t.walk().skip(1).find_map(|a| a.as_type())));
        let (Some(f), Some(t)) = (inner(from), inner(to)) else { return };
        let (TyKind::Dynamic(preds, _), false) = (t.kind(), matches!(f.kind(), TyKind::Dynamic(..))) else { return };
        if f.has_param() {
            return;
        }
        if f.needs_drop(tcx, env) {
            self.row.next.push(Node::Code(Instance::resolve_drop_glue(tcx, f)));
        }
        if let Some(principal) = preds.principal() {
            let tr = tcx.instantiate_bound_regions_with_erased(principal.with_self_ty(tcx, f));
            for entry in tcx.vtable_entries(tr) {
                if let ty::VtblEntry::Method(m) = entry {
                    self.row.next.push(Node::Code(*m));
                }
            }
        }
    }

    fn terminator(&mut self, t: &TerminatorKind<'tcx>) {
        let (tcx, env) = (self.walk.tcx, self.walk.env);
        match t {
            TerminatorKind::Call { func, args, .. } | TerminatorKind::TailCall { func, args, .. } => {
                let named = match self.ty(func).kind() {
                    TyKind::FnDef(d, a) => Some((*d, a.no_bound_vars().unwrap_or_else(|| tcx.erase_regions_of(a)))),
                    _ => None,
                };
                let hidden = named.is_none_or(|(d, a)| {
                    matches!(Instance::try_resolve(tcx, env, d, a), Ok(Some(i)) if matches!(i.def, InstanceKind::Virtual(..)))
                });
                self.construct("TerminatorKind", variants::terminator(t), |_| !hidden);
                if let Some((d, a)) = named {
                    self.callee(d, a);
                }
                args.iter().for_each(|a| self.operand(&a.node));
                if !matches!(func, Operand::Constant(_)) {
                    self.operand(func);
                }
            }
            TerminatorKind::Drop { place, .. } => {
                self.construct("TerminatorKind", variants::terminator(t), |_| false);
                let ty = place.ty(&self.body.local_decls, tcx).ty;
                if ty.has_param() {
                    if self.judge && ty.needs_drop(tcx, env) {
                        self.row.own.push(("unknown", format!("the drop code of the open type `{ty}`")));
                    }
                } else if ty.needs_drop(tcx, env) && !matches!(ty.kind(), TyKind::Dynamic(..)) {
                    self.row.next.push(Node::Code(Instance::resolve_drop_glue(tcx, ty)));
                }
            }
            TerminatorKind::Assert { msg, cond, .. } => {
                self.construct("TerminatorKind", variants::terminator(t), |_| false);
                let check = matches!(
                    **msg,
                    AssertKind::MisalignedPointerDereference { .. } | AssertKind::NullPointerDereference
                );
                self.construct("AssertKind", variants::assertion(msg), |_| check);
                self.operand(cond);
                if msg.is_optional_overflow_check() {
                    self.shared_check();
                }
                if self.judge && !check {
                    self.row.own.push(("panic", format!("assert({})", variants::assertion(msg))));
                }
            }
            TerminatorKind::SwitchInt { discr, .. } => {
                self.construct("TerminatorKind", variants::terminator(t), |_| false);
                self.operand(discr);
            }
            _ => self.construct("TerminatorKind", variants::terminator(t), |_| false),
        }
    }

    /// A call from the product into the standard library: the line of the function that runs.
    fn entry(&mut self, i: Instance<'tcx>) {
        let name = path(self.walk.tcx, i.def_id());
        let caller = path(self.walk.tcx, self.body.source.def_id());
        self.walk.judged.entries.entry(name.clone()).or_insert(caller);
        self.walk.judged.definitions.insert(i.def_id());
        // A function that the list refuses, by a line or by the lack of one, allowed for now.
        let refuses = ENTRIES.get(name.as_str()).is_none_or(|e| e.kinds.contains(&"unknown"));
        if refuses && turned("entry", &name, true) {
            return;
        }
        if let Some(why) = self.other_key(i) && !turned("trait", "std::borrow::Borrow", true) {
            self.row.own.push(("unknown", why));
        }
        let Some(e) = ENTRIES.get(name.as_str()) else {
            self.row.own.push(("unknown", format!("no entry for {name}, called")));
            return;
        };
        for k in &e.kinds {
            self.row.own.push((k, format!("entry {name}, called")));
        }
        if e.loops == "iterator" && self.walk.endless(i.args) {
            self.row.own.push(("loops", format!("an iterator without a known end, given to {name},")));
        }
    }
}

impl<'tcx> Reader<'_, 'tcx> {
    /// A lookup by something else than the key, for which the product says that a key can be borrowed as it. That both
    /// have one order is a promise that nobody checks; the implementations of the standard library keep it.
    fn other_key(&self, i: Instance<'tcx>) -> Option<String> {
        let (tcx, env) = (self.walk.tcx, self.walk.env);
        let borrow = tcx.get_diagnostic_item(sym::Borrow)?;
        let method = tcx.associated_item_def_ids(borrow)[0];
        let bounds = tcx.param_env(i.def_id()).caller_bounds();
        let asked = bounds.filter_map(|c| c.as_trait_clause()).map(|c| c.skip_binder().trait_ref);
        let mut clauses = asked.map(|t| EarlyBinder::bind(tcx, t).instantiate(tcx, i.args).skip_norm_wip());
        let by_hand = |t: &ty::TraitRef<'tcx>| {
            let args = tcx.erase_and_anonymize_regions(t.args);
            !matches!(Instance::try_resolve(tcx, env, method, args), Ok(Some(i)) if is_std(tcx, i.def_id()))
        };
        let t = clauses.find(|t| t.def_id == borrow && by_hand(t))?;
        Some(format!("a lookup of a `{}` by a `{}`, as the product borrows it,", t.args.type_at(0), t.args.type_at(1)))
    }
}

trait EraseRegions<'tcx> {
    fn erase_regions_of(self, a: &ty::Binder<'tcx, GenericArgsRef<'tcx>>) -> GenericArgsRef<'tcx>;
}
impl<'tcx> EraseRegions<'tcx> for TyCtxt<'tcx> {
    fn erase_regions_of(self, a: &ty::Binder<'tcx, GenericArgsRef<'tcx>>) -> GenericArgsRef<'tcx> {
        self.erase_and_anonymize_regions(self.instantiate_bound_regions_with_erased(*a))
    }
}

/// `&[T; N]` to `&[T]`, and the same in a `Box`.
fn slice_of_array<'tcx>(from: Ty<'tcx>, to: Ty<'tcx>) -> bool {
    let inner = |t: Ty<'tcx>| t.builtin_deref(true).or_else(|| t.boxed_ty());
    matches!((inner(from), inner(to)), (Some(f), Some(t)) if f.is_array() && t.is_slice())
}

/// Kernel shape: every type of the signature is data, a unique reference stands only at the top of a parameter, and no
/// parameter of the function is open. Empty when it holds.
pub fn shape<'tcx>(tcx: TyCtxt<'tcx>, d: DefId) -> BTreeSet<&'static str> {
    let all = super::super::signature(tcx, d);
    let (out, inputs) = all.split_last().expect("a signature has a result");
    let mut flags = BTreeSet::new();
    if tcx.generics_of(d).requires_monomorphization(tcx) {
        flags.insert("param");
    }
    data(tcx, *out, &mut flags);
    for t in inputs {
        match t.kind() {
            TyKind::Ref(_, t, _) => data(tcx, *t, &mut flags),
            _ => data(tcx, *t, &mut flags),
        }
    }
    flags
}

pub fn data<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>, flags: &mut BTreeSet<&'static str>) {
    let (mut seen, mut todo) = (HashSet::new(), vec![ty]);
    while let Some(t) = todo.pop() {
        if !seen.insert(t) {
            continue;
        }
        if matches!(t.kind(), TyKind::Adt(_, args) if too_large(args)) {
            flags.insert("unknown");
            continue;
        }
        let kind = format!("TyKind::{}", variants::ty(t.kind()));
        if !type_line("data", &kind).unwrap_or_else(|| panic!("fragment/types.tsv has no line `{kind}`")) {
            flags.insert(match t.kind() {
                TyKind::FnPtr(..) => "fnptr",
                TyKind::Dynamic(..) => "dyn",
                TyKind::Closure(..) => "closure",
                TyKind::RawPtr(..) => "rawptr",
                TyKind::Param(..) => "param",
                TyKind::Float(..) => "float",
                _ => "other",
            });
            continue;
        }
        match t.kind() {
            TyKind::Ref(_, t, m) => {
                if m.is_mut() {
                    flags.insert("mutref");
                }
                todo.push(*t);
            }
            TyKind::Array(t, _) | TyKind::Slice(t) => todo.push(*t),
            TyKind::Tuple(ts) => todo.extend(ts.iter()),
            TyKind::Adt(a, args) if is_std(tcx, a.did()) => {
                let name = path(tcx, a.did());
                if type_line("data", &name) != Some(true) {
                    flags.insert(if a.is_unsafe_cell() { "cell" } else { "unlisted" });
                } else if !keys_in_order(tcx, &name, args) {
                    flags.insert("unordered");
                } else if !a.is_phantom_data() {
                    todo.extend(args.types());
                }
            }
            TyKind::Adt(a, _) if a.is_union() => drop(flags.insert("union")),
            TyKind::Adt(a, args) => todo.extend(a.all_fields().map(|f| {
                let t = f.ty(tcx, args).skip_norm_wip();
                if t.has_param() || t.has_escaping_bound_vars() {
                    t
                } else {
                    tcx.normalize_erasing_regions(TypingEnv::fully_monomorphized(), ty::Unnormalized::new_wip(t))
                }
            })),
            _ => {}
        }
    }
}

/// List 4, as far as one crate shows it: what the crate has that no body holds.
pub fn items(tcx: TyCtxt<'_>) -> Vec<&'static str> {
    let mut found = BTreeSet::new();
    if !tcx.sess.edition().at_least_rust_2024() {
        found.insert("edition-2024");
    }
    let items = tcx.hir_crate_items(());
    for d in items.definitions() {
        match tcx.def_kind(d) {
            DefKind::GlobalAsm => drop(found.insert("global_asm")),
            DefKind::Fn | DefKind::AssocFn | DefKind::Static { .. } => {
                let a = tcx.codegen_fn_attrs(d);
                if a.link_section.is_some() {
                    found.insert("link_section");
                }
                if a.symbol_name.is_some() {
                    found.insert("export_name");
                }
                if a.flags.contains(CodegenFnAttrFlags::NO_MANGLE) {
                    found.insert("no_mangle");
                }
                if a.flags.intersects(CodegenFnAttrFlags::USED_COMPILER | CodegenFnAttrFlags::USED_LINKER) {
                    found.insert("used");
                }
            }
            _ => {}
        }
    }
    let others = tcx.crates(()).iter().copied();
    if std::iter::once(LOCAL_CRATE).chain(others).any(|c| tcx.has_global_allocator(c)) {
        found.insert("global_allocator");
    }
    found.into_iter().filter(|i| item_refused(i)).collect()
}
