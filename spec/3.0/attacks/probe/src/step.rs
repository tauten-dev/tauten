//! The one step that every rule goes through. A rule never asks the compiler about a type or a call by itself: what a field
//! is, what a call runs, who wrote an implementation, what a type is made of and what ends with it are answered here, for the
//! type or the instance that the compiler itself would take. That means
//!   - with every associated type and alias replaced by what it stands for, and with the arguments the trait really has;
//!   - for the receiver as it is, so that `&mut T` is not `T`;
//!   - by the definition, and never by how a name is spelled;
//!   - or not at all: what does not resolve is an error that the rule has to refuse.
//! A walk over types has an end: past `TYPES` of them, or at one with more than `PARTS` parts, it is an error too.
//!
//! What is still open, a parameter or an associated type of one, is given to the rule as what it is.
//!
//! `attacks/steps.tsv` has one line for each rule that takes this step, and `check_step` in run.sh finds a rule that does not.
//! The old rules are frozen and do not come here.
use crate::rules::effects::fragment::{ENTRIES, Entry, turned};
use crate::types::{path, too_large};
use rustc_hir::def::DefKind;
use rustc_hir::def_id::{CrateNum, DefId};
use rustc_middle::mir::Body;
use rustc_middle::ty::{
    self, AdtDef, AssocTag, EarlyBinder, FieldDef, GenericArg, GenericArgsRef, Instance, InstanceKind, Ty, TyCtxt, TyKind,
    TypeVisitableExt, TypingEnv, Unnormalized, VariantDef,
};
use rustc_span::{ExpnKind, MacroKind, Symbol};
use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::sync::LazyLock;

/// As many types a walk may open.
pub const TYPES: usize = 1000;

/// `attacks/steps.tsv`: the rules that take the step.
static STEPS: LazyLock<HashSet<&str>> = LazyLock::new(|| {
    let lines = include_str!("../../steps.tsv").lines().filter(|l| !l.starts_with("# ") && !l.is_empty());
    lines.map(|l| l.split('\t').next().unwrap()).collect()
});

/// `attacks/refusals.tsv`: the places where the step, or a rule by itself, refuses a missing answer.
static PLACES: LazyLock<HashSet<&str>> = LazyLock::new(|| {
    let lines = include_str!("../../refusals.tsv").lines().filter(|l| !l.starts_with("# ") && !l.is_empty());
    lines.map(|l| l.split('\t').next().unwrap()).collect()
});

/// No answer, and why. Every refusal of the step is made here, so that none is without a line in refusals.tsv. Only while that
/// line is turned round, it goes on with `otherwise`.
pub fn refused<T>(place: &'static str, otherwise: T, why: impl FnOnce() -> String) -> Resolved<T> {
    assert!(PLACES.contains(place), "attacks/refusals.tsv has no line `{place}`");
    if turned("place", place, true) { Ok(otherwise) } else { Err(why()) }
}

/// What the compiler was asked about has no answer, and why.
pub type Resolved<T> = Result<T, String>;

#[derive(Clone, Copy)]
pub struct Step<'tcx> {
    pub tcx: TyCtxt<'tcx>,
    pub env: TypingEnv<'tcx>,
    rule: &'static str,
}

/// Where a walk goes from a type.
pub enum Look<'tcx, R> {
    Found(R),
    /// Not into it.
    Leaf,
    /// Into what it is made of: the fields of a type of the product, the arguments of one of the library.
    Inside,
    /// The same, and into the fields of a type of the library that is no collection.
    Fields,
    /// Into the arguments that it is written with, and not into the fields of any type.
    Arguments,
    Into(Vec<Ty<'tcx>>),
}

/// Who wrote the implementation that a call with these arguments runs.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Written {
    /// The standard library, or the compiler itself, as for the `Clone` of a tuple.
    Library,
    /// A derive of the standard library.
    Derived,
    ByHand,
    /// There is none.
    Missing,
}

/// What a call runs.
pub enum Runs<'tcx> {
    Code(Instance<'tcx>),
    /// A method of a trait object: which code it is, the type hides.
    Hidden(Instance<'tcx>),
}

thread_local! {
    static FROM_COMPILER: RefCell<HashMap<CrateNum, bool>> = RefCell::new(HashMap::new());
}

/// Did this definition come with the compiler? By where its crate lies, and not by the name of the crate: a product may call
/// one of its own `core` or `hashbrown`.
pub fn library(tcx: TyCtxt<'_>, d: DefId) -> bool {
    let below = || {
        let sysroot = tcx.sess.opts.sysroot.path();
        tcx.used_crate_source(d.krate).paths().any(|p| p.starts_with(sysroot))
    };
    !d.is_local() && FROM_COMPILER.with_borrow_mut(|known| *known.entry(d.krate).or_insert_with(below))
}

/// The line of list 3 for a function of the standard library. A function of the product has none, whatever its path is.
pub fn entry(tcx: TyCtxt<'_>, d: DefId) -> Option<&'static Entry> {
    library(tcx, d).then(|| ENTRIES.get(path(tcx, d).as_str())).flatten()
}

/// Is this type of the standard library one of these? By its path there.
pub fn one_of(tcx: TyCtxt<'_>, adt: AdtDef<'_>, names: &[&str]) -> bool {
    library(tcx, adt.did()) && names.contains(&path(tcx, adt.did()).as_str())
}

const COLLECTIONS: &[&str] = &[
    "std::vec::Vec",
    "std::collections::VecDeque",
    "std::string::String",
    "std::collections::HashMap",
    "std::collections::HashSet",
    "std::collections::BTreeMap",
    "std::collections::BTreeSet",
    "std::boxed::Box",
    "std::collections::BinaryHeap",
];
pub fn is_collection(tcx: TyCtxt<'_>, adt: AdtDef<'_>) -> bool { one_of(tcx, adt, COLLECTIONS) }

/// Did a derive of the standard library write this? By the compiler's record of the expansion, and not by the attribute
/// `automatically_derived`, which anybody can write.
pub fn derived(tcx: TyCtxt<'_>, d: DefId) -> bool {
    let expansion = tcx.def_span(d).ctxt().outer_expn_data();
    let derive = matches!(expansion.kind, ExpnKind::Macro(MacroKind::Derive, _));
    derive && expansion.macro_def_id.is_some_and(|m| library(tcx, m))
}

/// The function as written, its own parameters as its arguments.
pub fn as_written<'tcx>(tcx: TyCtxt<'tcx>, d: DefId) -> Instance<'tcx> {
    Instance::new_raw(d, ty::GenericArgs::identity_for_item(tcx, d))
}

/// The type that an implementation is for, with its parameters open. Only to know which definition it belongs to.
pub fn implements_for(tcx: TyCtxt<'_>, i: DefId) -> Option<DefId> {
    tcx.type_of(i).instantiate_identity().skip_norm_wip().ty_adt_def().map(|a| a.did())
}

impl<'tcx> Step<'tcx> {
    pub fn new(tcx: TyCtxt<'tcx>, env: TypingEnv<'tcx>, rule: &'static str) -> Self {
        assert!(STEPS.contains(rule), "attacks/steps.tsv has no line `{rule}`");
        Step { tcx, env, rule }
    }

    /// For what stands in this definition, whose parameters are open.
    pub fn within(tcx: TyCtxt<'tcx>, d: DefId, rule: &'static str) -> Self {
        let root = tcx.typeck_root_def_id(d);
        let open = tcx.generics_of(root).requires_monomorphization(tcx);
        let env = if open { TypingEnv::post_analysis(tcx, root) } else { TypingEnv::fully_monomorphized() };
        Step::new(tcx, env, rule)
    }

    pub fn by(self, rule: &'static str) -> Self { Step::new(self.tcx, self.env, rule) }

    /// The error of a step, which the rule refuses; and only while its line in steps.tsv is turned round, it goes on with this.
    pub fn or<T>(&self, answer: Resolved<T>, otherwise: T) -> Resolved<T> {
        match answer {
            Err(_) if turned("step", self.rule, true) => Ok(otherwise),
            answer => answer,
        }
    }

    /// The type that the compiler takes for this one. A part that is still open stays what it is.
    pub fn normal(&self, ty: Ty<'tcx>) -> Resolved<Ty<'tcx>> {
        if ty.has_escaping_bound_vars() {
            return Ok(ty);
        }
        let ty = self.tcx.erase_and_anonymize_regions(ty);
        let known = self.tcx.try_normalize_erasing_regions(self.env, Unnormalized::new_wip(ty));
        match known {
            Ok(t) => Ok(t),
            Err(_) if ty.has_param() => Ok(ty),
            Err(_) => refused("unsettled-type", ty, || format!("nothing settles what `{ty}` is")),
        }
    }

    /// The type of a place or an operand of a body.
    pub fn of<'a>(&self, body: &Body<'tcx>, o: impl Typed<'a, 'tcx>) -> Resolved<Ty<'tcx>> { self.normal(o.typed(self.tcx, body)) }

    /// What a function takes, and last what it returns.
    pub fn signature(&self, d: DefId) -> Resolved<Vec<Ty<'tcx>>> {
        crate::rules::signature(self.tcx, d).into_iter().map(|t| self.normal(t)).collect()
    }

    /// The type of an item: a static, or an associated type.
    pub fn item(&self, d: DefId) -> Resolved<Ty<'tcx>> { self.normal(self.tcx.type_of(d).instantiate_identity().skip_norm_wip()) }

    /// The fields of a type, each with the variant it is in.
    pub fn fields(&self, adt: AdtDef<'tcx>, args: GenericArgsRef<'tcx>) -> Resolved<Vec<(&'tcx VariantDef, &'tcx FieldDef, Ty<'tcx>)>> {
        if too_large(args) {
            refused("fields-past-the-limit", (), || format!("the arguments of a `{}` grow past the limit", path(self.tcx, adt.did())))?;
        }
        let all = adt.variants().iter().flat_map(|v| v.fields.iter().map(move |f| (v, f)));
        all.map(|(v, f)| Ok((v, f, self.normal(f.ty(self.tcx, args).skip_norm_wip())?))).collect()
    }

    /// What the arguments of a function stand for.
    pub fn arguments(&self, a: GenericArgsRef<'tcx>) -> Resolved<GenericArgsRef<'tcx>> {
        let each = a.iter().map(|x| match x.as_type() {
            Some(t) => Ok(self.normal(t)?.into()),
            None => Ok(x),
        });
        Ok(self.tcx.mk_args(&each.collect::<Resolved<Vec<GenericArg<'tcx>>>>()?))
    }

    /// The code that a call of this function with these arguments runs.
    pub fn runs(&self, d: DefId, a: GenericArgsRef<'tcx>) -> Resolved<Runs<'tcx>> {
        let a = self.arguments(self.tcx.erase_and_anonymize_regions(a))?;
        match Instance::try_resolve(self.tcx, self.env, d, a) {
            Ok(Some(i)) if matches!(i.def, InstanceKind::Virtual(..)) => Ok(Runs::Hidden(i)),
            Ok(Some(i)) => Ok(Runs::Code(i)),
            _ => refused("unsettled-call", Runs::Code(Instance::new_raw(d, a)), || {
                format!("a call of {} that no type argument settles", path(self.tcx, d))
            }),
        }
    }

    /// The same without the methods of trait objects.
    pub fn code(&self, d: DefId, a: GenericArgsRef<'tcx>) -> Resolved<Instance<'tcx>> {
        match self.runs(d, a)? {
            Runs::Code(i) => Ok(i),
            Runs::Hidden(i) => refused("hidden-call", i, || format!("a call of {} through a trait object", path(self.tcx, d))),
        }
    }

    /// The end of a value of this type. `None` where nothing runs.
    pub fn drop_code(&self, ty: Ty<'tcx>) -> Resolved<Option<Instance<'tcx>>> {
        let ty = self.normal(ty)?;
        if !ty.needs_drop(self.tcx, self.env) {
            return Ok(None);
        }
        if ty.has_param() || matches!(ty.kind(), TyKind::Dynamic(..) | TyKind::Alias(..)) {
            return refused("open-drop-code", None, || format!("the drop code of the open type `{ty}`"));
        }
        Ok(Some(Instance::resolve_drop_glue(self.tcx, ty)))
    }

    pub fn closure(&self, d: DefId, a: GenericArgsRef<'tcx>, kind: Option<ty::ClosureKind>) -> Instance<'tcx> {
        Instance::resolve_closure(self.tcx, d, a, kind.unwrap_or_else(|| a.as_closure().kind()))
    }

    /// The functions of the table that is made where a value of one type becomes a trait object, and its drop code.
    pub fn table(&self, from: Ty<'tcx>, to: Ty<'tcx>) -> Resolved<Vec<Instance<'tcx>>> {
        let tcx = self.tcx;
        let inner = |t: Ty<'tcx>| t.builtin_deref(true).or_else(|| t.ty_adt_def().and(t.walk().skip(1).find_map(|a| a.as_type())));
        let (Some(f), Some(t)) = (inner(self.normal(from)?), inner(self.normal(to)?)) else { return Ok(vec![]) };
        let (TyKind::Dynamic(preds, _), false) = (t.kind(), matches!(f.kind(), TyKind::Dynamic(..))) else { return Ok(vec![]) };
        if f.has_param() {
            return Ok(vec![]);
        }
        let mut all: Vec<_> = self.drop_code(f)?.into_iter().collect();
        if let Some(principal) = preds.principal() {
            let tr = tcx.instantiate_bound_regions_with_erased(principal.with_self_ty(tcx, f));
            all.extend(tcx.vtable_entries(tr).iter().filter_map(|e| match e {
                ty::VtblEntry::Method(m) => Some(*m),
                _ => None,
            }));
        }
        Ok(all)
    }

    /// The body of an instance or a constant with its arguments filled in.
    pub fn filled(&self, d: DefId, a: GenericArgsRef<'tcx>, body: &Body<'tcx>) -> Body<'tcx> {
        self.body(Instance::new_raw(d, a), body)
    }
    pub fn body(&self, i: Instance<'tcx>, body: &Body<'tcx>) -> Body<'tcx> {
        i.instantiate_mir_and_normalize_erasing_regions(self.tcx, self.env, EarlyBinder::bind(self.tcx, body.clone()))
    }

    /// Who wrote what `<args[0] as of<args[1..]>>` runs: the implementation that the compiler finds for exactly these.
    pub fn written(&self, of: DefId, args: &[Ty<'tcx>]) -> Resolved<Written> {
        let tcx = self.tcx;
        let method = tcx.associated_items(of).in_definition_order().find(|i| i.tag() == AssocTag::Fn && !i.defaultness(tcx).has_value());
        let method = method.unwrap_or_else(|| panic!("{} has no required function", path(tcx, of))).def_id;
        let args: Vec<_> = args.iter().map(|t| self.normal(*t)).collect::<Resolved<_>>()?;
        let open = args.iter().any(|t| t.has_param());
        // The function's own parameters beside those of the trait, as the hasher of `hash` is one, are left open.
        let all = ty::GenericArgs::for_item(tcx, method, |p, _| match args.get(p.index as usize) {
            Some(t) => (*t).into(),
            None if matches!(p.kind, ty::GenericParamDefKind::Lifetime) => tcx.lifetimes.re_erased.into(),
            None => tcx.mk_param_from_def(p),
        });
        let Ok(Some(i)) = Instance::try_resolve(tcx, self.env, method, all) else {
            let what = || args.iter().map(|t| format!("`{t}`")).collect::<Vec<_>>().join(" with ");
            return match open {
                true => refused("unsettled-implementation", Written::Library, || format!("nothing settles the `{}` of {}", tcx.item_name(of), what())),
                false => Ok(Written::Missing),
            };
        };
        Ok(match i.def {
            InstanceKind::Item(d) if library(tcx, d) => Written::Library,
            InstanceKind::Item(d) if tcx.trait_impl_of_assoc(d).is_some_and(|i| derived(tcx, i)) => Written::Derived,
            InstanceKind::Item(_) => Written::ByHand,
            InstanceKind::Virtual(..) => refused("hidden-implementation", Written::Library, || format!("the `{}` of a trait object", tcx.item_name(of)))?,
            _ => Written::Library,
        })
    }

    /// The fields of a type of the library for which the library derived this trait; an error for one that it wrote by hand, since
    /// no list says what that does.
    pub fn derived_in_library(&self, of: DefId, adt: AdtDef<'tcx>, args: GenericArgsRef<'tcx>) -> Resolved<Vec<Ty<'tcx>>> {
        let tcx = self.tcx;
        if !tcx.all_impls(of).any(|i| implements_for(tcx, i) == Some(adt.did()) && derived(tcx, i)) {
            return refused("by-hand-in-the-library", vec![], || format!("no list says what the `{}` of {} does", tcx.item_name(of), path(tcx, adt.did())));
        }
        Ok(self.fields(adt, args)?.into_iter().map(|(_, _, t)| t).collect())
    }

    /// What an associated type stands for with these arguments of its trait. `None` where there is no implementation.
    pub fn associated(&self, item: DefId, args: GenericArgsRef<'tcx>) -> Option<Ty<'tcx>> {
        let t = Ty::new_projection(self.tcx, ty::IsRigid::No, item, args);
        self.tcx.try_normalize_erasing_regions(self.env, Unnormalized::new_wip(self.tcx.erase_and_anonymize_regions(t))).ok()
    }

    /// The same for the one with this name of a trait without other arguments.
    pub fn associated_by_name(&self, of: DefId, name: &str, p: Ty<'tcx>) -> Option<Ty<'tcx>> {
        let item = self.tcx.associated_items(of).in_definition_order().find(|i| i.is_type() && i.name().as_str() == name)?;
        self.associated(item.def_id, self.tcx.mk_args(&[p.into()]))
    }

    /// The arguments of this trait in each bound of an instance, with the instance's own filled in.
    pub fn bounds(&self, i: Instance<'tcx>, of: DefId) -> Vec<GenericArgsRef<'tcx>> {
        let bounds = self.tcx.param_env(i.def_id()).caller_bounds().filter_map(|c| c.as_trait_clause()).map(|c| c.skip_binder().trait_ref);
        bounds.filter(|t| t.def_id == of).map(|t| EarlyBinder::bind(self.tcx, t.args).instantiate(self.tcx, i.args).skip_norm_wip()).collect()
    }

    /// What every associated type is that the bounds of this function name, with its arguments filled in. An open one is settled
    /// where the arguments are.
    pub fn promised(&self, i: Instance<'tcx>) -> Vec<Ty<'tcx>> {
        let (tcx, mut all) = (self.tcx, vec![]);
        for c in tcx.param_env(i.def_id()).caller_bounds().filter_map(|c| c.as_trait_clause()) {
            let bound = tcx.instantiate_bound_regions_with_erased(c).trait_ref;
            let args = EarlyBinder::bind(tcx, bound.args).instantiate(tcx, i.args).skip_norm_wip();
            let types = tcx.associated_items(bound.def_id).in_definition_order().filter(|x| x.is_type());
            let types = types.filter(|x| tcx.generics_of(x.def_id).own_params.is_empty());
            all.extend(types.filter_map(|x| self.associated(x.def_id, args)));
        }
        all
    }

    /// Goes from a type to those inside it, each once and each as the compiler takes it, until the rule has found something.
    pub fn walk<R>(&self, root: Ty<'tcx>, mut look: impl FnMut(Ty<'tcx>) -> Resolved<Look<'tcx, R>>) -> Resolved<Option<R>> {
        let tcx = self.tcx;
        let (mut seen, mut todo) = (HashSet::new(), vec![root]);
        while let Some(t) = todo.pop() {
            let t = self.normal(t)?;
            if !seen.insert(t) {
                continue;
            }
            if seen.len() > TYPES {
                return refused("walk-types", None, || format!("more than {TYPES} types inside `{root}`"));
            }
            let into = look(t)?;
            let (fields, library_too) = match into {
                Look::Found(r) => return Ok(Some(r)),
                Look::Leaf => continue,
                Look::Into(ts) => {
                    todo.extend(ts);
                    continue;
                }
                Look::Arguments => (false, false),
                Look::Inside => (true, false),
                Look::Fields => (true, true),
            };
            match t.kind() {
                TyKind::Adt(a, _) if a.is_phantom_data() && !library_too => {}
                TyKind::Adt(a, args) => {
                    if too_large(args) {
                        refused("walk-past-the-limit", (), || {
                            format!("the arguments of a `{}` inside `{root}` grow past the limit", path(tcx, a.did()))
                        })?;
                        continue;
                    }
                    let closed = a.is_phantom_data() || library(tcx, a.did()) && !(library_too && !is_collection(tcx, *a));
                    if fields && !closed {
                        todo.extend(a.all_fields().map(|f| f.ty(tcx, args).skip_norm_wip()));
                    } else {
                        todo.extend(args.types().filter(|t| !is_state(tcx, *t)));
                    }
                }
                TyKind::Ref(_, t, _) | TyKind::RawPtr(t, _) | TyKind::Array(t, _) | TyKind::Slice(t) | TyKind::Pat(t, _) => todo.push(*t),
                TyKind::Tuple(ts) => todo.extend(ts.iter()),
                TyKind::Closure(_, args) if fields => todo.extend(args.as_closure().upvar_tys()),
                TyKind::Coroutine(_, args) if fields => todo.extend(args.as_coroutine().upvar_tys()),
                _ => {}
            }
        }
        Ok(None)
    }

    /// The types whose own drop code runs when a value of this type ends: itself and what ends with it, however deep. Nothing
    /// ends with a reference, a pointer, a `PhantomData` or a `ManuallyDrop`, and nothing that has no drop code. Drop code of
    /// the library ends what it owns, and looks at nothing behind a reference.
    pub fn ends(&self, ty: Ty<'tcx>) -> Resolved<Vec<Ty<'tcx>>> {
        let mut found = vec![];
        self.walk(ty, |t| -> Resolved<Look<'tcx, ()>> {
            Ok(match t.kind() {
                TyKind::Ref(..) | TyKind::RawPtr(..) => Look::Leaf,
                TyKind::Dynamic(..) => {
                    found.push(t);
                    Look::Leaf
                }
                _ if !t.needs_drop(self.tcx, self.env) => Look::Leaf,
                TyKind::Adt(a, _) if a.is_manually_drop() => Look::Leaf,
                TyKind::Adt(a, _) if !library(self.tcx, a.did()) => {
                    if self.tcx.adt_destructor(a.did()).is_some() {
                        found.push(t);
                    }
                    Look::Inside
                }
                _ => Look::Inside,
            })
        })?;
        Ok(found)
    }
}

/// The allocator and the hasher of a collection hold no part of its value.
fn is_state<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> bool {
    ty.ty_adt_def().is_some_and(|a| one_of(tcx, a, &["std::alloc::Global", "std::hash::RandomState"]))
}

/// What has a type in a body.
pub trait Typed<'a, 'tcx> {
    fn typed(self, tcx: TyCtxt<'tcx>, body: &Body<'tcx>) -> Ty<'tcx>;
}
impl<'a, 'tcx> Typed<'a, 'tcx> for &'a rustc_middle::mir::Operand<'tcx> {
    fn typed(self, tcx: TyCtxt<'tcx>, body: &Body<'tcx>) -> Ty<'tcx> { self.ty(&body.local_decls, tcx) }
}
impl<'a, 'tcx> Typed<'a, 'tcx> for &'a rustc_middle::mir::Place<'tcx> {
    fn typed(self, tcx: TyCtxt<'tcx>, body: &Body<'tcx>) -> Ty<'tcx> { self.ty(&body.local_decls, tcx).ty }
}
impl<'a, 'tcx> Typed<'a, 'tcx> for Ty<'tcx> {
    fn typed(self, _: TyCtxt<'tcx>, _: &Body<'tcx>) -> Ty<'tcx> { self }
}

/// The implementations of one trait in every crate, by the definition they are for.
pub fn implemented_for(tcx: TyCtxt<'_>, of: Option<DefId>, t: DefId) -> bool {
    of.is_some_and(|of| tcx.all_impls(of).any(|i| implements_for(tcx, i) == Some(t)))
}

pub fn diagnostic(tcx: TyCtxt<'_>, name: Symbol) -> DefId {
    tcx.get_diagnostic_item(name).unwrap_or_else(|| panic!("the library has no `{name}`"))
}
pub fn lang(item: Option<DefId>) -> DefId { item.expect("the language has this trait") }
/// Is this a function, as far as the compiler keeps a body of it?
pub fn has_body(tcx: TyCtxt<'_>, d: DefId) -> bool {
    !tcx.is_foreign_item(d) && tcx.is_mir_available(d) && !matches!(tcx.def_kind(d), DefKind::Ctor(..))
}
