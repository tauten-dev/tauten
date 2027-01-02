//! Every public type of `core`, `alloc` and `std`, with the types of `attacks/sweep` in the place of its parameters: does the
//! walk of the step report every type that the compiler says is inside it? And where such a type can end in a trait object:
//! does the step find the functions of the table?
//!
//! The types are those that the compiler lists as the public children of the three crates. What is inside one is asked in
//! another way than the step asks it: by the layout, in which the compiler gives the type of each field of each variant. So
//! that the two agree is a comparison, and no repetition.
//!
//! A type is `agreed`, `differed`, or `refused` with the reason of the step. Whatever the step refuses is compared as well, as
//! far as it can be seen into.
use crate::step::{Look, Resolved, Step, library};
use crate::types::path;
use rustc_abi::VariantIdx;
use rustc_hir::def::{DefKind, Res};
use rustc_hir::def_id::DefId;
use rustc_infer::infer::TyCtxtInferExt;
use rustc_infer::traits::{Obligation, ObligationCause};
use rustc_middle::ty::layout::{LayoutCx, LayoutOf};
use rustc_middle::ty::{self, AdtDef, GenericArg, GenericArgsRef, GenericParamDefKind, Instance, Ty, TyCtxt, TyKind, TypingEnv};
use rustc_trait_selection::traits::query::evaluate_obligation::InferCtxtExt;
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::fmt::Write as _;

/// The compiler lists no more types than this inside one of its own.
const MANY: usize = 5000;

fn mono<'tcx>() -> TypingEnv<'tcx> { TypingEnv::fully_monomorphized() }

/// The structs, enums and unions that somebody can name who uses the three crates.
fn public(tcx: TyCtxt<'_>) -> BTreeMap<String, DefId> {
    let (mut seen, mut found) = (HashSet::new(), BTreeMap::new());
    let roots = tcx.crates(()).iter().map(|c| c.as_def_id()).filter(|d| library(tcx, *d));
    let mut todo: Vec<DefId> = roots.filter(|d| ["core", "alloc", "std"].contains(&tcx.crate_name(d.krate).as_str())).collect();
    assert_eq!(todo.len(), 3, "core, alloc and std");
    while let Some(m) = todo.pop() {
        if !seen.insert(m) {
            continue;
        }
        for c in tcx.module_children(m).iter().filter(|c| c.vis.is_public()) {
            match c.res {
                Res::Def(DefKind::Mod, d) => todo.push(d),
                // Two types can have one printed path, so the identity goes with it.
                Res::Def(DefKind::Struct | DefKind::Enum | DefKind::Union, d) => {
                    found.insert(format!("{} {:?}", path(tcx, d), tcx.def_path_hash(d)), d);
                }
                _ => {}
            }
        }
    }
    found
}

struct Sweep<'tcx> {
    tcx: TyCtxt<'tcx>,
    step: Step<'tcx>,
    mark: AdtDef<'tcx>,
    /// For a parameter that no `Mark` can fill.
    others: [AdtDef<'tcx>; 2],
    wrap: AdtDef<'tcx>,
    object: Ty<'tcx>,
    act: DefId,
}

impl<'tcx> Sweep<'tcx> {
    /// The `Mark` of the parameter with this number, or the one of the others.
    fn numbered(&self, of: AdtDef<'tcx>, n: u32) -> Ty<'tcx> {
        let n = ty::Const::from_target_usize(self.tcx, n.into());
        Ty::new_adt(self.tcx, of, self.tcx.mk_args(&[n.into()]))
    }

    /// Does the compiler accept the type with these arguments?
    fn holds(&self, clauses: impl IntoIterator<Item = ty::Predicate<'tcx>>) -> bool {
        let infcx = self.tcx.infer_ctxt().build(mono().typing_mode());
        clauses.into_iter().all(|c| {
            let c = self.tcx.erase_and_anonymize_regions(c);
            infcx.predicate_must_hold_modulo_regions(&Obligation::new(self.tcx, ObligationCause::dummy(), mono().param_env, c))
        })
    }

    fn implements(&self, of: DefId, args: [Ty<'tcx>; 2]) -> bool {
        self.holds([ty::Upcast::upcast(ty::TraitRef::new(self.tcx, of, args), self.tcx)])
    }

    /// Arguments that the compiler accepts for this type: a `Mark` for each parameter where its bounds allow one.
    fn filled(&self, d: DefId) -> Result<GenericArgsRef<'tcx>, String> {
        let (tcx, generics) = (self.tcx, self.tcx.generics_of(d));
        let c = &tcx.types;
        let mut choices: Vec<Vec<GenericArg<'tcx>>> = vec![];
        for p in &generics.own_params {
            choices.push(match p.kind {
                GenericParamDefKind::Lifetime => vec![tcx.lifetimes.re_erased.into()],
                GenericParamDefKind::Type { .. } => {
                    let marks = [self.mark, self.others[0], self.others[1]].map(|m| self.numbered(m, p.index));
                    marks.into_iter().chain([c.u8, c.i8, c.char]).map(|t| t.into()).collect()
                }
                GenericParamDefKind::Const { .. } => {
                    let of = tcx.type_of(p.def_id).instantiate_identity().skip_norm_wip();
                    match of.kind() {
                        TyKind::Bool => vec![ty::Const::from_bool(tcx, false).into()],
                        TyKind::Int(_) | TyKind::Uint(_) => vec![2, 1, 0].into_iter().map(|n| ty::Const::from_bits(tcx, n, mono(), of).into()).collect(),
                        _ => return Err(format!("nothing to put for a constant of type `{of}`")),
                    }
                }
            });
        }
        let many: usize = choices.iter().map(Vec::len).product();
        for n in 0..many {
            let mut rest = n;
            let args = choices.iter().map(|c| {
                let one = c[rest % c.len()];
                rest /= c.len();
                one
            });
            let args = tcx.mk_args(&args.collect::<Vec<_>>());
            if self.holds(tcx.clauses_of(d).instantiate(tcx, args).clauses.into_iter().map(|c| c.skip_norm_wip().as_predicate())) {
                return Ok(args);
            }
        }
        Err("no type of the sweep meets its bounds".into())
    }

    /// Every type inside this one, as the layout has it.
    fn compiler(&self, root: Ty<'tcx>) -> Result<HashSet<Ty<'tcx>>, String> {
        let cx = LayoutCx::new(self.tcx, mono());
        let (mut seen, mut todo) = (HashSet::new(), vec![root]);
        while let Some(t) = todo.pop() {
            let t = self.tcx.erase_and_anonymize_regions(t);
            if !seen.insert(t) {
                continue;
            }
            if seen.len() > MANY {
                return Err(format!("the compiler lists more than {MANY} types inside"));
            }
            match t.kind() {
                TyKind::Ref(_, t, _) | TyKind::RawPtr(t, _) | TyKind::Array(t, _) | TyKind::Slice(t) | TyKind::Pat(t, _) => todo.push(*t),
                TyKind::Tuple(ts) => todo.extend(ts.iter()),
                TyKind::Adt(a, _) => {
                    let layout = cx.layout_of(t).map_err(|e| format!("the compiler has no layout of `{t}`: {e}"))?;
                    for v in 0..a.variants().len() {
                        let v = VariantIdx::from_usize(v);
                        let (of, fields) = (layout.for_variant(&cx, v), a.variant(v).fields.len());
                        todo.extend((0..fields).map(|f| of.field(&cx, f).ty));
                    }
                }
                _ => {}
            }
        }
        Ok(seen)
    }

    /// The types that the walk reports. What hides its type is left closed if `see_past`.
    fn step(&self, root: Ty<'tcx>, see_past: bool) -> Result<HashSet<Ty<'tcx>>, String> {
        let mut all = HashSet::new();
        self.step.walk(root, |t| {
            all.insert(t);
            let hides = matches!(t.kind(), TyKind::Dynamic(..) | TyKind::Foreign(..) | TyKind::UnsafeBinder(..));
            Ok(if hides && see_past { Look::<()>::Leaf } else { Look::Inside })
        })?;
        Ok(all)
    }

    /// What a walk reports that a list stops at each type of the library: what the parameters bring in, and no more.
    fn listed(&self, root: Ty<'tcx>) -> Resolved<HashSet<Ty<'tcx>>> {
        let mut all = HashSet::new();
        self.step.walk(root, |t| {
            all.insert(t);
            Ok(if matches!(t.kind(), TyKind::Dynamic(..)) { Look::<()>::Leaf } else { Look::Listed })
        })?;
        Ok(all)
    }

    /// The places where a value of this type, or a pointer to one, can become one with a trait object at its end, and of these the
    /// ones for which the step does not name the function in the table.
    fn tables(&self, adt: AdtDef<'tcx>, args: GenericArgsRef<'tcx>) -> (usize, Vec<String>) {
        let (tcx, lang) = (self.tcx, self.tcx.lang_items());
        let (unsize, coerce) = (lang.unsize_trait().unwrap(), lang.coerce_unsized_trait().unwrap());
        let wrap = |t: Ty<'tcx>| Ty::new_adt(tcx, self.wrap, tcx.mk_args(&[t.into()]));
        let (mut all, mut missed) = (0, vec![]);
        for p in &tcx.generics_of(adt.did()).own_params {
            let marked = self.numbered(self.mark, p.index);
            if args[p.index as usize].as_type() != Some(marked) {
                continue;
            }
            let with = |t: Ty<'tcx>| {
                let args: Vec<_> = args.iter().enumerate().map(|(n, a)| if n == p.index as usize { t.into() } else { a }).collect();
                Ty::new_adt(tcx, adt, tcx.mk_args(&args))
            };
            for (from, to) in [(marked, self.object), (wrap(marked), wrap(self.object))] {
                let (from, to) = (with(from), with(to));
                let pointer = |t| Ty::new_imm_ref(tcx, tcx.lifetimes.re_erased, t);
                let pairs = [(unsize, from, to, pointer(from), pointer(to)), (coerce, from, to, from, to)];
                for (_, _, _, from, to) in pairs.into_iter().filter(|(of, from, to, ..)| self.implements(*of, [*from, *to])) {
                    all += 1;
                    let goal = Instance::expect_resolve(tcx, mono(), self.act, tcx.mk_args(&[marked.into()]), rustc_span::DUMMY_SP);
                    match self.step.table(from, to) {
                        Ok(found) if found.contains(&goal) => {}
                        Ok(_) => missed.push(format!("`{from}` to `{to}`")),
                        Err(why) => missed.push(format!("`{from}` to `{to}`: {why}")),
                    }
                }
            }
        }
        (all, missed)
    }
}

pub fn report(tcx: TyCtxt<'_>) -> String {
    let named = |name: &str| {
        let all = tcx.hir_crate_items(()).definitions().map(|d| d.to_def_id());
        all.filter(|d| tcx.opt_item_name(*d).is_some_and(|n| n.as_str() == name)).next().unwrap_or_else(|| panic!("no `{name}`"))
    };
    let s = Sweep {
        tcx,
        step: Step::new(tcx, mono(), "owner"),
        mark: tcx.adt_def(named("Mark")),
        others: ["Copied", "Asked"].map(|n| tcx.adt_def(named(n))),
        wrap: tcx.adt_def(named("Wrap")),
        object: tcx.erase_and_anonymize_regions(tcx.type_of(named("Object")).instantiate_identity().skip_norm_wip()),
        act: tcx.associated_item_def_ids(named("Act"))[0],
    };
    let (mut agreed, mut marked, mut lost, mut brought, mut tables) = (0, 0, 0, 0, 0);
    let of_sweep = |t: &Ty<'_>| t.ty_adt_def().is_some_and(|a| a.did().is_local());
    let (mut refused, mut differed, mut missed) = (BTreeSet::new(), BTreeSet::new(), BTreeSet::new());
    let all = public(tcx);
    for d in all.values() {
        let (name, adt) = (path(tcx, *d), tcx.adt_def(*d));
        let args = match s.filled(*d) {
            Ok(args) => args,
            Err(why) => {
                refused.insert(format!("{name}: {why}"));
                continue;
            }
        };
        let t = Ty::new_adt(tcx, adt, args);
        let compiler = match s.compiler(t) {
            Ok(all) => all,
            Err(why) => {
                refused.insert(format!("{name}: {why}"));
                continue;
            }
        };
        marked += usize::from(compiler.iter().any(of_sweep));
        let (step, whole) = (s.step(t, true), s.step(t, false));
        match (step, whole) {
            (Err(why), _) => drop(refused.insert(format!("{name}: {why}"))),
            (Ok(step), whole) => {
                // First what the parameters brought in.
                let mut not: Vec<_> = compiler.difference(&step).map(|t| (!of_sweep(t), format!("`{t}`"))).collect();
                not.sort();
                lost += usize::from(compiler.difference(&step).any(of_sweep));
                match (not.len(), whole) {
                    (0, Ok(_)) => agreed += 1,
                    (0, Err(why)) => drop(refused.insert(format!("{name}: {why}"))),
                    (n, _) => drop(differed.insert(format!("{name}: {n} types not seen, as {}", not[0].1))),
                }
            }
        }
        match s.listed(t) {
            Err(why) => drop(refused.insert(format!("{name}, by a list: {why}"))),
            Ok(listed) => {
                let mut not: Vec<_> = compiler.difference(&listed).filter(|t| of_sweep(t)).map(|t| t.to_string()).collect();
                not.sort();
                if let Some(t) = not.first() {
                    brought += 1;
                    differed.insert(format!("{name}, by a list: `{t}` not seen"));
                }
            }
        }
        let (n, not) = s.tables(adt, args);
        tables += n;
        missed.extend(not);
    }
    let mut text = String::new();
    writeln!(text, "types swept               {}", all.len()).unwrap();
    writeln!(text, "  with a mark inside      {marked}").unwrap();
    writeln!(text, "  agreed                  {agreed}").unwrap();
    writeln!(text, "  refused                 {}", refused.len()).unwrap();
    writeln!(text, "  differed                {}", differed.len() - brought).unwrap();
    writeln!(text, "    a mark not seen       {lost}").unwrap();
    writeln!(text, "    nor by a list         {brought}").unwrap();
    writeln!(text, "ends in a trait object    {tables}").unwrap();
    writeln!(text, "  not found               {}", missed.len()).unwrap();
    for (title, lines) in [("refused", refused), ("differed", differed), ("not found", missed)] {
        writeln!(text, "\n{title}:").unwrap();
        lines.iter().for_each(|l| writeln!(text, "  {l}").unwrap());
    }
    text
}
