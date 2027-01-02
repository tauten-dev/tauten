//! `part` and `flag` of page 1, and the types a rule asks about.
use rustc_middle::ty::{self, GenericArgsRef, Ty, TyCtxt, TyKind, TypeVisitableExt};
use std::collections::{BTreeSet, HashSet};

pub fn path(tcx: TyCtxt<'_>, def: rustc_hir::def_id::DefId) -> String {
    let text = ty::print::with_no_trimmed_paths!(tcx.def_path_str(def));
    // Without type arguments, so that a catalogue entry names a definition.
    let (mut out, mut depth) = (String::new(), 0);
    for c in text.chars() {
        match c {
            '<' => depth += 1,
            '>' => depth -= 1,
            _ if depth == 0 => out.push(c),
            _ => {}
        }
    }
    let out = out.replace("::::", "::");
    if text.starts_with('<') || out.starts_with("::") {
        text
    } else {
        out
    }
}

/// The collections and text types of the standard library. The page calls them data and flags them
/// `coll` and `text`; read by their fields alone they all hold a raw pointer.
pub fn is_collection(tcx: TyCtxt<'_>, def: rustc_hir::def_id::DefId) -> bool {
    const NAMES: &[&str] = &[
        "Vec",
        "VecDeque",
        "String",
        "HashMap",
        "HashSet",
        "BTreeMap",
        "BTreeSet",
        "Box",
        "BinaryHeap",
    ];
    !def.is_local() && is_std(tcx, def) && NAMES.contains(&tcx.item_name(def).as_str())
}

pub fn is_std(tcx: TyCtxt<'_>, def: rustc_hir::def_id::DefId) -> bool {
    matches!(
        tcx.crate_name(def.krate).as_str(),
        "core" | "alloc" | "std" | "std_detect" | "hashbrown" | "compiler_builtins" | "panic_unwind" | "libc"
    )
}

pub fn parts<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>, collections_are_data: bool) -> Vec<Ty<'tcx>> {
    match ty.kind() {
        TyKind::Adt(adt, args) => {
            if adt.is_phantom_data() || (collections_are_data && is_collection(tcx, adt.did())) {
                // A hasher inside a map is part of the collection, not of what it holds.
                return args
                    .types()
                    .filter(|t| !is_state_of_collection(tcx, *t))
                    .collect();
            }
            adt.all_fields()
                .map(|f| {
                    let t = f.ty(tcx, args).skip_norm_wip();
                    if t.has_param() || t.has_escaping_bound_vars() {
                        t
                    } else {
                        tcx.normalize_erasing_regions(
                            ty::TypingEnv::fully_monomorphized(),
                            ty::Unnormalized::new_wip(t),
                        )
                    }
                })
                .collect()
        }
        TyKind::Ref(_, t, _)
        | TyKind::RawPtr(t, _)
        | TyKind::Array(t, _)
        | TyKind::Slice(t)
        | TyKind::Pat(t, _) => vec![*t],
        TyKind::Tuple(ts) => ts.iter().collect(),
        TyKind::Closure(_, args) => args.as_closure().upvar_tys().iter().collect(),
        TyKind::Coroutine(_, args) => args.as_coroutine().upvar_tys().iter().collect(),
        _ => vec![],
    }
}

fn is_state_of_collection<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> bool {
    ty.ty_adt_def().is_some_and(|a| {
        is_std(tcx, a.did()) && matches!(tcx.item_name(a.did()).as_str(), "RandomState" | "Global")
    })
}

/// How many parts the arguments of a type or an instance may have. A graph of types may have no end, and no type comes
/// twice in it: `enum Nested<T> { One(T), Two(Box<Nested<(T, T)>>) }`. Past the limit the answer is `unknown`.
pub const PARTS: usize = 1000;

/// Counts the parts, each as often as it stands there, and stops at the limit.
pub fn too_large(args: GenericArgsRef<'_>) -> bool {
    let (mut parts, mut todo) = (0, args.types().collect::<Vec<_>>());
    while let Some(t) = todo.pop() {
        parts += 1;
        if parts > PARTS {
            return true;
        }
        match t.kind() {
            TyKind::Adt(_, a) | TyKind::Closure(_, a) => todo.extend(a.types()),
            TyKind::FnDef(_, a) => todo.extend(a.skip_binder().types()),
            TyKind::Ref(_, t, _) | TyKind::RawPtr(t, _) | TyKind::Array(t, _) | TyKind::Slice(t) | TyKind::Pat(t, _) => todo.push(*t),
            TyKind::Tuple(ts) => todo.extend(ts.iter()),
            TyKind::Coroutine(_, a) | TyKind::CoroutineClosure(_, a) | TyKind::CoroutineWitness(_, a) => todo.extend(a.types()),
            TyKind::FnPtr(s, _) => todo.extend(s.skip_binder().inputs_and_output.iter()),
            TyKind::Alias(_, a) => todo.extend(a.args.types()),
            TyKind::Dynamic(all, _) => todo.extend(all.iter().flat_map(|p| match p.skip_binder() {
                ty::ExistentialPredicate::Trait(t) => t.args.types().collect::<Vec<_>>(),
                ty::ExistentialPredicate::Projection(p) => p.args.types().chain(p.term.as_type()).collect(),
                ty::ExistentialPredicate::AutoTrait(_) => vec![],
            })),
            _ => {}
        }
    }
    false
}

/// Every type reachable through `part`, the type itself included. Nothing is opened past the limit of `too_large`.
pub fn reachable<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>, collections_are_data: bool) -> Vec<Ty<'tcx>> {
    let (mut seen, mut list, mut todo) = (HashSet::new(), vec![], vec![ty]);
    while let Some(t) = todo.pop() {
        if seen.insert(t) {
            list.push(t);
            if matches!(t.kind(), TyKind::Adt(_, args) if too_large(args)) {
                continue;
            }
            todo.extend(parts(tcx, t, collections_are_data));
        }
    }
    list
}

/// The flags of page 1 on any type reachable from this one.
pub fn flags<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>, collections_are_data: bool) -> BTreeSet<&'static str> {
    reachable(tcx, ty, collections_are_data)
        .into_iter()
        .filter_map(|t| match t.kind() {
            TyKind::FnPtr(..) => Some("fnptr"),
            TyKind::Dynamic(..) => Some("dyn"),
            TyKind::Closure(..) => Some("closure"),
            TyKind::RawPtr(..) => Some("rawptr"),
            TyKind::Param(..) => Some("param"),
            TyKind::Adt(a, _) if a.is_unsafe_cell() => Some("cell"),
            TyKind::Adt(_, args) if too_large(args) => Some("endless"),
            _ => None,
        })
        .collect()
}
