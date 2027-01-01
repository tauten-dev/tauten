//! One function per question that a page's rule asks of the facts.
use crate::effects::Graph;
use crate::types::{flags, is_collection, path, reachable};
use rustc_hir::def::DefKind;
use rustc_hir::def_id::{DefId, LocalDefId};
use rustc_middle::mir::{
    AggregateKind, BasicBlock, Body, BorrowKind, CastKind, Place, ProjectionElem, Rvalue, StatementKind,
    TerminatorKind,
};
use rustc_middle::ty::{Instance, InstanceKind, Ty, TyCtxt, TyKind};
use std::collections::{BTreeSet, HashSet};

type Answer = (String, Vec<String>);

pub fn run(tcx: TyCtxt<'_>, query: &str) -> Answer {
    let mut parts = query.split(':');
    let (rule, subject) = (parts.next().unwrap(), parts.next().unwrap_or(""));
    let listed: Vec<&str> = parts.next().map(|l| l.split(',').collect()).unwrap_or_default();
    match rule {
        "effect" => effect(tcx, subject),
        "returns" => returns(tcx, subject),
        "shape" => shape(tcx, subject, true),
        "shape-by-fields" => shape(tcx, subject, false),
        "reached" => reached(tcx, subject),
        "instances" => instances(tcx, subject),
        "closed" => closed(tcx, subject, &listed),
        "finished" => finished(tcx, subject, &listed),
        "boundary" => boundary(tcx, subject == "all"),
        "decision" => decision(tcx, subject),
        "one-effect" => one_effect(tcx, subject),
        other => panic!("no rule {other}"),
    }
}

fn named(tcx: TyCtxt<'_>, name: &str) -> Vec<LocalDefId> {
    let is = |d: &LocalDefId| {
        matches!(
            tcx.def_kind(*d),
            DefKind::Fn | DefKind::AssocFn | DefKind::Const { .. } | DefKind::Static { .. }
        )
    };
    tcx.hir_body_owners()
        .filter(is)
        .filter(|d| tcx.item_name(d.to_def_id()).as_str() == name)
        .collect()
}

/// The compiled bodies to print: a name of the crate, or the full path of a function it reaches.
pub fn bodies_named<'tcx>(tcx: TyCtxt<'tcx>, name: &str) -> Vec<&'tcx Body<'tcx>> {
    if name.contains("::") {
        let g = Graph::new(tcx);
        let found = g
            .order
            .iter()
            .find(|i| path(tcx, i.def_id()) == name && g.nodes[*i].body.is_some());
        return found.map(|i| tcx.instance_mir(i.def)).into_iter().collect();
    }
    named(tcx, name)
        .into_iter()
        .map(|d| match tcx.def_kind(d) {
            DefKind::Fn | DefKind::AssocFn => tcx.optimized_mir(d),
            _ => tcx.mir_for_ctfe(d),
        })
        .collect()
}

fn adt_named(tcx: TyCtxt<'_>, name: &str) -> DefId {
    let items = tcx.hir_crate_items(());
    let found = items.definitions().find(|d| {
        matches!(tcx.def_kind(*d), DefKind::Struct | DefKind::Enum | DefKind::Union)
            && tcx.item_name(d.to_def_id()).as_str() == name
    });
    found.unwrap_or_else(|| panic!("no type {name}")).to_def_id()
}

fn set(kinds: impl Iterator<Item = &'static str>) -> String {
    format!("{{{}}}", kinds.collect::<Vec<_>>().join(","))
}

fn effect(tcx: TyCtxt<'_>, names: &str) -> Answer {
    let g = Graph::new(tcx);
    let (mut answers, mut why) = (BTreeSet::new(), vec![]);
    for name in names.split('+') {
        for d in named(tcx, name) {
            let (i, sig) = (Instance::mono(tcx, d.to_def_id()), signature(tcx, d.to_def_id()));
            let e = g.effect(i);
            let shape: BTreeSet<_> = sig.iter().flat_map(|t| flags(tcx, *t, true)).collect();
            let shape = if shape.is_empty() {
                String::new()
            } else {
                format!(", not of kernel shape {}", set(shape.into_iter()))
            };
            why.push(format!("eff({name}) = {}{shape}", set(e.keys().copied())));
            why.extend(e.iter().map(|(k, w)| format!("  {k}: {w}")));
            let used = g.entries_used(i);
            why.push(match used.len() {
                0 => "  rests on no catalogue entry".to_owned(),
                _ => format!("  rests on catalogue entries: {}", used.join(", ")),
            });
            answers.insert(format!("{}{shape}", set(e.keys().copied())));
        }
    }
    (answers.into_iter().collect::<Vec<_>>().join(" | "), why)
}

fn signature<'tcx>(tcx: TyCtxt<'tcx>, d: DefId) -> Vec<Ty<'tcx>> {
    let sig = tcx.fn_sig(d).instantiate_identity().skip_norm_wip();
    let sig = tcx.instantiate_bound_regions_with_erased(sig);
    sig.inputs_and_output
        .iter()
        .map(|t| tcx.erase_and_anonymize_regions(t))
        .collect()
}

fn shape(tcx: TyCtxt<'_>, name: &str, collections_are_data: bool) -> Answer {
    let d = named(tcx, name)[0].to_def_id();
    let of = |special| -> BTreeSet<_> {
        signature(tcx, d)
            .iter()
            .flat_map(|t| flags(tcx, *t, special))
            .collect()
    };
    let show = |f: BTreeSet<&'static str>| {
        if f.is_empty() {
            "kernel shape".to_owned()
        } else {
            format!("not kernel shape {}", set(f.into_iter()))
        }
    };
    let (read, literal) = (show(of(true)), show(of(false)));
    let n = tcx.generics_of(d).count();
    (
        if collections_are_data {
            read
        } else {
            literal.clone()
        },
        vec![
            format!("by the fields of every type, with no exception for the standard collections: {literal}"),
            format!("generic parameters that the signature's types do not show: {n}"),
        ],
    )
}

fn successors(body: &Body<'_>, from: BasicBlock) -> BTreeSet<BasicBlock> {
    let (mut seen, mut todo) = (
        BTreeSet::new(),
        body[from].terminator().successors().collect::<Vec<_>>(),
    );
    while let Some(b) = todo.pop() {
        if seen.insert(b) {
            todo.extend(body[b].terminator().successors());
        }
    }
    seen
}

/// Page 4, 4.6: "returns" is discharged by the effect rule when there is no panic, loop or recursion.
fn returns(tcx: TyCtxt<'_>, name: &str) -> Answer {
    let g = Graph::new(tcx);
    let i = Instance::mono(tcx, named(tcx, name)[0].to_def_id());
    let body = g.nodes[&i].body.as_ref().unwrap();
    let has_loop = body
        .basic_blocks
        .indices()
        .any(|b| successors(body, b).contains(&b));
    let (mut seen, mut todo) = (
        BTreeSet::new(),
        g.nodes[&i].calls.iter().map(|c| c.1).collect::<Vec<_>>(),
    );
    let mut recursive = false;
    while let Some(c) = todo.pop() {
        recursive |= c == i;
        if seen.insert(format!("{c:?}")) {
            todo.extend(g.nodes[&c].calls.iter().map(|c| c.1));
        }
    }
    let panics = g.effect(i).contains_key("panic");
    let answer = if panics || has_loop || recursive {
        "an engine is owed"
    } else {
        "discharged by the rule"
    };
    (
        answer.into(),
        vec![format!(
            "panic in its effect: {panics}; a loop in its body: {has_loop}; reaches itself: {recursive}"
        )],
    )
}

/// Does any row lead from `main` to this function: a call, a target of an indirect call, an initializer?
fn reached(tcx: TyCtxt<'_>, name: &str) -> Answer {
    let g = Graph::new(tcx);
    let goal = Instance::mono(tcx, named(tcx, name)[0].to_def_id());
    let (mut seen, mut todo) = (
        HashSet::new(),
        vec![Instance::mono(tcx, named(tcx, "main")[0].to_def_id())],
    );
    while let Some(i) = todo.pop() {
        if seen.insert(i) {
            todo.extend(g.nodes[&i].calls.iter().map(|c| c.1));
            todo.extend(g.nodes[&i].indirect.iter().flat_map(|s| g.targets(*s)));
        }
    }
    (
        if seen.contains(&goal) {
            "reached from main"
        } else {
            "not reached from main"
        }
        .into(),
        vec![format!(
            "instances reached from main: {}",
            if seen.len() > 1 { "more than one" } else { "one" }
        )],
    )
}

fn instances(tcx: TyCtxt<'_>, name: &str) -> Answer {
    let g = Graph::new(tcx);
    let all: Vec<_> = g
        .order
        .iter()
        .filter(|i| tcx.opt_item_name(i.def_id()).is_some_and(|n| n.as_str() == name))
        .collect();
    let keys: BTreeSet<String> = all
        .iter()
        .map(|i| {
            format!(
                "{} [{}]",
                path(tcx, i.def_id()),
                i.args
                    .types()
                    .map(|t| t.to_string())
                    .collect::<Vec<_>>()
                    .join(", ")
            )
        })
        .collect();
    (
        format!("{} instances, {} keys", all.len(), keys.len()),
        keys.into_iter().map(|k| format!("key: {k}")).collect(),
    )
}

/// `make` as page 3 lists its rows, and the changes of a T that are on no list.
fn closed<'tcx>(tcx: TyCtxt<'tcx>, name: &str, allowed_fns: &[&str]) -> Answer {
    const TRAITS: &[&str] = &[
        "Clone",
        "Copy",
        "PartialEq",
        "Eq",
        "PartialOrd",
        "Ord",
        "Hash",
        "Debug",
        "Display",
        "StructuralPartialEq",
        "TrivialClone",
        "Refined",
    ];
    let t = adt_named(tcx, name);
    let g = Graph::new(tcx);
    let mut bodies: Vec<(DefId, &Body<'tcx>, bool)> = g
        .order
        .iter()
        .filter_map(|i| Some((i.def_id(), g.nodes[i].body.as_ref()?, true)))
        .collect();
    for d in tcx.hir_body_owners().filter(|d| {
        matches!(
            tcx.def_kind(*d),
            DefKind::Const { .. } | DefKind::AssocConst { .. } | DefKind::Static { .. }
        )
    }) {
        bodies.push((d.to_def_id(), tcx.mir_for_ctfe(d), false));
    }
    let (mut rows, mut silent) = (BTreeSet::new(), BTreeSet::new());
    for (d, body, in_graph) in bodies {
        let who = path(tcx, d);
        let own = tcx
            .opt_item_name(d)
            .is_some_and(|n| allowed_fns.contains(&n.as_str()));
        let derived = tcx.is_automatically_derived(tcx.parent(d));
        let of_t = |ty: Ty<'tcx>| ty.ty_adt_def().is_some_and(|a| a.did() == t);
        // How many steps below a field of T a place ends; 0 is the field itself.
        let below = |p: &Place<'tcx>| {
            let n = p.projection.len();
            p.iter_projections()
                .position(|(b, e)| {
                    matches!(e, ProjectionElem::Field(..)) && of_t(b.ty(&body.local_decls, tcx).ty)
                })
                .map(|k| n - 1 - k)
        };
        let mut row = |how: &str| {
            if in_graph {
                rows.insert((
                    own || derived,
                    format!("{who}: {how}{}", if derived { " (standard derive)" } else { "" }),
                ));
            } else {
                silent.insert(format!(
                    "{who}: {how}, in a body that is not an instance, so `make` has no column for it"
                ));
            }
        };
        let mut quiet = vec![];
        for data in body.basic_blocks.iter() {
            for s in &data.statements {
                let StatementKind::Assign(a) = &s.kind else {
                    continue;
                };
                match below(&a.0) {
                    Some(0) => row("assignment to a field"),
                    Some(_) => quiet.push("assignment below a field"),
                    None => {}
                }
                if let Some((base, ProjectionElem::Deref)) = a.0.as_ref().last_projection()
                    && base.ty(&body.local_decls, tcx).ty.is_raw_ptr()
                    && of_t(a.0.ty(&body.local_decls, tcx).ty)
                {
                    row("write through a raw pointer");
                }
                match &a.1 {
                    Rvalue::Aggregate(k, _) if matches!(**k, AggregateKind::Adt(d, ..) if d == t) => {
                        row("struct expression")
                    }
                    Rvalue::Cast(CastKind::Transmute, _, to) if of_t(*to) => row("transmute"),
                    Rvalue::Ref(_, BorrowKind::Mut { .. }, p) if below(p).is_some() => {
                        quiet.push("`&mut` borrow of a field")
                    }
                    _ => {}
                }
            }
            if let Some(TerminatorKind::Call { destination, .. }) = data.terminator.as_ref().map(|t| &t.kind)
            {
                match below(destination) {
                    Some(0) => row("call result written to a field"),
                    Some(_) => quiet.push("call result written below a field"),
                    None => {}
                }
            }
        }
        if !own && !derived {
            silent.extend(quiet.into_iter().map(|q| format!("{who}: {q}")));
        }
    }
    let impls: BTreeSet<(String, bool)> = tcx
        .all_local_trait_impls(())
        .iter()
        .flat_map(|(tr, is)| is.iter().map(move |i| (*tr, *i)))
        .filter(|(_, i)| {
            tcx.type_of(*i)
                .instantiate_identity()
                .skip_norm_wip()
                .ty_adt_def()
                .is_some_and(|a| a.did() == t)
        })
        .map(|(tr, i)| {
            (
                tcx.item_name(tr).to_string(),
                tcx.is_automatically_derived(i.to_def_id()) || tcx.item_name(tr).as_str() == "Refined",
            )
        })
        .collect();
    let bad_impls: Vec<_> = impls
        .iter()
        .filter(|(n, derived)| !derived || !TRAITS.contains(&n.as_str()))
        .collect();
    let ty = tcx.type_of(t).instantiate_identity().skip_norm_wip();
    let (thaw, literal) = (flags(tcx, ty, true), flags(tcx, ty, false));
    let frozen = !thaw.contains("cell") && !thaw.contains("rawptr");
    let outside: Vec<_> = rows.iter().filter(|(ok, _)| !ok).collect();
    let mut answer = vec![];
    if !outside.is_empty() {
        answer.push("made outside");
    }
    if !bad_impls.is_empty() {
        answer.push("trait not allowed");
    }
    if !frozen {
        answer.push("not frozen");
    }
    let answer = if answer.is_empty() {
        "closed".to_owned()
    } else {
        format!("not closed: {}", answer.join(", "))
    };
    let mut why: Vec<_> = rows
        .iter()
        .map(|(ok, r)| format!("make: {r}{}", if *ok { "" } else { "  <- outside Intro and Ops" }))
        .collect();
    why.extend(silent.iter().map(|s| format!("no row: {s}")));
    why.extend(impls.iter().map(|(n, d)| {
        format!(
            "impl: {n}{}",
            if *d { " (derive or macro)" } else { " (by hand)" }
        )
    }));
    why.push(format!(
        "flags reachable by part: {}; with the standard collections read by their fields: {}",
        set(thaw.into_iter()),
        set(literal.into_iter())
    ));
    (answer, why)
}

/// The obligation's closure: drop rows that reach T, and the five functions the page names.
fn finished<'tcx>(tcx: TyCtxt<'tcx>, name: &str, finishers: &[&str]) -> Answer {
    const NAMED: &[&str] = &["forget", "leak"];
    let t = adt_named(tcx, name);
    let g = Graph::new(tcx);
    let holds = |ty: Ty<'tcx>| -> bool {
        // A reference is not the value: dropping it ends nothing.
        let ty = tcx.erase_and_anonymize_regions(ty);
        owned(tcx, ty)
            .iter()
            .any(|p| p.ty_adt_def().is_some_and(|a| a.did() == t))
    };
    let (mut bad, mut why) = (false, vec![]);
    for i in &g.order {
        let Some(body) = &g.nodes[i].body else { continue };
        let who = format!(
            "{}{}",
            path(tcx, i.def_id()),
            if let InstanceKind::Shim(_) = i.def {
                format!(
                    " for {}",
                    i.args
                        .types()
                        .map(|t| t.to_string())
                        .collect::<Vec<_>>()
                        .join(", ")
                )
            } else {
                String::new()
            }
        );
        if tcx
            .opt_item_name(i.def_id())
            .is_some_and(|n| finishers.contains(&n.as_str()))
        {
            continue;
        }
        for data in body.basic_blocks.iter() {
            match data.terminator.as_ref().map(|t| &t.kind) {
                Some(TerminatorKind::Drop { place, .. }) => {
                    let ty = place.ty(&body.local_decls, tcx).ty;
                    if holds(ty) {
                        let excused = data.is_cleanup && !g.effect(*i).contains_key("panic");
                        bad |= !excused;
                        let path = if data.is_cleanup { "unwind" } else { "normal" };
                        why.push(format!(
                            "drop: {who}: {ty}, {path}{}",
                            if excused {
                                ", excused: no panic in its effect"
                            } else {
                                "  <- outside the finishers"
                            }
                        ));
                    } else if matches!(ty.kind(), TyKind::Dynamic(..))
                        || ty
                            .boxed_ty()
                            .is_some_and(|b| matches!(b.kind(), TyKind::Dynamic(..)))
                    {
                        why.push(format!("drop: {who}: {ty}: `part` ends at the trait object"));
                    }
                }
                _ => {}
            }
        }
        for (_, c) in &g.nodes[i].calls {
            let (n, p) = (
                tcx.opt_item_name(c.def_id())
                    .map(|n| n.to_string())
                    .unwrap_or_default(),
                path(tcx, c.def_id()),
            );
            let listed = NAMED.contains(&n.as_str())
                || (n == "new"
                    && ["ManuallyDrop", "rc::Rc", "sync::Arc"]
                        .iter()
                        .any(|w| p.contains(w)));
            if listed && !i.def_id().is_local() {
                continue;
            }
            if listed && c.args.types().any(holds) {
                bad = true;
                why.push(format!("call: {who}: {p}  <- on the page's list"));
            }
        }
    }
    why.dedup();
    (
        if bad {
            "ends outside a finisher"
        } else {
            "every value is finished"
        }
        .into(),
        why,
    )
}

fn owned<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> Vec<Ty<'tcx>> {
    if ty.is_ref() || ty.is_raw_ptr() {
        return vec![];
    }
    reachable(tcx, ty, true)
}

/// Rule B. `all` counts the functions of trait impls, which the compiler calls public.
fn boundary(tcx: TyCtxt<'_>, all: bool) -> Answer {
    let mut bad = vec![];
    for d in tcx
        .hir_body_owners()
        .filter(|d| matches!(tcx.def_kind(*d), DefKind::Fn | DefKind::AssocFn))
    {
        let in_trait_impl = tcx.trait_impl_of_assoc(d.to_def_id()).is_some();
        if !tcx.visibility(d.to_def_id()).is_public() || (in_trait_impl && !all) {
            continue;
        }
        for t in signature(tcx, d.to_def_id()) {
            if !domain(tcx, t, 0) {
                bad.push(format!(
                    "{}: `{t}` is not a domain type",
                    path(tcx, d.to_def_id())
                ));
            }
        }
    }
    (
        if bad.is_empty() {
            "rule B holds"
        } else {
            "rule B is broken"
        }
        .into(),
        bad,
    )
}

fn is_construct(tcx: TyCtxt<'_>, d: DefId) -> bool {
    let marker = tcx
        .all_local_trait_impls(())
        .iter()
        .filter(|(t, _)| tcx.item_name(**t).as_str() == "Refined");
    marker.flat_map(|(_, i)| i).any(|i| {
        tcx.type_of(*i)
            .instantiate_identity()
            .skip_norm_wip()
            .ty_adt_def()
            .is_some_and(|a| a.did() == d)
    })
}

fn domain<'tcx>(tcx: TyCtxt<'tcx>, t: Ty<'tcx>, depth: usize) -> bool {
    if depth > 8 {
        return true;
    }
    match t.kind() {
        TyKind::Bool => true,
        TyKind::Tuple(ts) => ts.iter().all(|t| domain(tcx, t, depth + 1)),
        TyKind::Ref(_, t, _) => domain(tcx, *t, depth + 1),
        TyKind::Adt(a, args) => {
            let name = tcx.item_name(a.did());
            if !a.did().is_local() && matches!(name.as_str(), "Option" | "Result") {
                return args.types().all(|t| domain(tcx, t, depth + 1));
            }
            if a.is_enum() && a.all_fields().next().is_none() {
                return true;
            }
            a.did().is_local()
                && !is_collection(tcx, a.did())
                && (is_construct(tcx, a.did())
                    || a.all_fields()
                        .all(|f| domain(tcx, f.ty(tcx, args).skip_norm_wip(), depth + 1)))
        }
        _ => false,
    }
}

/// Page 4, 4.3: a decision is a function whose return type has finitely many outcome classes.
fn decision(tcx: TyCtxt<'_>, name: &str) -> Answer {
    let d = named(tcx, name)[0].to_def_id();
    let out = *signature(tcx, d).last().unwrap();
    let classes: Option<Vec<String>> = match out.kind() {
        TyKind::Bool => Some(vec!["false".into(), "true".into()]),
        TyKind::Adt(a, _) if a.is_enum() => Some(a.variants().iter().map(|v| v.name.to_string()).collect()),
        _ => None,
    };
    let why = vec![
        format!("return type: {out}"),
        format!(
            "outcome classes: {}",
            classes.as_ref().map_or("none".into(), |c| c.join(", "))
        ),
    ];
    (
        classes.map_or("not a decision".into(), |c| {
            format!("a decision with {} classes", c.len())
        }),
        why,
    )
}

/// Rule I4: no effectful call site reachable from the return of an effectful call site.
fn one_effect(tcx: TyCtxt<'_>, name: &str) -> Answer {
    let g = Graph::new(tcx);
    let i = Instance::mono(tcx, named(tcx, name)[0].to_def_id());
    let node = &g.nodes[&i];
    let body = node.body.as_ref().unwrap();
    let effectful: Vec<_> = node
        .calls
        .iter()
        .filter(|(_, c)| g.effect(*c).keys().any(|k| *k != "panic"))
        .collect();
    let bad = effectful.iter().any(|(b, _)| {
        let after = successors(body, BasicBlock::from_usize(*b));
        effectful
            .iter()
            .any(|(c, _)| after.contains(&BasicBlock::from_usize(*c)))
    });
    let why = effectful
        .iter()
        .map(|(b, c)| {
            format!(
                "bb{b}: {} {}",
                path(tcx, c.def_id()),
                set(g.effect(*c).keys().copied())
            )
        })
        .collect();
    (
        if bad { "rule I4 is broken" } else { "rule I4 holds" }.into(),
        why,
    )
}
