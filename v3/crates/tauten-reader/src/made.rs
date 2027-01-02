//! What the compiler made of every definition of a crate, as text: its types and signatures, and of each body the compiled form, in
//! which every name is resolved and every constant that the source writes stands with its value. No place in the source is in it, and
//! no visibility: so two sources, or two configurations, whose texts are the same are the same program.
//!
//! The compiled form is the first one, before the compiler makes another one for the way to panic or for speed. Each body is built
//! for this alone: the one that the compiler works on may be past that, as of a constant that stands in a type.
use rustc_hir::def::DefKind;
use rustc_hir::def_id::{DefId, LocalDefId};
use rustc_hir::definitions::DefPathData;
use rustc_middle::mir::pretty::MirWriter;
use rustc_middle::mir::visit::Visitor;
use rustc_middle::mir::{Body, Const, ConstOperand, Location};
use rustc_middle::ty::print::{PrintTraitRefExt, with_no_trimmed_paths, with_no_visible_paths};
use rustc_middle::ty::{self, Ty, TyCtxt, TyKind, TypeSuperVisitable, TypeVisitable, TypeVisitor};
use std::collections::BTreeSet;
use std::fmt::Write;
use tauten_facts::{Made, Row};

pub fn read(tcx: TyCtxt<'_>) -> Result<Made, String> {
    with_no_visible_paths!(with_no_trimmed_paths!(all(tcx)))
}

fn all(tcx: TyCtxt<'_>) -> Result<Made, String> {
    let mut rows = vec![];
    let mut add = |d: LocalDefId, what: &str, text: String| {
        let at = tcx.sess.source_map().lookup_char_pos(tcx.def_span(d).source_callsite().lo());
        let at = format!("{}:{}", at.file.name.prefer_local_unconditionally(), at.line);
        rows.push(Row { definition: name(tcx, d.to_def_id()), text: format!("{what} {text}"), at });
    };
    for d in tcx.hir_crate_items(()).definitions() {
        if let Some((what, text)) = head(tcx, d.to_def_id()) {
            add(d, what, text);
        }
    }
    for d in tcx.hir_body_owners() {
        add(d, "body", compiled(tcx, &tcx.build_mir_inner_impl(d))?);
    }
    rows.sort();
    Ok(Made { rows, features: tcx.features().enabled_features().iter().map(ToString::to_string).collect::<BTreeSet<_>>().into_iter().collect() })
}

/// The path of a definition, by the compiler's own numbers; of an implementation its head, since its number counts the ones before it.
fn name(tcx: TyCtxt<'_>, d: DefId) -> String {
    let key = tcx.def_key(d);
    let Some(parent) = key.parent else { return String::new() };
    let above = name(tcx, DefId { index: parent, ..d });
    let own = match key.disambiguated_data.data {
        DefPathData::Impl => implementation(tcx, d),
        _ => key.disambiguated_data.as_sym(true).to_string(),
    };
    if above.is_empty() { own } else { format!("{above}::{own}") }
}

fn implementation(tcx: TyCtxt<'_>, d: DefId) -> String {
    let of = tcx.type_of(d).instantiate_identity().skip_norm_wip();
    match tcx.impl_opt_trait_ref(d) {
        Some(t) => format!("<impl {} for {of}>", t.instantiate_identity().skip_norm_wip().print_only_trait_path()),
        None => format!("<impl {of}>"),
    }
}

fn ty(tcx: TyCtxt<'_>, d: DefId) -> String { format!("{}{}", tcx.type_of(d).instantiate_identity().skip_norm_wip(), paths(tcx, &tcx.type_of(d).instantiate_identity().skip_norm_wip())) }

/// What a definition is beside its body. Nothing for one that only names others.
fn head(tcx: TyCtxt<'_>, d: DefId) -> Option<(&'static str, String)> {
    Some(match tcx.def_kind(d) {
        DefKind::Struct | DefKind::Union | DefKind::Enum => {
            let a = tcx.adt_def(d);
            let mut text = format!("{:?} {:?}", a.repr(), a.flags());
            for (n, v) in a.variants().iter_enumerated() {
                let value = if a.is_enum() { a.discriminant_for_variant(tcx, n).to_string() } else { String::new() };
                let _ = write!(text, "; {} {:?} {value}:", v.name, v.ctor_kind());
                for f in &v.fields {
                    let _ = write!(text, " {}: {},", f.name, ty(tcx, f.did));
                }
            }
            ("type", text)
        }
        DefKind::Fn | DefKind::AssocFn => {
            let sig = tcx.fn_sig(d).instantiate_identity().skip_norm_wip();
            ("signature", format!("{} {sig}{}", if tcx.is_const_fn(d) { "const" } else { "" }, paths(tcx, &sig)))
        }
        DefKind::Const { .. } | DefKind::AssocConst { .. } | DefKind::Static { .. } => ("holds", ty(tcx, d)),
        DefKind::AssocTy if tcx.defaultness(d).has_value() => ("stands for", ty(tcx, d)),
        DefKind::Impl { .. } => ("implementation", format!("{}{}", implementation(tcx, d), paths(tcx, &tcx.type_of(d).instantiate_identity().skip_norm_wip()))),
        DefKind::ExternCrate => ("extern crate", tcx.item_name(d).to_string()),
        DefKind::Trait => ("trait", tcx.associated_items(d).in_definition_order().map(|i| format!("{} {:?}, ", i.name(), i.defaultness(tcx))).collect()),
        _ => return None,
    })
}

fn compiled<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>) -> Result<String, String> {
    let mut bytes = vec![];
    MirWriter::new(tcx).write_mir_fn(body, &mut bytes).map_err(|e| e.to_string())?;
    let mut text = String::from_utf8(bytes).map_err(|e| e.to_string())?;
    // The first line names an implementation by its place. The row has its head.
    if let Some(from) = text.lines().next().and_then(|l| l.find("<impl at "))
        && let Some(to) = text[from..].find('>')
    {
        text.replace_range(from..=from + to, "<impl>");
    }
    // A product that has such a name itself is compared with the numbers as they are.
    let own = tcx.hir_crate_items(()).definitions().filter_map(|d| tcx.opt_item_name(d.to_def_id())).any(|n| n.as_str().starts_with("alloc"));
    let constants: BTreeSet<String> = Constants::of(body).into_iter().map(|d| format!("\nwith {}", definition(tcx, d))).collect();
    Ok(if own { text } else { numbered(&text) } + &paths(tcx, body) + &constants.into_iter().collect::<String>())
}

/// The constants that stand in a body by their names.
struct Constants(Vec<DefId>);
impl Constants {
    fn of(body: &Body<'_>) -> Vec<DefId> {
        let mut all = Constants(vec![]);
        all.visit_body(body);
        all.0
    }
}
impl<'tcx> Visitor<'tcx> for Constants {
    fn visit_const_operand(&mut self, c: &ConstOperand<'tcx>, _: Location) {
        if let Const::Unevaluated(u, _) = c.const_ {
            self.0.push(u.def);
        }
    }
}

/// By its crate, and its path with the compiler's numbers.
fn definition(tcx: TyCtxt<'_>, d: DefId) -> String {
    let path = match d.as_local() {
        Some(_) => name(tcx, d),
        None => crate::unit::definition(tcx, d),
    };
    format!("{:x} {path}", tcx.stable_crate_id(d.krate).as_u64())
}

/// The compiler counts what it allocates over the whole crate. Here each body counts its own.
fn numbered(text: &str) -> String {
    let (mut out, mut rest, mut known) = (String::new(), text, vec![]);
    while let Some(n) = rest.find("alloc") {
        let (before, from) = rest.split_at(n + "alloc".len());
        let digits = from.find(|c: char| !c.is_ascii_digit()).unwrap_or(from.len());
        out += before;
        if digits > 0 {
            let number = &from[..digits];
            let own = known.iter().position(|k| *k == number).unwrap_or_else(|| {
                known.push(number);
                known.len() - 1
            });
            out += &own.to_string();
        }
        rest = &from[digits..];
    }
    out + rest
}

/// The definitions that stand in it, each by its crate and its path with the compiler's numbers. Two functions, or two types, can
/// have one printed name.
fn paths<'tcx>(tcx: TyCtxt<'tcx>, of: &impl TypeVisitable<TyCtxt<'tcx>>) -> String {
    struct Named<'tcx>(TyCtxt<'tcx>, BTreeSet<String>);
    impl<'tcx> TypeVisitor<TyCtxt<'tcx>> for Named<'tcx> {
        fn visit_ty(&mut self, t: Ty<'tcx>) {
            let d = match t.kind() {
                TyKind::Adt(a, _) => Some(a.did()),
                TyKind::FnDef(d, _) | TyKind::Closure(d, _) | TyKind::Foreign(d) => Some(*d),
                _ => None,
            };
            if let Some(d) = d {
                self.1.insert(definition(self.0, d));
            }
            t.super_visit_with(self);
        }
        fn visit_const(&mut self, c: ty::Const<'tcx>) { c.super_visit_with(self); }
    }
    let mut all = Named(tcx, BTreeSet::new());
    of.visit_with(&mut all);
    if all.1.is_empty() { String::new() } else { format!("\nof {}", all.1.into_iter().collect::<Vec<_>>().join("\nof ")) }
}
