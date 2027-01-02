//! Every function and every type of the standard library, by its definition, with the path that the compiler prints. The lists of
//! the rules are made from this, and a line that names nothing in it is an error.
use crate::step::printed;
use crate::unit::definition;
use rustc_hir::def::DefKind;
use rustc_hir::def_id::{DefId, DefIndex};
use rustc_metadata::creader::CStore;
use rustc_middle::ty::TyCtxt;

/// One line for each: kind, crate and path of definition, printed path; cut at tabs.
pub fn report(tcx: TyCtxt<'_>) -> Result<String, String> {
    let mut lines = vec![];
    for wanted in ["core", "alloc", "std"] {
        let c = tcx.crates(()).iter().copied().find(|c| tcx.crate_name(*c).as_str() == wanted && crate::step::came_with_the_compiler(tcx, *c));
        let c = c.ok_or_else(|| format!("the crate `{wanted}` is not there"))?;
        let all = CStore::from_tcx(tcx).num_def_ids_untracked(c);
        for d in (0..all).map(|i| DefId { krate: c, index: DefIndex::from_usize(i) }) {
            let kind = match tcx.def_key(d).disambiguated_data.data {
                rustc_hir::definitions::DefPathData::ValueNs(_) if matches!(tcx.def_kind(d), DefKind::Fn | DefKind::AssocFn) => "fn",
                rustc_hir::definitions::DefPathData::TypeNs(_) if matches!(tcx.def_kind(d), DefKind::Struct | DefKind::Enum | DefKind::Union) => "type",
                _ => continue,
            };
            lines.push(format!("{kind}\t{wanted}::{}\t{}\n", definition(tcx, d), printed(tcx, d)));
        }
    }
    lines.sort();
    Ok(lines.concat())
}
