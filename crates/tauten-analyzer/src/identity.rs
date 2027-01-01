//! Resolution of references between workspace crates (`TAU-I001`).
//!
//! Every rule that follows a call or a type from one crate into another joins on
//! [`DefKey`], never on a printed path. A reference into the workspace whose
//! definition is not in the facts would otherwise drop out of every rule in
//! silence (an unmatched callee contributes no effects), so it is an error.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use tauten_facts::{CrateFacts, CrateId, DefKey, DefRef, Reference, Target};

use crate::deps::workspace_crate_names;
use crate::{ClaimBasis, Diagnostic, Severity};

/// Paths at the definition, for naming what a reference resolved to.
pub(crate) struct Names<'a>(BTreeMap<DefKey, &'a str>);

impl<'a> Names<'a> {
    pub(crate) fn of_adts(crates: &'a [CrateFacts]) -> Self {
        let adts = crates.iter().flat_map(|c| &c.adts);
        Self(adts.map(|a| (a.def_key, a.def_path.as_str())).collect())
    }

    /// The path at the definition, or the printed path outside the workspace.
    pub(crate) fn of<'r>(&self, def: &'r DefRef) -> &'r str
    where
        'a: 'r,
    {
        self.0.get(&def.key).copied().unwrap_or(&def.path)
    }

    /// True if `names` (from the configuration) lists this type, by its path at
    /// the definition or as printed here.
    pub(crate) fn listed(&self, names: &[String], def: &DefRef) -> bool {
        names.iter().any(|n| *n == def.path || n == self.of(def))
    }
}

/// Report every reference from one analysed crate into the workspace whose
/// definition is missing, once per referring crate and definition.
pub fn unresolved_references(crates: &[CrateFacts], repo_root: Option<&Path>) -> Vec<Diagnostic> {
    let mut diagnostics = Vec::new();
    let mut members: BTreeSet<String> = crates.iter().map(|c| c.crate_name.clone()).collect();
    if let Some(root) = repo_root
        && root.join("Cargo.toml").is_file()
    {
        match workspace_crate_names(root) {
            Ok(names) => members.extend(names),
            Err(err) => diagnostics.push(Diagnostic {
                rule: "TAU-I001".into(),
                severity: Severity::Error,
                claim_basis: ClaimBasis::CompilerMir,
                item: root.join("Cargo.toml").display().to_string(),
                span: Default::default(),
                message: format!("cannot list the workspace's crates: {err}"),
                detail: Some(
                    "without the list, a reference to a workspace crate that has no facts would pass unnoticed"
                        .into(),
                ),
                help: None,
            }),
        }
    }

    let extracted: BTreeSet<CrateId> = crates.iter().map(|c| c.crate_id).collect();
    let items: BTreeSet<DefKey> = crates
        .iter()
        .flat_map(|c| c.items.iter().map(|i| i.def_key))
        .collect();
    let adts: BTreeSet<DefKey> = crates
        .iter()
        .flat_map(|c| c.adts.iter().map(|a| a.def_key))
        .collect();

    for c in crates {
        let mut missing: BTreeMap<DefKey, (Reference<'_>, usize)> = BTreeMap::new();
        for r in c.references() {
            let defined = match r.target {
                Target::Item => items.contains(&r.key),
                Target::Adt => adts.contains(&r.key),
                Target::None => true,
            };
            if !defined && (extracted.contains(&r.key.krate) || members.contains(r.crate_name)) {
                missing.entry(r.key).or_insert((r, 0)).1 += 1;
            }
        }
        for (r, count) in missing.into_values() {
            let cause = if extracted.contains(&r.key.krate) {
                "has facts that do not contain it"
            } else if crates.iter().any(|c| c.crate_name == r.crate_name) {
                "has facts only from a different compilation"
            } else {
                "has no facts"
            };
            diagnostics.push(Diagnostic {
                rule: "TAU-I001".into(),
                severity: Severity::Error,
                claim_basis: ClaimBasis::CompilerMir,
                item: r.path.to_owned(),
                span: r.span.clone(),
                message: format!(
                    "crate `{}` refers to `{}` of workspace crate `{}`, whose definition cannot be resolved",
                    c.crate_name, r.path, r.crate_name
                ),
                detail: Some(format!(
                    "`{}` {cause}; {count} reference(s), first in `{}`. Effects, dependencies and protocol rules cannot follow it.",
                    r.crate_name, r.from
                )),
                help: Some(
                    "the facts are incomplete or from different builds: delete the tauten target directory and run `cargo tauten check` again"
                        .into(),
                ),
            });
        }
    }
    diagnostics
}
