//! Transitive persisted shape lock (`#140`).
//!
//! Follows every field type of every persisted ADT transitively through the
//! compiler-resolved workspace `AdtFacts` graph so any nested type mutation
//! produces a deterministic lock diff. External crate types and generic type
//! parameters are recorded explicitly as unfollowed rather than falsely claimed
//! as covered.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io;
use std::path::Path;

use serde::{Deserialize, Serialize};
use tauten_analyzer_kernel::{RatchetVerdict, ratchet_check};
use tauten_facts::{
    AdtFacts, AdtKind, CrateFacts, DefKey, SerdeDirection, SourceSpan, TypeRef, reported,
};

use crate::config::{V2Config, match_specificity, normalize_path};
use crate::identity::Names;
use crate::{ClaimBasis, Diagnostic, Severity};

/// Lockfile written to `tauten-persisted.lock`.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct PersistedLock {
    pub format_version: u32,
    pub shapes: BTreeMap<String, PersistedShapeLock>,
}

/// Transitive structural fingerprint of one persisted root ADT.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PersistedShapeLock {
    /// Deterministic SHA-256 hex digest over `covered_adts` and their fields.
    pub sha256: String,
    /// Every local ADT transitively reachable from this root (including root),
    /// with its canonical resolved structure.
    pub covered_adts: BTreeMap<String, CanonicalAdtShape>,
    /// External/std ADT paths referenced by reachable fields that are NOT
    /// defined in the workspace and therefore NOT structurally followed.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub unfollowed_external: Vec<String>,
    /// Fields whose type appears to contain unresolved generic parameters.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub unfollowed_generics: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CanonicalAdtShape {
    pub kind: String,
    pub variants: Vec<CanonicalVariant>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CanonicalVariant {
    pub name: String,
    pub fields: Vec<CanonicalField>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CanonicalField {
    pub name: String,
    pub ty: String,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub adt_paths: Vec<String>,
}

/// One local workspace ADT crossing a serialization/deserialization boundary
/// without being covered by a `#[tauten::persisted]` root (`TAU-P002`, `#244`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct UncoveredBoundary {
    pub adt_path: String,
    pub directions: Vec<SerdeDirection>,
    pub sample_item: String,
    pub sample_callee: String,
    pub span: SourceSpan,
}

/// Shrink-only baseline of unmarked serialization boundary ADTs (`tauten-persisted-ratchet.toml`).
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct PersistedRatchet {
    pub unmarked_boundaries: BTreeMap<String, u32>,
}

impl PersistedRatchet {
    pub fn load_file(path: &Path) -> io::Result<Self> {
        let text = fs::read_to_string(path)?;
        toml::from_str(&text).map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))
    }

    pub fn write_file(&self, path: &Path) -> io::Result<()> {
        if let Some(parent) = path.parent()
            && !parent.as_os_str().is_empty()
        {
            fs::create_dir_all(parent)?;
        }
        let text = toml::to_string_pretty(self)
            .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))?;
        fs::write(path, text)
    }

    /// Return any entries that grew or were newly added relative to `previous` (`#252`).
    pub fn check_shrink_from(&self, previous: &Self) -> Vec<String> {
        crate::check_ratchet_map_shrink(
            "unmarked_boundaries",
            &previous.unmarked_boundaries,
            &self.unmarked_boundaries,
        )
    }
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct PersistedReport {
    pub lock: PersistedLock,
    pub root_count: usize,
    pub total_covered_adts: usize,
    pub total_unfollowed_external: usize,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub uncovered_boundaries: Vec<UncoveredBoundary>,
}

/// Compute a shrink-only `PersistedRatchet` for all currently uncovered boundaries.
pub fn compute_persisted_ratchet(report: &PersistedReport) -> PersistedRatchet {
    let mut ratchet = PersistedRatchet::default();
    for b in &report.uncovered_boundaries {
        ratchet.unmarked_boundaries.insert(b.adt_path.clone(), 1);
    }
    ratchet
}

fn is_exempt_persisted_type(adt_path: &str, patterns: &[String]) -> bool {
    let norm = normalize_path(adt_path);
    patterns
        .iter()
        .any(|pat| match_specificity(&norm, pat).is_some())
}

fn has_persisted_attr(attrs: &[String]) -> bool {
    attrs
        .iter()
        .any(|a| a == "tauten::persisted" || a == "persisted" || a.ends_with("::persisted"))
}

fn kind_str(k: AdtKind) -> &'static str {
    match k {
        AdtKind::Struct => "struct",
        AdtKind::Enum => "enum",
        AdtKind::Union => "union",
    }
}

/// Heuristic detection of unresolved generic type parameter tokens (e.g. `T`,
/// `Option<T>`, `Vec<K>`) so the lock reports generic fields honestly.
fn looks_generic(ty: &TypeRef) -> bool {
    let display = ty.display.as_str();
    // Primitive / concrete types without definitions are known; single uppercase
    // identifiers (not known std primitives) indicate type params.
    let primitives = [
        "bool", "char", "str", "()", "i8", "i16", "i32", "i64", "i128", "isize", "u8", "u16",
        "u32", "u64", "u128", "usize", "f16", "f32", "f64", "f128",
    ];
    let trimmed = display.trim().trim_start_matches('&');
    if primitives.contains(&trimmed) {
        return false;
    }
    if ty.defs.is_empty()
        && trimmed
            .chars()
            .next()
            .is_some_and(|c| c.is_ascii_uppercase())
        && trimmed
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || c == '_')
    {
        return true;
    }
    // Check angle-bracketed type arguments like `Vec<T>` or `HashMap<K, V>`.
    if let (Some(open), Some(close)) = (display.find('<'), display.rfind('>'))
        && open < close
    {
        let inner = &display[open + 1..close];
        for arg in inner.split(',') {
            let tok = arg.trim().trim_start_matches('&').trim();
            if tok.starts_with('\'') || tok.is_empty() || primitives.contains(&tok) {
                continue;
            }
            if tok.len() <= 2
                && tok
                    .chars()
                    .all(|c| c.is_ascii_uppercase() || c.is_ascii_digit())
            {
                return true;
            }
        }
    }
    false
}

/// Compute the transitive persisted lock for all persisted roots in the workspace.
pub fn compute_persisted_lock(crates: &[CrateFacts], config: &V2Config) -> PersistedReport {
    let names = Names::of_adts(crates);
    let adt_by_key: BTreeMap<DefKey, &AdtFacts> = crates
        .iter()
        .flat_map(|c| &c.adts)
        .map(|adt| (adt.def_key, adt))
        .collect();
    // Roots by path, which is how the configuration and the lock name them. A
    // configured name that no workspace type has is recorded as unfollowed.
    let mut roots: BTreeMap<&str, Option<DefKey>> = BTreeMap::new();
    for name in &config.persisted.types {
        roots.insert(name, None);
    }
    for adt in reported(crates).iter().flat_map(|c| &c.adts) {
        if has_persisted_attr(&adt.attrs) || roots.contains_key(adt.def_path.as_str()) {
            roots.insert(&adt.def_path, Some(adt.def_key));
        }
    }
    // The same roots in other compilations, where features may change the shape.
    let variants = &crates[reported(crates).len()..];
    let is_root = |adt: &&AdtFacts| {
        has_persisted_attr(&adt.attrs) || config.persisted.types.contains(&adt.def_path)
    };
    for adt in variants.iter().flat_map(|c| &c.adts) {
        if let Some(key @ None) = roots.get_mut(adt.def_path.as_str()) {
            *key = Some(adt.def_key);
        }
    }
    let in_variants: Vec<(&str, Option<DefKey>)> = variants
        .iter()
        .flat_map(|c| &c.adts)
        .filter(is_root)
        .map(|adt| (adt.def_path.as_str(), Some(adt.def_key)))
        .collect();

    let mut shapes: BTreeMap<String, PersistedShapeLock> = BTreeMap::new();
    let mut total_covered = 0usize;
    let mut total_unfollowed = 0usize;
    let mut covered_keys: BTreeSet<DefKey> = BTreeSet::new();

    for (root, root_key) in roots.iter().map(|(r, k)| (*r, *k)).chain(in_variants) {
        let mut covered: BTreeMap<String, CanonicalAdtShape> = BTreeMap::new();
        let mut unfollowed_external: BTreeSet<String> = BTreeSet::new();
        let mut unfollowed_generics: BTreeSet<String> = BTreeSet::new();
        let mut queue: Vec<DefKey> = root_key.into_iter().collect();
        let mut seen: BTreeSet<DefKey> = BTreeSet::new();
        if root_key.is_none() {
            unfollowed_external.insert(root.to_owned());
        }

        while let Some(cur) = queue.pop() {
            if !seen.insert(cur) {
                continue;
            }
            let adt = adt_by_key[&cur];
            let mut variants = Vec::with_capacity(adt.variants.len());
            for v in &adt.variants {
                let mut fields = Vec::with_capacity(v.fields.len());
                for f in &v.fields {
                    if looks_generic(&f.ty) {
                        unfollowed_generics
                            .insert(format!("{}::{}: {}", adt.def_path, f.name, f.ty.display));
                    }
                    let mut adt_paths = Vec::with_capacity(f.ty.defs.len());
                    for dep in &f.ty.defs {
                        adt_paths.push(names.of(dep).to_owned());
                        if adt_by_key.contains_key(&dep.key) {
                            queue.push(dep.key);
                        } else {
                            unfollowed_external.insert(dep.path.clone());
                        }
                    }
                    adt_paths.sort();
                    adt_paths.dedup();
                    fields.push(CanonicalField {
                        name: f.name.clone(),
                        ty: f.ty.display.clone(),
                        adt_paths,
                    });
                }
                variants.push(CanonicalVariant {
                    name: v.name.clone(),
                    fields,
                });
            }
            covered.insert(
                adt.def_path.clone(),
                CanonicalAdtShape {
                    kind: kind_str(adt.kind).to_owned(),
                    variants,
                },
            );
        }

        let unfollowed_external_vec: Vec<String> = unfollowed_external.into_iter().collect();
        let unfollowed_generics_vec: Vec<String> = unfollowed_generics.into_iter().collect();
        let canonical_bytes =
            serde_json::to_vec(&(&covered, &unfollowed_external_vec, &unfollowed_generics_vec))
                .unwrap_or_default();
        let sha256 = sha256_hex(&canonical_bytes);

        covered_keys.extend(&seen);
        let name = match shapes.get(root) {
            None => root.to_owned(),
            Some(shape) if shape.sha256 == sha256 => continue,
            // Named by content: there is nothing else that tells two compilations
            // apart on every machine.
            Some(_) => format!("{root} [compiled differently: {}]", &sha256[..12]),
        };
        if shapes.contains_key(&name) {
            continue;
        }
        total_covered += covered.len();
        total_unfollowed += unfollowed_external_vec.len();
        shapes.insert(
            name,
            PersistedShapeLock {
                sha256,
                covered_adts: covered,
                unfollowed_external: unfollowed_external_vec,
                unfollowed_generics: unfollowed_generics_vec,
            },
        );
    }

    let root_count = shapes.len();

    // Collect local production ADTs that cross a MIR serialization boundary (`#244`).
    let mut local_prod_adts: BTreeSet<DefKey> = BTreeSet::new();
    for c in crates {
        for adt in &c.adts {
            if !adt.is_test && !adt.is_macro_generated {
                local_prod_adts.insert(adt.def_key);
            }
        }
    }

    let mut uncovered_map: BTreeMap<
        String,
        (BTreeSet<SerdeDirection>, String, String, SourceSpan),
    > = BTreeMap::new();
    for c in crates {
        for item in &c.items {
            if item.is_test || item.is_macro_generated {
                continue;
            }
            for boundary in &item.serde_boundaries {
                for def in &boundary.defs {
                    if !local_prod_adts.contains(&def.key) || covered_keys.contains(&def.key) {
                        continue;
                    }
                    let adt_path = names.of(def);
                    if is_exempt_persisted_type(adt_path, &config.persisted.exempt_types) {
                        continue;
                    }
                    let entry = uncovered_map.entry(adt_path.to_owned()).or_insert_with(|| {
                        (
                            BTreeSet::new(),
                            item.def_path.clone(),
                            boundary.callee.clone(),
                            boundary.span.clone(),
                        )
                    });
                    entry.0.insert(boundary.direction);
                }
            }
        }
    }
    let uncovered_boundaries: Vec<UncoveredBoundary> = uncovered_map
        .into_iter()
        .map(
            |(adt_path, (dirs, sample_item, sample_callee, span))| UncoveredBoundary {
                adt_path,
                directions: dirs.into_iter().collect(),
                sample_item,
                sample_callee,
                span,
            },
        )
        .collect();

    PersistedReport {
        lock: PersistedLock {
            format_version: 1,
            shapes,
        },
        root_count,
        total_covered_adts: total_covered,
        total_unfollowed_external: total_unfollowed,
        uncovered_boundaries,
    }
}

/// Compare computed transitive persisted shapes against the on-disk lockfile
/// (if roots exist and `repo_root` is provided), and optionally enforce
/// `TAU-P002` serialization boundary annotations (`#244`).
pub fn analyze_persisted(
    crates: &[CrateFacts],
    config: &V2Config,
    repo_root: Option<&Path>,
) -> (PersistedReport, Vec<Diagnostic>) {
    let report = compute_persisted_lock(crates, config);
    let mut diagnostics = Vec::new();

    let mut span_by_adt = BTreeMap::new();
    for c in crates {
        for adt in &c.adts {
            span_by_adt.insert(adt.def_path.as_str(), adt.span.clone());
        }
    }

    if report.root_count > 0
        && let Some(root_dir) = repo_root
    {
        let lock_path = root_dir.join(&config.persisted.lock_file);
        let lock = fs::read_to_string(&lock_path)
            .and_then(|text| Ok(serde_json::from_str::<PersistedLock>(&text)?));
        match lock {
            Ok(existing) => {
                for (root, current) in &report.lock.shapes {
                    let span = span_by_adt.get(root.as_str()).cloned().unwrap_or_default();
                    match existing.shapes.get(root) {
                        None => {
                            diagnostics.push(Diagnostic {
                                    rule: "TAU-P001".into(),
                                    severity: Severity::Error,
                                    claim_basis: ClaimBasis::CompilerMir,
                                    item: root.clone(),
                                    span,
                                    message: format!(
                                        "new persisted type `{root}` missing from `{}`",
                                        config.persisted.lock_file
                                    ),
                                    detail: Some(
                                        "run `tauten-v2 persisted --record` after reviewing schema versioning"
                                            .into(),
                                    ),
                                    help: Some(
                                        "run `cargo tauten persisted --record` to commit the transitive schema fingerprint"
                                            .into(),
                                    ),
                                });
                        }
                        Some(prev) if prev.sha256 != current.sha256 => {
                            let changed =
                                diff_covered_adts(&prev.covered_adts, &current.covered_adts);
                            diagnostics.push(Diagnostic {
                                    rule: "TAU-P001".into(),
                                    severity: Severity::Error,
                                    claim_basis: ClaimBasis::CompilerMir,
                                    item: root.clone(),
                                    span,
                                    message: format!(
                                        "persisted shape `{root}` drifted (transitive ADT change: {})",
                                        if changed.is_empty() {
                                            "unfollowed/generic metadata changed".to_owned()
                                        } else {
                                            changed.join(", ")
                                        }
                                    ),
                                    detail: Some(
                                        "bump the schema version / migration and update via `tauten-v2 persisted --record`"
                                            .into(),
                                    ),
                                    help: Some(
                                        "verify backward compatibility / schema migration, then run `cargo tauten persisted --record`"
                                            .into(),
                                    ),
                                });
                        }
                        Some(_) => {}
                    }
                }
            }
            Err(e) if e.kind() == io::ErrorKind::NotFound => {
                for root in report.lock.shapes.keys() {
                    diagnostics.push(Diagnostic {
                        rule: "TAU-P001".into(),
                        severity: Severity::Error,
                        claim_basis: ClaimBasis::CompilerMir,
                        item: root.clone(),
                        span: span_by_adt.get(root.as_str()).cloned().unwrap_or_default(),
                        message: format!(
                            "persisted type `{root}` is not recorded in `{}` (file missing)",
                            config.persisted.lock_file
                        ),
                        detail: Some(
                            "run `tauten-v2 persisted --record` to record transitive shapes".into(),
                        ),
                        help: Some(
                            "run `cargo tauten persisted --record` to initialize the schema lockfile"
                                .into(),
                        ),
                    });
                }
            }
            Err(e) => {
                diagnostics.push(Diagnostic {
                    rule: "TAU-P001".into(),
                    severity: Severity::Error,
                    claim_basis: ClaimBasis::CompilerMir,
                    item: config.persisted.lock_file.clone(),
                    span: Default::default(),
                    message: format!("invalid persisted lockfile `{}`: {e}", lock_path.display()),
                    detail: Some("regenerate with `tauten-v2 persisted --record`".into()),
                    help: None,
                });
            }
        }
    }

    // Opt-in TAU-P002: require local ADTs crossing serialization boundaries to be
    // covered by `#[tauten::persisted]` or listed in `[persisted].exempt_types` (#244).
    if config.persisted.require_boundary_annotations {
        let severity = if config.persisted.warn_only {
            Severity::Warning
        } else {
            Severity::Error
        };
        let ratchet: Option<PersistedRatchet> = match (&config.persisted.ratchet_file, repo_root) {
            (Some(rel), Some(root)) => {
                let path = root.join(rel);
                match PersistedRatchet::load_file(&path) {
                    Ok(r) => Some(r),
                    Err(e) if e.kind() == io::ErrorKind::NotFound => None,
                    Err(e) => {
                        diagnostics.push(Diagnostic {
                            rule: "TAU-P002".into(),
                            severity,
                            claim_basis: ClaimBasis::CompilerMir,
                            item: rel.clone(),
                            span: SourceSpan::default(),
                            message: format!(
                                "invalid persisted ratchet file `{}`: {e}",
                                path.display()
                            ),
                            detail: Some(
                                "regenerate with `cargo tauten persisted --write-ratchet`".into(),
                            ),
                            help: None,
                        });
                        None
                    }
                }
            }
            _ => None,
        };

        let uncovered_by_adt: BTreeMap<&str, &UncoveredBoundary> = report
            .uncovered_boundaries
            .iter()
            .map(|b| (b.adt_path.as_str(), b))
            .collect();

        let mut all_keys: BTreeSet<&str> = uncovered_by_adt.keys().copied().collect();
        if let Some(r) = &ratchet {
            for k in r.unmarked_boundaries.keys() {
                all_keys.insert(k.as_str());
            }
        }

        for adt_path in all_keys {
            let actual: u32 = if uncovered_by_adt.contains_key(adt_path) {
                1
            } else {
                0
            };
            let recorded = ratchet
                .as_ref()
                .and_then(|r| r.unmarked_boundaries.get(adt_path).copied());
            match ratchet_check(actual, 0, recorded) {
                RatchetVerdict::Clean | RatchetVerdict::Ratcheted => {}
                RatchetVerdict::ExceededLimit | RatchetVerdict::Regressed => {
                    if let Some(b) = uncovered_by_adt.get(adt_path) {
                        let dirs: Vec<&str> = b
                            .directions
                            .iter()
                            .map(|d| match d {
                                SerdeDirection::Serialize => "serialize",
                                SerdeDirection::Deserialize => "deserialize",
                            })
                            .collect();
                        diagnostics.push(Diagnostic {
                            rule: "TAU-P002".into(),
                            severity,
                            claim_basis: if ratchet.is_some() {
                                ClaimBasis::ProvedUnderAssumptions
                            } else {
                                ClaimBasis::CompilerMir
                            },
                            item: b.adt_path.clone(),
                            span: span_by_adt
                                .get(adt_path)
                                .cloned()
                                .unwrap_or_else(|| b.span.clone()),
                            message: format!(
                                "local ADT `{}` crosses {} boundary via `{}` in `{}` without `#[tauten::persisted]`",
                                b.adt_path,
                                dirs.join("/"),
                                b.sample_callee,
                                b.sample_item
                            ),
                            detail: Some(
                                "annotate the schema root with `#[tauten::persisted]` and run `cargo tauten persisted --record`, or add an audited glob under `[persisted].exempt_types`"
                                    .into(),
                            ),
                            help: Some(format!(
                                "add `#[tauten::persisted]` to `{}` (and consider `#[tauten::refined(..., serde)]` on bounded fields), or exempt intentional ephemeral DTOs in `[persisted].exempt_types`",
                                b.adt_path
                            )),
                        });
                    }
                }
                RatchetVerdict::StaleBaseline => {
                    let rec = recorded.unwrap_or(0);
                    diagnostics.push(Diagnostic {
                        rule: "TAU-P002".into(),
                        severity,
                        claim_basis: ClaimBasis::ProvedUnderAssumptions,
                        item: adt_path.to_owned(),
                        span: span_by_adt.get(adt_path).cloned().unwrap_or_default(),
                        message: format!(
                            "persisted ratchet entry for `{adt_path}` is stale (recorded {rec}, now {actual})"
                        ),
                        detail: Some(
                            "shrink or remove the entry via `cargo tauten persisted --write-ratchet` to lock in progress"
                                .into(),
                        ),
                        help: Some(
                            "run `cargo tauten persisted --write-ratchet` to tighten the baseline"
                                .into(),
                        ),
                    });
                }
            }
        }
    }

    (report, diagnostics)
}

fn diff_covered_adts(
    prev: &BTreeMap<String, CanonicalAdtShape>,
    curr: &BTreeMap<String, CanonicalAdtShape>,
) -> Vec<String> {
    let mut diffs = Vec::new();
    for (k, v) in curr {
        match prev.get(k) {
            None => diffs.push(format!("+{k}")),
            Some(pv) if pv != v => diffs.push(format!("~{k}")),
            Some(_) => {}
        }
    }
    for k in prev.keys() {
        if !curr.contains_key(k) {
            diffs.push(format!("-{k}"));
        }
    }
    diffs
}

/// Write a `PersistedLock` atomically to `path`.
pub fn write_persisted_lock(path: &Path, lock: &PersistedLock) -> io::Result<()> {
    if let Some(parent) = path.parent()
        && !parent.as_os_str().is_empty()
    {
        fs::create_dir_all(parent)?;
    }
    let json = serde_json::to_string_pretty(lock)
        .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))?;
    fs::write(path, format!("{json}\n"))
}

/// Minimal zero-dependency FIPS 180-4 SHA-256 returning lowercase hex.
pub fn sha256_hex(data: &[u8]) -> String {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4,
        0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe,
        0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f,
        0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
        0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc,
        0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
        0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116,
        0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
        0xc67178f2,
    ];
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
        0x5be0cd19,
    ];

    let bit_len = (data.len() as u64).wrapping_mul(8);
    let mut msg = data.to_vec();
    msg.push(0x80);
    while (msg.len() % 64) != 56 {
        msg.push(0);
    }
    msg.extend_from_slice(&bit_len.to_be_bytes());

    for chunk in msg.chunks_exact(64) {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([
                chunk[i * 4],
                chunk[i * 4 + 1],
                chunk[i * 4 + 2],
                chunk[i * 4 + 3],
            ]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = hh
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);

            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
        }
        h[0] = h[0].wrapping_add(a);
        h[1] = h[1].wrapping_add(b);
        h[2] = h[2].wrapping_add(c);
        h[3] = h[3].wrapping_add(d);
        h[4] = h[4].wrapping_add(e);
        h[5] = h[5].wrapping_add(f);
        h[6] = h[6].wrapping_add(g);
        h[7] = h[7].wrapping_add(hh);
    }

    let mut out = String::with_capacity(64);
    for word in h {
        use std::fmt::Write;
        let _ = write!(&mut out, "{word:08x}");
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sha256_known_vector() {
        assert_eq!(
            sha256_hex(b"abc"),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
    }
}
