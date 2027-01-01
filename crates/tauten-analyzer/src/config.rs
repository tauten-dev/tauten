//! Declarative `tauten.v2.toml` configuration for component budgets,
//! protocol checks, startup boundaries, persisted shapes, and module cycles.

use std::collections::BTreeMap;
use std::fmt;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};

use serde::de::value::{MapAccessDeserializer, SeqAccessDeserializer};
use serde::de::{MapAccess, SeqAccess, Visitor};
use serde::{Deserialize, Deserializer, Serialize};
use tauten_analyzer_kernel::{RatchetVerdict, ratchet_check};

/// Top-level `tauten.v2.toml` configuration.
///
/// Every section is optional; an unknown key anywhere is an error, because it
/// would otherwise switch off the rule that the key was meant to configure.
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct V2Config {
    pub components: BTreeMap<String, ComponentConfig>,
    pub dependencies_policy: DependenciesPolicyConfig,
    pub proofs: ProofsConfig,
    pub effects: EffectsConfig,
    pub protocol: ProtocolConfig,
    pub startup: StartupConfig,
    pub persisted: PersistedConfig,
    pub modules: ModulesConfig,
    pub structure: StructureConfig,
    pub advise: AdviseConfig,
}

/// Workspace-wide third-party dependency policy (`[dependencies_policy]`, `#262`).
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct DependenciesPolicyConfig {
    /// Cargo package names forbidden anywhere in the resolved workspace
    /// dependency graph (direct or transitive, normal or build dependencies).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub deny: Vec<String>,
}

/// Configuration for `cargo tauten proofs extract` (`[proofs]`, `#263`).
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct ProofsConfig {
    /// Relative path to the proof kernel crate (e.g. `"crates/gripsack-kernel"`).
    #[serde(rename = "crate", default, skip_serializing_if = "Option::is_none")]
    pub crate_path: Option<String>,
    /// Relative path to the extracted Lean directory (e.g. `"proofs/Extracted"`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub extracted: Option<String>,
    /// Layout mode: `"module"` (per-module split via `split-lean`) or `"single"`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub split: Option<String>,
    /// Pass `-sequential` to Aeneas (default `true`, matching Gripsack/Writfold
    /// to avoid parallel mode CPU blowup while keeping byte-identical output).
    pub sequential: bool,
}

impl Default for ProofsConfig {
    fn default() -> Self {
        Self {
            crate_path: None,
            extracted: None,
            split: None,
            sequential: true,
        }
    }
}

/// Configuration for custom external-crate effect classification (`[effects.extern]`, `#256`).
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct EffectsConfig {
    /// Map of callee path pattern (e.g. `"rusqlite::**"`, `"rusqlite::types::**"`,
    /// `"rusqlite::Connection::open*"`) to allowed/classified effect rule.
    #[serde(rename = "extern", default, skip_serializing_if = "BTreeMap::is_empty")]
    pub extern_rules: BTreeMap<String, ExternEffectRule>,
}

/// One `[effects.extern]` entry: either a concise effect list (`["fs.read", "fs.write"]`)
/// or a detailed table (`{ effects = [...], ambient = true, suggest = "..." }`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(untagged)]
pub enum ExternEffectRule {
    Effects(Vec<String>),
    Detailed(ExternEffectDetail),
}

/// Written by hand because the derived form of an untagged enum does not say
/// which key it did not know.
impl<'de> Deserialize<'de> for ExternEffectRule {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        struct Form;
        impl<'de> Visitor<'de> for Form {
            type Value = ExternEffectRule;
            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("a list of effects or a table with `effects`")
            }
            fn visit_seq<A: SeqAccess<'de>>(self, seq: A) -> Result<Self::Value, A::Error> {
                Deserialize::deserialize(SeqAccessDeserializer::new(seq))
                    .map(ExternEffectRule::Effects)
            }
            fn visit_map<A: MapAccess<'de>>(self, map: A) -> Result<Self::Value, A::Error> {
                Deserialize::deserialize(MapAccessDeserializer::new(map))
                    .map(ExternEffectRule::Detailed)
            }
        }
        d.deserialize_any(Form)
    }
}

#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct ExternEffectDetail {
    pub effects: Vec<String>,
    pub ambient: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub suggest: Option<String>,
}

impl ExternEffectRule {
    pub fn effects(&self) -> &[String] {
        match self {
            Self::Effects(v) => v.as_slice(),
            Self::Detailed(d) => d.effects.as_slice(),
        }
    }

    pub fn is_ambient(&self) -> bool {
        match self {
            Self::Effects(_) => false,
            Self::Detailed(d) => d.ambient,
        }
    }

    pub fn suggest(&self) -> Option<&str> {
        match self {
            Self::Effects(_) => None,
            Self::Detailed(d) => d.suggest.as_deref(),
        }
    }
}

/// Configuration for `cargo tauten advise` audited acceptances (`#254`).
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct AdviseConfig {
    /// Audited deliberate exceptions keyed by advise target (e.g.
    /// `crate::TypeName` or `crate::module`), recording the rule ID and reason.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub accepted: BTreeMap<String, AcceptedAdviseEntry>,
}

/// One audited `[advise.accepted."<target>"]` entry (`#254`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AcceptedAdviseEntry {
    /// Advisory rule ID (e.g. `ADV-STAMPED`, `ADV-REFINED`, `ADV-POOL`, `ADV-PURE-LEAN`).
    pub rule: String,
    /// Required human-readable justification explaining why the suggestion is intentionally declined.
    pub reason: String,
}

/// A named architectural component matching crates or intra-crate module paths.
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct ComponentConfig {
    /// Patterns matching crate or module paths (`my_crate`, `my_crate::storage`,
    /// `my_crate::storage::*`, `my_crate::storage::**`). Hyphens are normalized
    /// to underscores automatically.
    #[serde(rename = "match")]
    pub patterns: Vec<String>,
    /// Allowed effect names: `fs.read`, `fs.write`, `net`, `clock`, `env`,
    /// `process`, `unsafe`, `ffi`, or `all`.
    pub effects: Vec<String>,
    /// Orthogonal escape hatch permitting `unsafe` inside this component.
    pub allow_unsafe: bool,
    /// Optional per-component override for `[startup].strict_ambient` (`#243`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub strict_ambient: Option<bool>,
    /// Optional list of other component names this component is permitted to
    /// depend on (`TAU-M002`).
    ///
    /// - `None` (omitted): this component does not opt into outgoing `TAU-M002`
    ///   boundary checks unless `modules.require_component_coverage = true`
    ///   with boundary checking active.
    /// - `Some(vec![])` (`allowed_deps = []`): strictly forbids all
    ///   cross-component dependencies from this component.
    /// - `Some(deps)`: permits only intra-component edges and edges targeting
    ///   the listed components.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub allowed_deps: Option<Vec<String>>,
    /// Optional closed allowlist of third-party Cargo package names this
    /// component is permitted to depend on (`TAU-M004`, `#262`).
    ///
    /// - `None` (omitted): third-party dependencies are unconstrained by this
    ///   component (global `[dependencies_policy].deny` still applies).
    /// - `Some(vec![])` (`external_deps = []`): forbids all third-party crates
    ///   in normal and build dependencies.
    /// - `Some(pkgs)`: permits only the listed third-party Cargo package names
    ///   (plus workspace crates, which are governed by `allowed_deps` / `TAU-M002`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub external_deps: Option<Vec<String>>,
}

/// Configuration for Sovel MIR protocol checks (`#213`).
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct ProtocolConfig {
    /// Additional canonical ADT paths requiring linear completion (`TAU-R006`).
    pub must_finish: Vec<String>,
    /// Additional canonical ADT paths forbidden across `.await` (`TAU-A008`).
    pub non_suspendable: Vec<String>,
    /// Flag silently dropped `JoinHandle` / `smol::Task` values (`TAU-A020`).
    pub deny_join_handle_drop: bool,
    /// Flag `extern "C"` exports whose MIR may unwind (`TAU-U003`).
    pub deny_extern_c_unwind: bool,
}

impl Default for ProtocolConfig {
    fn default() -> Self {
        Self {
            must_finish: Vec::new(),
            non_suspendable: Vec::new(),
            deny_join_handle_drop: true,
            deny_extern_c_unwind: true,
        }
    }
}

/// Configuration for narrow startup boundary and anti-forging (`#214`).
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct StartupConfig {
    /// Enforce that capability minting occurs only inside `#[tauten::startup]`
    /// or `entry` items (`TAU-S050`). Automatically enabled if any `entry` or
    /// `#[tauten::startup]` item is present.
    pub enabled: bool,
    /// Also flag raw ambient `std::fs` / `std::net` / `std::env` / `std::process`
    /// / `std::time::SystemTime::now` outside startup.
    pub strict_ambient: bool,
    /// Canonical item paths treated as startup entrypoints in addition to
    /// items annotated `#[tauten::startup]`.
    pub entry: Vec<String>,
    /// Ban mock/test capability constructors in non-test code (`TAU-S051`, A50).
    pub deny_test_mocks_in_prod: bool,
    /// Optional shrink-only ratchet file for ambient authority sites outside
    /// `#[tauten::startup]` (`TAU-S050`, `#243`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub ratchet_file: Option<String>,
}

impl Default for StartupConfig {
    fn default() -> Self {
        Self {
            enabled: false,
            strict_ambient: false,
            entry: Vec::new(),
            deny_test_mocks_in_prod: true,
            ratchet_file: None,
        }
    }
}

/// Configuration for transitive persisted shape locks (`#140`) and MIR
/// serialization boundary annotation enforcement (`TAU-P002`, `#244`).
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct PersistedConfig {
    /// Canonical ADT paths declared persisted (in addition to `#[tauten::persisted]`).
    pub types: Vec<String>,
    /// Relative path to the lockfile from the workspace root.
    pub lock_file: String,
    /// Opt-in `TAU-P002`: require local ADTs crossing serialization boundaries
    /// to be covered by a `#[tauten::persisted]` root or listed in `exempt_types`.
    pub require_boundary_annotations: bool,
    /// When `true`, emit `TAU-P002` as `Severity::Warning` instead of `Severity::Error`.
    pub warn_only: bool,
    /// Audited path globs (e.g. `strop_lsp::**`) exempted from `TAU-P002`.
    pub exempt_types: Vec<String>,
    /// Optional shrink-only ratchet file for unmarked serialization boundaries (`TAU-P002`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub ratchet_file: Option<String>,
}

impl Default for PersistedConfig {
    fn default() -> Self {
        Self {
            types: Vec::new(),
            lock_file: "tauten-persisted.lock".into(),
            require_boundary_annotations: false,
            warn_only: false,
            exempt_types: Vec::new(),
            ratchet_file: None,
        }
    }
}

/// Configuration for intra-crate module cycles & boundary ratchets (`#193`).
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct ModulesConfig {
    /// Heuristic warning threshold: crate non-test lines above which a large
    /// cycle emits `TAU-M001` warning (never an error).
    pub cycle_warn_lines: usize,
    /// Heuristic warning threshold: fraction of crate lines in one SCC (0.0..=1.0).
    pub cycle_warn_share: f64,
    /// When true and components are declared, flag any unclaimed non-test module (`TAU-M003`).
    pub require_component_coverage: bool,
    /// Optional shrink-only violation ratchet file (`TAU-M002`).
    pub ratchet_file: Option<String>,
}

impl Default for ModulesConfig {
    fn default() -> Self {
        Self {
            cycle_warn_lines: 10_000,
            cycle_warn_share: 0.50,
            require_component_coverage: false,
            ratchet_file: None,
        }
    }
}

/// Configuration for compiler-native HIR/MIR structural health & complexity checks (`#240`).
///
/// All numeric thresholds default to `None` and `deny_panics` defaults to `false`
/// so structural checks apply only where the configuration asks for them.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct StructureConfig {
    /// Emit `Severity::Warning` (`heuristic`) instead of `Severity::Error` (`compiler-mir`).
    pub warn_only: bool,
    /// `TAU-C001`: max Sonar cognitive complexity per production function/method.
    pub max_cognitive_complexity: Option<u32>,
    /// `TAU-C002`: max control-flow nesting depth per production function/method.
    pub max_nesting_depth: Option<u16>,
    /// `TAU-C003`: max non-test production SLOC per file.
    pub max_file_prod_sloc: Option<u32>,
    /// Auto-exempt files from `TAU-C003` when `total_cognitive <= declarative_file_max_cognitive`.
    pub declarative_file_max_cognitive: u32,
    /// `TAU-C004`: max fields on any production `struct` or `union`.
    pub max_struct_fields: Option<u32>,
    /// `TAU-C004`: max variants on any production `enum`.
    pub max_enum_variants: Option<u32>,
    /// `TAU-C004`: max split-invariant inherent methods across all `impl Type` blocks.
    pub max_inherent_methods: Option<u32>,
    /// `TAU-U004`: deny explicit panics / `.unwrap()` / `.expect()` in production code.
    pub deny_panics: bool,
    /// When `deny_panics = true`, allow `.expect()` / `.expect_err()`.
    pub allow_expect: bool,
    /// `TAU-U004`: deny `x[i]` and `x[a..b]` on every type, whether or not
    /// `deny_panics` is set. Allowed: a constant index that the compiler evaluates
    /// to one within the bounds of an array.
    pub deny_indexing: bool,
    /// File path patterns excluded from all structural health checks.
    pub exclude_files: Vec<String>,
    /// File path patterns exempted from `TAU-C003` (declarative data tables).
    pub declarative_files: Vec<String>,
    /// Canonical ADT path patterns exempted from `TAU-C004`.
    pub exempt_adts: Vec<String>,
    /// Optional shrink-only structural ratchet TOML file path (relative to repo root).
    pub ratchet_file: Option<String>,
    /// Inline shrink-only structural ratchet overrides in `tauten.toml`.
    pub ratchet: StructureRatchet,
}

impl Default for StructureConfig {
    fn default() -> Self {
        Self {
            warn_only: false,
            max_cognitive_complexity: None,
            max_nesting_depth: None,
            max_file_prod_sloc: None,
            declarative_file_max_cognitive: 10,
            max_struct_fields: None,
            max_enum_variants: None,
            max_inherent_methods: None,
            deny_panics: false,
            allow_expect: false,
            deny_indexing: false,
            exclude_files: Vec::new(),
            declarative_files: Vec::new(),
            exempt_adts: Vec::new(),
            ratchet_file: None,
            ratchet: StructureRatchet::default(),
        }
    }
}

/// Shrink-only structural health ratchet baseline (`#240`).
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct StructureRatchet {
    /// Per-function/method max allowed cognitive complexity (`TAU-C001`).
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub cognitive_complexity: BTreeMap<String, u32>,
    /// Per-function/method max allowed control-flow nesting depth (`TAU-C002`).
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub nesting_depth: BTreeMap<String, u16>,
    /// Per-file max allowed non-test production SLOC (`TAU-C003`).
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub file_prod_sloc: BTreeMap<String, u32>,
    /// Per-ADT surface caps (`TAU-C004`).
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub adts: BTreeMap<String, AdtRatchetEntry>,
    /// Per-function/method max allowed panic/unwrap sites (`TAU-U004`).
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub panics: BTreeMap<String, usize>,
}

/// Per-ADT shrink-only surface budget override (`TAU-C004`).
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct AdtRatchetEntry {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub fields: Option<u32>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub variants: Option<u32>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub inherent_methods: Option<u32>,
}

impl StructureRatchet {
    pub fn is_empty(&self) -> bool {
        self.cognitive_complexity.is_empty()
            && self.nesting_depth.is_empty()
            && self.file_prod_sloc.is_empty()
            && self.adts.is_empty()
            && self.panics.is_empty()
    }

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

    pub fn merge_from(&mut self, other: &Self) {
        for (k, &v) in &other.cognitive_complexity {
            self.cognitive_complexity.insert(k.clone(), v);
        }
        for (k, &v) in &other.nesting_depth {
            self.nesting_depth.insert(k.clone(), v);
        }
        for (k, &v) in &other.file_prod_sloc {
            self.file_prod_sloc.insert(k.clone(), v);
        }
        for (k, v) in &other.adts {
            let entry = self.adts.entry(k.clone()).or_default();
            if v.fields.is_some() {
                entry.fields = v.fields;
            }
            if v.variants.is_some() {
                entry.variants = v.variants;
            }
            if v.inherent_methods.is_some() {
                entry.inherent_methods = v.inherent_methods;
            }
        }
        for (k, &v) in &other.panics {
            self.panics.insert(k.clone(), v);
        }
    }

    /// Return any entries that grew or were newly added relative to `previous`
    /// using the Lean-proved `ratchet_check` kernel (`#252`).
    pub fn check_shrink_from(&self, previous: &Self) -> Vec<String> {
        let mut increases = Vec::new();
        increases.extend(crate::check_ratchet_map_shrink(
            "cognitive_complexity",
            &previous.cognitive_complexity,
            &self.cognitive_complexity,
        ));
        increases.extend(crate::check_ratchet_map_shrink(
            "nesting_depth",
            &previous.nesting_depth,
            &self.nesting_depth,
        ));
        increases.extend(crate::check_ratchet_map_shrink(
            "file_prod_sloc",
            &previous.file_prod_sloc,
            &self.file_prod_sloc,
        ));
        for (adt, new_entry) in &self.adts {
            let prev_entry = previous.adts.get(adt);
            for (field_name, new_opt, prev_opt) in [
                (
                    "fields",
                    new_entry.fields,
                    prev_entry.and_then(|e| e.fields),
                ),
                (
                    "variants",
                    new_entry.variants,
                    prev_entry.and_then(|e| e.variants),
                ),
                (
                    "inherent_methods",
                    new_entry.inherent_methods,
                    prev_entry.and_then(|e| e.inherent_methods),
                ),
            ] {
                if let Some(new_val) = new_opt {
                    match ratchet_check(new_val, 0, prev_opt) {
                        RatchetVerdict::ExceededLimit => {
                            increases
                                .push(format!("adts.{adt}.{field_name}: new entry ({new_val})"));
                        }
                        RatchetVerdict::Regressed => {
                            let rec = prev_opt.unwrap_or(0);
                            increases.push(format!(
                                "adts.{adt}.{field_name}: grew from {rec} to {new_val}"
                            ));
                        }
                        RatchetVerdict::Clean
                        | RatchetVerdict::Ratcheted
                        | RatchetVerdict::StaleBaseline => {}
                    }
                }
            }
        }
        increases.extend(crate::check_ratchet_map_shrink(
            "panics",
            &previous.panics,
            &self.panics,
        ));
        increases
    }
}

impl V2Config {
    /// Load `tauten.v2.toml` from `path`.
    ///
    /// A file without a single setting is an error: it is one that was never
    /// written, or was emptied, and would check next to nothing.
    pub fn load_file(path: &Path) -> io::Result<Self> {
        fn sets_something(table: &toml::Table) -> bool {
            table.values().any(|value| match value {
                toml::Value::Table(table) => sets_something(table),
                _ => true,
            })
        }
        let invalid = |e| io::Error::new(io::ErrorKind::InvalidData, e);
        let text = fs::read_to_string(path)?;
        let config = toml::from_str(&text).map_err(invalid)?;
        if !sets_something(&toml::from_str(&text).map_err(invalid)?) {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "it sets nothing; to use the default policy, remove the file and pass `--no-config`",
            ));
        }
        Ok(config)
    }

    /// The configuration file of a workspace: `tauten.v2.toml`, or else `tauten.toml`.
    pub fn find(workspace_root: &Path) -> Option<PathBuf> {
        ["tauten.v2.toml", "tauten.toml"]
            .map(|name| workspace_root.join(name))
            .into_iter()
            .find(|path| path.is_file())
    }

    /// Resolve which declared component owns `module_path`, picking the most
    /// specific pattern match (longest static prefix; exact > `*` > `**`).
    pub fn match_component(&self, module_path: &str) -> Option<&str> {
        let norm_path = normalize_path(module_path);
        let mut best: Option<(&str, usize, u8)> = None;
        for (name, comp) in &self.components {
            for raw_pat in &comp.patterns {
                if let Some((prefix_len, rank)) = match_specificity(&norm_path, raw_pat) {
                    let better = match best {
                        None => true,
                        Some((_, bp, br)) => (prefix_len, rank) > (bp, br),
                    };
                    if better {
                        best = Some((name.as_str(), prefix_len, rank));
                    }
                }
            }
        }
        best.map(|(n, _, _)| n)
    }
}

/// Normalize crate hyphen names to underscores in path segments.
pub fn normalize_path(path: &str) -> String {
    let mut parts = path.split("::");
    match parts.next() {
        Some(first) => {
            let mut out = first.replace('-', "_");
            for p in parts {
                out.push_str("::");
                out.push_str(p);
            }
            out
        }
        None => String::new(),
    }
}

/// Returns `Some((static_prefix_segments, specificity_rank))` if `norm_path`
/// matches `pattern`.
/// - Exact crate or module (`foo` or `foo::bar`) matches itself AND descendants
///   of a single crate (`foo` matches `foo` and `foo::a::b`), with rank 3 for
///   exact equality, rank 2 for `::*`, rank 1 for `::**` or crate prefix.
pub fn match_specificity(norm_path: &str, raw_pattern: &str) -> Option<(usize, u8)> {
    let pat = normalize_path(raw_pattern.trim());
    if pat.is_empty() {
        return None;
    }
    if let Some(prefix) = pat.strip_suffix("::**") {
        if norm_path == prefix || norm_path.starts_with(&format!("{prefix}::")) {
            let segs = prefix.split("::").count();
            return Some((segs, 1));
        }
        return None;
    }
    if let Some(prefix) = pat.strip_suffix("::*") {
        if let Some(rest) = norm_path.strip_prefix(&format!("{prefix}::"))
            && !rest.contains("::")
        {
            let segs = prefix.split("::").count();
            return Some((segs, 2));
        }
        return None;
    }
    if norm_path == pat {
        let segs = pat.split("::").count();
        return Some((segs, 3));
    }
    // Plain crate/module pattern also covers submodules unless wildcarded.
    if norm_path.starts_with(&format!("{pat}::")) {
        let segs = pat.split("::").count();
        return Some((segs, 1));
    }
    None
}

/// Match a canonical callee path against an `[effects.extern]` pattern (`#256`),
/// supporting exact matches, `::*`, `::**`, crate prefixes, and trailing `*`
/// prefix globs on the final segment (e.g. `"rusqlite::Connection::open*"`).
///
/// Returns `Some((static_prefix_segments, specificity_rank))` so more specific
/// carve-outs (e.g. `"rusqlite::types::**" = []`) override broader crate globs.
pub fn match_callee_pattern(callee: &str, raw_pattern: &str) -> Option<(usize, u8)> {
    let norm_callee = normalize_path(callee.trim());
    let pat = normalize_path(raw_pattern.trim());
    if pat.is_empty() {
        return None;
    }
    if let Some(m) = match_specificity(&norm_callee, &pat) {
        return Some(m);
    }
    // Support trailing `*` on the final path segment (e.g. `foo::Bar::open*`).
    if let Some(prefix) = pat.strip_suffix('*')
        && !prefix.ends_with("::")
        && !prefix.is_empty()
        && let Some(rest) = norm_callee.strip_prefix(prefix)
        && !rest.contains("::")
    {
        let segs = prefix.split("::").count();
        return Some((segs, 2));
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pattern_specificity_prefers_more_specific_module() {
        let cfg: V2Config = toml::from_str(
            r#"
            [components.domain]
            match = ["writfold-kb"]
            effects = []

            [components.storage]
            match = ["writfold-kb::storage::**"]
            effects = ["fs.read", "fs.write"]
            "#,
        )
        .expect("parse");

        assert_eq!(cfg.match_component("writfold_kb"), Some("domain"));
        assert_eq!(cfg.match_component("writfold_kb::parse"), Some("domain"));
        assert_eq!(cfg.match_component("writfold_kb::storage"), Some("storage"));
        assert_eq!(
            cfg.match_component("writfold_kb::storage::wal"),
            Some("storage")
        );
        assert_eq!(cfg.match_component("other_crate"), None);
    }
}
