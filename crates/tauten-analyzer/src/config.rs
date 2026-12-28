//! Declarative `tauten.v2.toml` configuration for component budgets,
//! protocol checks, startup boundaries, persisted shapes, and module cycles.

use std::collections::BTreeMap;
use std::fs;
use std::io;
use std::path::Path;

use serde::{Deserialize, Serialize};

/// Top-level `tauten.v2.toml` configuration.
///
/// Every section is optional so zero-config `tauten-v2 audit`, `modules`, and
/// `effects` work immediately on any existing Rust workspace.
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
#[serde(default)]
pub struct V2Config {
    pub components: BTreeMap<String, ComponentConfig>,
    pub protocol: ProtocolConfig,
    pub startup: StartupConfig,
    pub persisted: PersistedConfig,
    pub modules: ModulesConfig,
}

/// A named architectural component matching crates or intra-crate module paths.
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
#[serde(default)]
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
    /// Other component names this component is permitted to depend on.
    pub allowed_deps: Vec<String>,
}

/// Configuration for Sovel MIR protocol checks (`#213`).
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(default)]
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
#[serde(default)]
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
}

impl Default for StartupConfig {
    fn default() -> Self {
        Self {
            enabled: false,
            strict_ambient: false,
            entry: Vec::new(),
            deny_test_mocks_in_prod: true,
        }
    }
}

/// Configuration for transitive persisted shape locks (`#140`).
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(default)]
pub struct PersistedConfig {
    /// Canonical ADT paths declared persisted (in addition to `#[tauten::persisted]`).
    pub types: Vec<String>,
    /// Relative path to the lockfile from the workspace root.
    pub lock_file: String,
}

impl Default for PersistedConfig {
    fn default() -> Self {
        Self {
            types: Vec::new(),
            lock_file: "tauten-persisted.lock".into(),
        }
    }
}

/// Configuration for intra-crate module cycles & boundary ratchets (`#193`).
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(default)]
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

impl V2Config {
    /// Load `tauten.v2.toml` from `path`.
    pub fn load_file(path: &Path) -> io::Result<Self> {
        let text = fs::read_to_string(path)?;
        toml::from_str(&text).map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))
    }

    /// Load `tauten.v2.toml` (or fallback `tauten.toml`) from `repo_root` if present,
    /// otherwise return defaults.
    pub fn load_or_default(repo_root: &Path) -> io::Result<Self> {
        for name in ["tauten.v2.toml", "tauten.toml"] {
            let candidate = repo_root.join(name);
            if candidate.is_file() {
                return Self::load_file(&candidate);
            }
        }
        Ok(Self::default())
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
