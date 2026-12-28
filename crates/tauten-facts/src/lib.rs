//! Serializable per-crate Fact Graph emitted by `tauten-driver` (`rustc_driver`).
//!
//! This crate has **no** dependency on `rustc_private`: downstream analyzers,
//! Lean-extracted kernels, CLI tools, and tests can read and query `.facts.json`
//! files on stable Rust.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io;
use std::path::{Path, PathBuf};

use serde::{Deserialize, Serialize};

/// Current schema version of `.facts.json`.
pub const FORMAT_VERSION: u32 = 1;

/// Complete compiler-resolved facts extracted from a single crate compilation unit.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CrateFacts {
    /// Schema version (`FORMAT_VERSION`).
    pub format_version: u32,
    /// Rust crate name (e.g. `gripsack_core`).
    pub crate_name: String,
    /// Compilation unit discriminator (`lib`, `bin:<name>`, `test`, etc.).
    pub unit_kind: String,
    /// Compiler version string that produced these facts.
    pub rustc_version: String,
    /// Extracted functions, methods, closures, coroutines, consts, and statics.
    pub items: Vec<ItemFacts>,
    /// Extracted local ADTs (`struct`, `enum`, `union`) with resolved field types.
    pub adts: Vec<AdtFacts>,
}

/// Source location for a fact.
#[derive(Debug, Clone, Default, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct SourceSpan {
    /// File path as reported by rustc `SourceMap`.
    pub file: String,
    /// 1-based start line.
    pub line: u32,
    /// 1-based start column.
    pub col: u32,
    /// 1-based end line.
    pub end_line: u32,
    /// 1-based end column.
    pub end_col: u32,
}

/// A compiler-resolved Rust type, retaining every canonical ADT/trait/closure
/// `DefPath` appearing anywhere inside it (with type aliases already expanded).
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct TypeRef {
    /// Human-readable rendered type.
    pub display: String,
    /// Sorted, deduplicated canonical `DefPath`s of all ADTs, traits, closures,
    /// and coroutines referenced anywhere inside this type.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub adt_paths: Vec<String>,
    /// True if a raw pointer appears in this type.
    #[serde(default, skip_serializing_if = "is_false")]
    pub is_raw_ptr: bool,
    /// True if a function pointer appears in this type.
    #[serde(default, skip_serializing_if = "is_false")]
    pub is_fn_ptr: bool,
    /// True if a `dyn Trait` object appears in this type.
    #[serde(default, skip_serializing_if = "is_false")]
    pub is_dyn_trait: bool,
}

fn is_false(b: &bool) -> bool {
    !*b
}

/// Kind of MIR body owner.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum ItemKind {
    Fn,
    Method,
    Closure,
    Coroutine,
    Const,
    Static,
}

/// Resolved function/closure signature types.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct SignatureFacts {
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub param_types: Vec<TypeRef>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub return_type: Option<TypeRef>,
}

/// Facts extracted from one MIR body.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ItemFacts {
    /// Canonical compiler-resolved path (`<crate>::...`).
    pub def_path: String,
    /// Enclosing module path (`<crate>::mod_a::mod_b`).
    pub module_path: String,
    pub kind: ItemKind,
    pub span: SourceSpan,
    /// True if this item (or an ancestor) is marked `#[test]`.
    #[serde(default, skip_serializing_if = "is_false")]
    pub is_test: bool,
    /// True if declared `unsafe fn`.
    #[serde(default, skip_serializing_if = "is_false")]
    pub is_unsafe_fn: bool,
    /// Function ABI (`"Rust"`, `"C"`, `"C-unwind"`, etc.).
    pub abi: String,
    /// True if exported with `#[no_mangle]`, `#[export_name]`, or non-Rust ABI.
    #[serde(default, skip_serializing_if = "is_false")]
    pub is_exported_extern: bool,
    /// True if MIR contains any terminator that may unwind (e.g. panic/assert/unwinding call).
    #[serde(default, skip_serializing_if = "is_false")]
    pub may_unwind: bool,
    /// Recognized attributes on this item (e.g. `tauten::startup`, `tauten::pure`, `must_finish`).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub attrs: Vec<String>,
    pub signature: SignatureFacts,
    /// Resolved call edges from MIR `TerminatorKind::Call`.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub calls: Vec<CallEdge>,
    /// Upvars captured by this closure or coroutine (`TyKind::Closure` / `Coroutine`).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub captures: Vec<CaptureFact>,
    /// Unsize coercions to `dyn Trait` inside this body.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub dyn_coercions: Vec<DynCoercionFact>,
    /// Unsafe operations inside this body.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub unsafe_sites: Vec<UnsafeSite>,
    /// MIR `TerminatorKind::Drop` sites.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub drops: Vec<DropFact>,
    /// Types held live across `.await` yield points (for coroutines).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub await_live_types: Vec<AwaitLiveFact>,
}

/// Kind of MIR call target.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum CallKind {
    Direct,
    TraitMethod,
    ClosureCall,
    FnPtr,
    Foreign,
    Intrinsic,
}

/// One resolved call edge in MIR.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CallEdge {
    /// Canonical resolved `DefPath` of the callee (or `<fn-ptr>` for indirect fn pointers).
    pub callee: String,
    /// Defining crate of the callee (e.g. `std`, `core`, `tokio`, or workspace crate name).
    pub callee_crate: String,
    pub kind: CallKind,
    /// True when this call dispatches dynamically through a `dyn Trait` object
    /// (as opposed to statically monomorphized generic `T: Trait` calls).
    #[serde(default, skip_serializing_if = "is_false")]
    pub is_dyn_dispatch: bool,
    #[serde(default, skip_serializing_if = "is_false")]
    pub is_unsafe: bool,
    pub span: SourceSpan,
}

/// How an upvar is captured by a closure or coroutine.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum CaptureKind {
    ByValue,
    SharedRef,
    MutRef,
}

/// One variable captured by a closure or coroutine (`Sovel A55 / A68`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CaptureFact {
    /// Enclosing body that constructs this closure/coroutine.
    pub parent_def_path: String,
    /// Resolved upvar type (with type aliases expanded).
    pub ty: TypeRef,
    pub capture_kind: CaptureKind,
    pub span: SourceSpan,
}

/// One unsizing coercion to `dyn Trait` (`PointerCoercion::Unsize`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DynCoercionFact {
    /// Concrete type being coerced (may be a closure or capability-holding struct).
    pub source_ty: TypeRef,
    /// Canonical `DefPath` of the target principal trait.
    pub target_trait: String,
    pub span: SourceSpan,
}

/// Kind of unsafe operation observed in MIR.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum UnsafeKind {
    UnsafeBlock,
    UnsafeCall,
    RawPtrDeref,
    UnionAccess,
    StaticMut,
    ExternCall,
    InlineAsm,
}

/// One unsafe site inside a MIR body (`Sovel A43`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct UnsafeSite {
    pub kind: UnsafeKind,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub detail: Option<String>,
    pub span: SourceSpan,
}

/// One MIR `TerminatorKind::Drop` site (`Sovel A17 / A18 / A20`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DropFact {
    pub ty: TypeRef,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub local_name: Option<String>,
    /// True if this drop only executes on a cleanup/unwind path.
    #[serde(default, skip_serializing_if = "is_false")]
    pub is_unwind: bool,
    pub span: SourceSpan,
}

/// One type stored live across a coroutine `.await` yield (`Sovel A08`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AwaitLiveFact {
    pub ty: TypeRef,
    pub span: SourceSpan,
}

/// Kind of ADT.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum AdtKind {
    Struct,
    Enum,
    Union,
}

/// One local ADT (`struct`, `enum`, `union`) with resolved field types.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AdtFacts {
    pub def_path: String,
    pub module_path: String,
    pub kind: AdtKind,
    pub span: SourceSpan,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub attrs: Vec<String>,
    pub variants: Vec<VariantFacts>,
}

/// One variant of an ADT (structs/unions have a single variant).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct VariantFacts {
    pub name: String,
    pub fields: Vec<FieldFacts>,
}

/// One field of an ADT variant.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FieldFacts {
    pub name: String,
    pub ty: TypeRef,
}

/// Summary statistics across one or more extracted crates.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct WorkspaceSummary {
    pub crates: usize,
    pub items: usize,
    pub adts: usize,
    pub calls: usize,
    pub captures: usize,
    pub dyn_coercions: usize,
    pub unsafe_sites: usize,
    pub drops: usize,
    pub await_live_types: usize,
    pub crate_names: Vec<String>,
}

impl CrateFacts {
    /// Atomically write this fact file as JSON (`<dir>/<crate>-<unit>.facts.json`).
    pub fn write_to_dir(&self, dir: &Path) -> io::Result<PathBuf> {
        fs::create_dir_all(dir)?;
        let safe_unit = self.unit_kind.replace([':', '/', '\\', ' '], "_");
        let file_name = format!("{}-{safe_unit}.facts.json", self.crate_name);
        let final_path = dir.join(&file_name);
        let tmp_path = dir.join(format!(".{file_name}.{}.tmp", std::process::id()));
        let json = serde_json::to_vec_pretty(self)
            .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))?;
        fs::write(&tmp_path, json)?;
        fs::rename(&tmp_path, &final_path)?;
        Ok(final_path)
    }

    /// Read one `.facts.json` file.
    pub fn read_file(path: &Path) -> io::Result<Self> {
        let bytes = fs::read(path)?;
        let facts: Self = serde_json::from_slice(&bytes)
            .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))?;
        if facts.format_version != FORMAT_VERSION {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!(
                    "{}: unsupported format_version {} (expected {FORMAT_VERSION})",
                    path.display(),
                    facts.format_version
                ),
            ));
        }
        Ok(facts)
    }
}

/// Load every `*.facts.json` file in `dir`, sorted by path.
pub fn load_dir(dir: &Path) -> io::Result<Vec<CrateFacts>> {
    if !dir.exists() {
        return Ok(Vec::new());
    }
    let mut paths: Vec<PathBuf> = fs::read_dir(dir)?
        .filter_map(|e| e.ok().map(|e| e.path()))
        .filter(|p| {
            p.file_name()
                .and_then(|n| n.to_str())
                .is_some_and(|n| n.ends_with(".facts.json"))
        })
        .collect();
    paths.sort();
    let mut out = Vec::with_capacity(paths.len());
    for p in paths {
        out.push(CrateFacts::read_file(&p)?);
    }
    Ok(out)
}

/// Aggregate summary statistics across extracted crates.
pub fn summarize(crates: &[CrateFacts]) -> WorkspaceSummary {
    let mut s = WorkspaceSummary {
        crates: crates.len(),
        ..WorkspaceSummary::default()
    };
    let mut names = BTreeSet::new();
    for c in crates {
        names.insert(c.crate_name.clone());
        s.items += c.items.len();
        s.adts += c.adts.len();
        for item in &c.items {
            s.calls += item.calls.len();
            s.captures += item.captures.len();
            s.dyn_coercions += item.dyn_coercions.len();
            s.unsafe_sites += item.unsafe_sites.len();
            s.drops += item.drops.len();
            s.await_live_types += item.await_live_types.len();
        }
    }
    s.crate_names = names.into_iter().collect();
    s
}

/// Build an index mapping canonical ADT `DefPath` -> transitive set of reachable ADT `DefPath`s.
/// Useful for M2 capability-holder propagation and transitive `tauten-persisted.lock` (#140).
pub fn transitive_adt_graph(crates: &[CrateFacts]) -> BTreeMap<String, BTreeSet<String>> {
    let mut direct: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for c in crates {
        for adt in &c.adts {
            let entry = direct.entry(adt.def_path.clone()).or_default();
            for v in &adt.variants {
                for f in &v.fields {
                    for p in &f.ty.adt_paths {
                        entry.insert(p.clone());
                    }
                }
            }
        }
    }
    let mut closure: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for root in direct.keys() {
        let mut visited = BTreeSet::new();
        let mut stack: Vec<String> = direct.get(root).into_iter().flatten().cloned().collect();
        while let Some(cur) = stack.pop() {
            if visited.insert(cur.clone())
                && let Some(nexts) = direct.get(&cur)
            {
                for n in nexts {
                    if !visited.contains(n) {
                        stack.push(n.clone());
                    }
                }
            }
        }
        closure.insert(root.clone(), visited);
    }
    closure
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn roundtrip_and_summary() {
        let dir = std::env::temp_dir().join(format!("tauten-facts-test-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        let sample = CrateFacts {
            format_version: FORMAT_VERSION,
            crate_name: "demo".into(),
            unit_kind: "lib".into(),
            rustc_version: "rustc 1.100.0-nightly".into(),
            items: vec![ItemFacts {
                def_path: "demo::run".into(),
                module_path: "demo".into(),
                kind: ItemKind::Fn,
                span: SourceSpan {
                    file: "src/lib.rs".into(),
                    line: 1,
                    col: 1,
                    end_line: 3,
                    end_col: 2,
                },
                is_test: false,
                is_unsafe_fn: false,
                abi: "Rust".into(),
                is_exported_extern: false,
                may_unwind: false,
                attrs: vec![],
                signature: SignatureFacts::default(),
                calls: vec![CallEdge {
                    callee: "std::fs::write".into(),
                    callee_crate: "std".into(),
                    kind: CallKind::Direct,
                    is_dyn_dispatch: false,
                    is_unsafe: false,
                    span: SourceSpan::default(),
                }],
                captures: vec![],
                dyn_coercions: vec![],
                unsafe_sites: vec![],
                drops: vec![],
                await_live_types: vec![],
            }],
            adts: vec![
                AdtFacts {
                    def_path: "demo::Outer".into(),
                    module_path: "demo".into(),
                    kind: AdtKind::Struct,
                    span: SourceSpan::default(),
                    attrs: vec!["tauten::persisted".into()],
                    variants: vec![VariantFacts {
                        name: "Outer".into(),
                        fields: vec![FieldFacts {
                            name: "inner".into(),
                            ty: TypeRef {
                                display: "Inner".into(),
                                adt_paths: vec!["demo::Inner".into()],
                                ..TypeRef::default()
                            },
                        }],
                    }],
                },
                AdtFacts {
                    def_path: "demo::Inner".into(),
                    module_path: "demo".into(),
                    kind: AdtKind::Struct,
                    span: SourceSpan::default(),
                    attrs: vec![],
                    variants: vec![VariantFacts {
                        name: "Inner".into(),
                        fields: vec![FieldFacts {
                            name: "dir".into(),
                            ty: TypeRef {
                                display: "tauten::WriteDir".into(),
                                adt_paths: vec!["tauten::WriteDir".into()],
                                ..TypeRef::default()
                            },
                        }],
                    }],
                },
            ],
        };
        let path = sample.write_to_dir(&dir).expect("write");
        let loaded = CrateFacts::read_file(&path).expect("read");
        assert_eq!(sample, loaded);
        let all = load_dir(&dir).expect("load_dir");
        let sum = summarize(&all);
        assert_eq!(sum.crates, 1);
        assert_eq!(sum.items, 1);
        assert_eq!(sum.calls, 1);
        let graph = transitive_adt_graph(&all);
        assert!(graph["demo::Outer"].contains("tauten::WriteDir"));
        let _ = fs::remove_dir_all(&dir);
    }
}
