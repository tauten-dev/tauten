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

mod identity;
pub use identity::{CrateId, DefKey, DefRef, DefRefKind, Reference, Target};

/// Current schema version of `.facts.json`.
///
/// 4: definitions and references carry a structural [`DefKey`]; printed paths
/// are for messages and the effect catalog only.
pub const FORMAT_VERSION: u32 = 4;

/// Subdirectory of the facts directory with one file per *compilation* of a
/// crate (see [`load_dir`]).
const VARIANTS_DIR: &str = "variants";

/// File of the facts directory that lists the units of the last run (see [`write_run`]).
const RUN_FILE: &str = "run.json";

/// Complete compiler-resolved facts extracted from a single crate compilation unit.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CrateFacts {
    /// Schema version (`FORMAT_VERSION`).
    pub format_version: u32,
    /// Rust crate name (e.g. `gripsack_core`).
    pub crate_name: String,
    /// The compiler's stable id of this compilation of the crate: the crate half
    /// of every [`DefKey`] defined here.
    pub crate_id: CrateId,
    /// Name of Cargo's output for this compilation without prefix and extension
    /// (`store-44a5de4a755940f7`): says whether a later run still contains it.
    pub artifact: String,
    /// Absolute path of the crate's root source file.
    pub root: String,
    /// Root source file of every other crate this one was compiled against, if
    /// the compiler recorded one.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub extern_roots: BTreeMap<CrateId, String>,
    /// True when another compilation of the same unit is the one reported on and
    /// this one was loaded only because analysed code links against it.
    #[serde(skip)]
    pub is_variant: bool,
    /// Compilation unit discriminator (`lib`, `bin:<name>`, `test`, etc.).
    pub unit_kind: String,
    /// Compiler version string that produced these facts.
    pub rustc_version: String,
    /// Extracted functions, methods, closures, coroutines, consts, and statics.
    pub items: Vec<ItemFacts>,
    /// Extracted local ADTs (`struct`, `enum`, `union`) with resolved field types.
    pub adts: Vec<AdtFacts>,
    /// Per-file source & structural health facts (`#240`).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub files: Vec<FileFacts>,
}

/// Compiler-extracted HIR structural complexity metrics for a function or method body (`#240`).
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct BodyMetrics {
    /// Non-blank, non-comment production source lines of code in the body.
    pub sloc: u32,
    /// Sonar-style cognitive complexity (with inline closure rollup at `parent_nesting + 1`).
    pub cognitive_complexity: u32,
    /// Cyclomatic complexity (`1 +` decision points).
    pub cyclomatic_complexity: u32,
    /// Maximum control-flow nesting depth (with inline closure rollup at `parent_nesting + 1`).
    pub max_nesting: u16,
}

/// Per-file production vs test SLOC and complexity summary (`#240`).
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct FileFacts {
    pub file: String,
    pub total_lines: u32,
    pub prod_sloc: u32,
    pub test_sloc: u32,
    pub prod_items: u32,
    pub total_cognitive: u32,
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

/// A compiler-resolved Rust type, retaining every ADT, trait and closure
/// appearing anywhere inside it (with type aliases already expanded).
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct TypeRef {
    /// Human-readable rendered type.
    pub display: String,
    /// Every ADT, trait, closure and coroutine referenced anywhere inside this
    /// type, deduplicated and sorted by printed path.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub defs: Vec<DefRef>,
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
    /// Structural identity: what references are joined on.
    pub def_key: DefKey,
    /// Canonical compiler-resolved path (`<crate>::...`), for messages,
    /// configuration patterns and lock files.
    pub def_path: String,
    /// Enclosing module path (`<crate>::mod_a::mod_b`).
    pub module_path: String,
    pub kind: ItemKind,
    pub span: SourceSpan,
    /// True if this item (or an ancestor) is marked `#[test]`.
    #[serde(default, skip_serializing_if = "is_false")]
    pub is_test: bool,
    /// True if generated by a derive or macro expansion (excluded from structural budgets).
    #[serde(default, skip_serializing_if = "is_false")]
    pub is_macro_generated: bool,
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
    /// For inherent methods (`impl Type { fn ... }`), canonical `DefPath` of the inherent `Self` ADT.
    /// `None` for trait impl methods and free functions (`#240`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub inherent_self_adt: Option<String>,
    /// Compiler-extracted HIR complexity metrics (`Some` on non-macro `Fn`/`Method`, `#240`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub body_metrics: Option<BodyMetrics>,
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
    /// Serialization/deserialization boundaries observed at MIR call sites (`#244`).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub serde_boundaries: Vec<SerdeBoundaryFact>,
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
    /// Printed path of the callee as seen from the caller (or `<fn-ptr>` for
    /// indirect calls). Read by the effect catalog and messages; never joined on.
    pub callee: String,
    /// Structural identity of the callee. `None` for fn-pointer calls and for the
    /// synthetic markers the driver adds (`rustix::fs::CWD`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub callee_key: Option<DefKey>,
    /// Path of the callee rooted at its defining crate, if `callee` is rooted at
    /// another crate that re-exports it. Also read by the effect catalog, which
    /// names external functions by their own crate.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub defining_path: Option<String>,
    /// True if the callee is defined with a body, so that its crate's facts must
    /// contain it. False for constructors, foreign functions, compiler
    /// intrinsics and trait methods without a default.
    #[serde(default, skip_serializing_if = "is_false")]
    pub callee_has_body: bool,
    /// For a method declared in a trait, the identity of that trait.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub trait_key: Option<DefKey>,
    /// Defining crate of the callee (e.g. `std`, `core`, `tokio`, or workspace crate name).
    pub callee_crate: String,
    pub kind: CallKind,
    /// True when this call dispatches dynamically through a `dyn Trait` object
    /// (as opposed to statically monomorphized generic `T: Trait` calls).
    #[serde(default, skip_serializing_if = "is_false")]
    pub is_dyn_dispatch: bool,
    #[serde(default, skip_serializing_if = "is_false")]
    pub is_unsafe: bool,
    /// True when this call originated inside a macro expansion (excluding direct
    /// user-written `panic!`/`unreachable!`/`todo!`/`unimplemented!`, `#240`).
    #[serde(default, skip_serializing_if = "is_false")]
    pub from_macro_expansion: bool,
    pub span: SourceSpan,
}

impl CallEdge {
    /// Every path by which the effect catalog may know the callee.
    pub fn catalog_paths(&self) -> impl Iterator<Item = &str> {
        std::iter::once(self.callee.as_str()).chain(self.defining_path.as_deref())
    }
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
    pub parent_key: DefKey,
    /// Printed path of that body.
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
    /// The target principal trait.
    pub target_trait: DefRef,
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

/// Direction of a serialization boundary observed at a MIR call site (`#244`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum SerdeDirection {
    Serialize,
    Deserialize,
}

/// One compiler-resolved serialization/deserialization boundary call (`#244`).
///
/// Extracted from instantiated `TyCtxt` trait predicates on call targets
/// (`serde::{Serialize, Deserialize, DeserializeOwned}`, `bincode::{Encode, Decode}`,
/// `rkyv::{Serialize, Deserialize, Archive}`, `prost::Message`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SerdeBoundaryFact {
    pub callee: String,
    pub direction: SerdeDirection,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub defs: Vec<DefRef>,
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
    /// Structural identity: what references are joined on.
    pub def_key: DefKey,
    /// Canonical path at the definition, for messages, configuration and locks.
    pub def_path: String,
    pub module_path: String,
    pub kind: AdtKind,
    pub span: SourceSpan,
    #[serde(default, skip_serializing_if = "is_false")]
    pub is_test: bool,
    #[serde(default, skip_serializing_if = "is_false")]
    pub is_macro_generated: bool,
    /// True if this ADT has an explicit `impl Drop` (`tcx.adt_def(did).has_dtor(tcx)`, `#246`).
    #[serde(default, skip_serializing_if = "is_false")]
    pub has_drop_impl: bool,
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
    pub files: usize,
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
    /// Atomically write this fact file as JSON (`<dir>/<crate>-<unit>.facts.json`),
    /// and a copy under `<dir>/variants/` named by [`CrateId`].
    ///
    /// Cargo may compile one member several times in one run (for the target, and
    /// for the host as a dependency of a proc macro). Each compilation has its own
    /// `CrateId`, and dependents refer to exactly one of them, so the copies must
    /// not overwrite each other.
    pub fn write_to_dir(&self, dir: &Path) -> io::Result<PathBuf> {
        let safe_unit = self.unit_kind.replace([':', '/', '\\', ' '], "_");
        let mut stem = format!("{}-{safe_unit}", self.crate_name);
        if self.unit_kind == "test" {
            // Two packages may each have a `tests/it.rs`, and a library and a binary
            // of one name each have unit tests: all of them are `it-test`.
            stem = format!("{stem}-{:016x}", identity::fnv1a(&self.root));
        }
        let json = serde_json::to_vec_pretty(self)
            .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))?;
        let variant = replace_atomic(
            &dir.join(VARIANTS_DIR),
            &format!("{stem}-{}.facts.json", self.crate_id),
            |tmp| fs::write(tmp, &json),
        )?;
        // Files are only ever replaced, never written in place, so both names can
        // share one copy on disk.
        replace_atomic(dir, &format!("{stem}.facts.json"), |tmp| {
            fs::hard_link(&variant, tmp).or_else(|_| fs::write(tmp, &json))
        })
    }

    /// Read one `.facts.json` file.
    pub fn read_file(path: &Path) -> io::Result<Self> {
        #[derive(Deserialize)]
        struct Version {
            format_version: u32,
        }
        let invalid = |e: serde_json::Error| {
            io::Error::new(
                io::ErrorKind::InvalidData,
                format!("{}: {e}", path.display()),
            )
        };
        let bytes = fs::read(path)?;
        // The version decides whether the rest can be read at all, so look at it first.
        let found = serde_json::from_slice::<Version>(&bytes)
            .map_err(invalid)?
            .format_version;
        if found != FORMAT_VERSION {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!(
                    "{}: unsupported format_version {found} (expected {FORMAT_VERSION}); these \
                     facts were written by another tauten version: delete the tauten target \
                     directory and extract again",
                    path.display(),
                ),
            ));
        }
        serde_json::from_slice(&bytes).map_err(invalid)
    }
}

/// Create `dir/file_name` through a temporary file that `create` makes.
fn replace_atomic(
    dir: &Path,
    file_name: &str,
    create: impl FnOnce(&Path) -> io::Result<()>,
) -> io::Result<PathBuf> {
    fs::create_dir_all(dir)?;
    let final_path = dir.join(file_name);
    let tmp_path = dir.join(format!(".{file_name}.{}.tmp", std::process::id()));
    create(&tmp_path)?;
    fs::rename(&tmp_path, &final_path)?;
    // Renaming one hard link onto another of the same file does nothing and
    // leaves the source name behind.
    let _ = fs::remove_file(&tmp_path);
    Ok(final_path)
}

/// `*.facts.json` files directly inside `dir`, sorted.
fn fact_files(dir: &Path) -> io::Result<Vec<PathBuf>> {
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
    Ok(paths)
}

/// Record which compilations the last run consists of, by the files Cargo
/// reported for them. Cargo neither recompiles a fresh unit nor removes the facts
/// of a unit that is gone, so the facts alone cannot say which of them are current.
pub fn write_run(dir: &Path, outputs: impl IntoIterator<Item = PathBuf>) -> io::Result<()> {
    let mut artifacts = BTreeSet::new();
    for path in outputs {
        let Some(name) = path.file_name().and_then(|n| n.to_str()) else {
            continue;
        };
        let name = name.split('.').next().unwrap_or(name);
        // Every library output but a Windows DLL has the prefix `lib`; a crate may
        // also be called `lib…`. The hash in the name keeps the two readings apart.
        artifacts.extend([name, name.strip_prefix("lib").unwrap_or(name)].map(str::to_owned));
    }
    let json = serde_json::to_vec(&artifacts)
        .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e))?;
    replace_atomic(dir, RUN_FILE, |tmp| fs::write(tmp, &json)).map(|_| ())
}

/// The compilations of the last run, or `None` if [`write_run`] never ran here.
fn read_run(dir: &Path) -> io::Result<Option<BTreeSet<String>>> {
    let path = dir.join(RUN_FILE);
    match fs::read(&path) {
        Ok(bytes) => serde_json::from_slice(&bytes).map(Some).map_err(|e| {
            io::Error::new(
                io::ErrorKind::InvalidData,
                format!("{}: {e}", path.display()),
            )
        }),
        Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(e),
    }
}

/// Load the facts in `dir`: one compilation of every unit of the last run, sorted
/// by path, followed by every other compilation that loaded code refers to
/// ([`CrateFacts::is_variant`]). Facts of units outside that run are left out.
pub fn load_dir(dir: &Path) -> io::Result<Vec<CrateFacts>> {
    let run = read_run(dir)?;
    let in_run = |c: &CrateFacts| run.as_ref().is_none_or(|r| r.contains(&c.artifact));
    let variants = fact_files(&dir.join(VARIANTS_DIR))?;
    let mut out = Vec::new();
    for p in fact_files(dir)? {
        let facts = CrateFacts::read_file(&p)?;
        if in_run(&facts) {
            out.push(facts);
            continue;
        }
        // Another run compiled this unit last (say with other features), and Cargo
        // did not repeat the compilation that this run uses.
        let name = p.file_name().and_then(|n| n.to_str()).unwrap_or_default();
        let stem = name.strip_suffix(".facts.json").unwrap_or(name);
        for v in &variants {
            let is_same_unit = v
                .file_name()
                .and_then(|n| n.to_str())
                .and_then(|n| n.strip_prefix(stem)?.strip_prefix('-')?.split('.').next())
                .is_some_and(|id| id.parse::<CrateId>().is_ok());
            if is_same_unit {
                let facts = CrateFacts::read_file(v)?;
                if in_run(&facts) {
                    out.push(facts);
                    break;
                }
            }
        }
    }

    let mut settled: BTreeSet<CrateId> = out.iter().map(|c| c.crate_id).collect();
    let mut next = 0;
    while next < out.len() {
        let referenced: BTreeSet<CrateId> =
            out[next].references().iter().map(|r| r.key.krate).collect();
        next += 1;
        for id in referenced {
            let suffix = format!("-{id}.facts.json");
            if settled.insert(id)
                && let Some(path) = variants
                    .iter()
                    .find(|p| p.to_str().is_some_and(|p| p.ends_with(&suffix)))
            {
                let mut facts = CrateFacts::read_file(path)?;
                facts.is_variant = true;
                out.push(facts);
            }
        }
    }
    Ok(out)
}

/// The compilations to report on: `crates` without the trailing variants that
/// [`load_dir`] adds so that references resolve.
pub fn reported(crates: &[CrateFacts]) -> &[CrateFacts] {
    &crates[..crates.partition_point(|c| !c.is_variant)]
}

/// Aggregate summary statistics across extracted crates.
pub fn summarize(crates: &[CrateFacts]) -> WorkspaceSummary {
    let crates = reported(crates);
    let mut s = WorkspaceSummary {
        crates: crates.len(),
        ..WorkspaceSummary::default()
    };
    let mut names = BTreeSet::new();
    for c in crates {
        names.insert(c.crate_name.clone());
        s.files += c.files.len();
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

/// For every workspace ADT, every definition reachable through its fields
/// (excluding itself unless it is recursive).
/// Useful for M2 capability-holder propagation and transitive `tauten-persisted.lock` (#140).
pub fn transitive_adt_graph(crates: &[CrateFacts]) -> BTreeMap<DefKey, BTreeSet<&DefRef>> {
    let mut direct: BTreeMap<DefKey, Vec<&DefRef>> = BTreeMap::new();
    for adt in crates.iter().flat_map(|c| &c.adts) {
        let fields = adt.variants.iter().flat_map(|v| &v.fields);
        direct
            .entry(adt.def_key)
            .or_default()
            .extend(fields.flat_map(|f| &f.ty.defs));
    }
    let mut closure = BTreeMap::new();
    for (root, fields) in &direct {
        let mut visited = BTreeSet::new();
        let mut reach = BTreeSet::new();
        let mut stack = fields.clone();
        while let Some(cur) = stack.pop() {
            reach.insert(cur);
            if visited.insert(cur.key)
                && let Some(nexts) = direct.get(&cur.key)
            {
                stack.extend(nexts);
            }
        }
        closure.insert(*root, reach);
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
            crate_id: CrateId::synthetic("demo"),
            artifact: "demo-1".into(),
            root: "/demo/src/lib.rs".into(),
            extern_roots: BTreeMap::new(),
            is_variant: false,
            unit_kind: "lib".into(),
            rustc_version: "rustc 1.100.0-nightly".into(),
            items: vec![ItemFacts {
                def_key: DefKey::synthetic("demo::run"),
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
                is_macro_generated: false,
                is_unsafe_fn: false,
                abi: "Rust".into(),
                is_exported_extern: false,
                may_unwind: false,
                inherent_self_adt: Some("demo::Outer".into()),
                body_metrics: Some(BodyMetrics {
                    sloc: 3,
                    cognitive_complexity: 2,
                    cyclomatic_complexity: 3,
                    max_nesting: 1,
                }),
                attrs: vec![],
                signature: SignatureFacts::default(),
                calls: vec![CallEdge {
                    callee: "std::fs::write".into(),
                    callee_key: Some(DefKey::synthetic("std::fs::write")),
                    defining_path: None,
                    callee_has_body: false,
                    trait_key: None,
                    callee_crate: "std".into(),
                    kind: CallKind::Direct,
                    is_dyn_dispatch: false,
                    is_unsafe: false,
                    from_macro_expansion: false,
                    span: SourceSpan::default(),
                }],
                captures: vec![],
                dyn_coercions: vec![],
                unsafe_sites: vec![],
                drops: vec![],
                await_live_types: vec![],
                serde_boundaries: vec![],
            }],
            adts: vec![
                AdtFacts {
                    def_key: DefKey::synthetic("demo::Outer"),
                    def_path: "demo::Outer".into(),
                    module_path: "demo".into(),
                    kind: AdtKind::Struct,
                    span: SourceSpan::default(),
                    is_test: false,
                    is_macro_generated: false,
                    has_drop_impl: false,
                    attrs: vec!["tauten::persisted".into()],
                    variants: vec![VariantFacts {
                        name: "Outer".into(),
                        fields: vec![FieldFacts {
                            name: "inner".into(),
                            ty: TypeRef {
                                display: "Inner".into(),
                                defs: vec![DefRef::synthetic("demo::Inner")],
                                ..TypeRef::default()
                            },
                        }],
                    }],
                },
                AdtFacts {
                    def_key: DefKey::synthetic("demo::Inner"),
                    def_path: "demo::Inner".into(),
                    module_path: "demo".into(),
                    kind: AdtKind::Struct,
                    span: SourceSpan::default(),
                    is_test: false,
                    is_macro_generated: false,
                    has_drop_impl: false,
                    attrs: vec![],
                    variants: vec![VariantFacts {
                        name: "Inner".into(),
                        fields: vec![FieldFacts {
                            name: "dir".into(),
                            ty: TypeRef {
                                display: "tauten::WriteDir".into(),
                                defs: vec![DefRef::synthetic("tauten::WriteDir")],
                                ..TypeRef::default()
                            },
                        }],
                    }],
                },
            ],
            files: vec![FileFacts {
                file: "src/lib.rs".into(),
                total_lines: 12,
                prod_sloc: 9,
                test_sloc: 0,
                prod_items: 3,
                total_cognitive: 2,
            }],
        };
        let path = sample.write_to_dir(&dir).expect("write");
        let loaded = CrateFacts::read_file(&path).expect("read");
        assert_eq!(sample, loaded);
        write_run(&dir, ["/t/libother-2.rmeta".into()]).expect("write_run");
        assert!(load_dir(&dir).expect("load_dir").is_empty());
        write_run(&dir, ["/t/libdemo-1.rmeta".into()]).expect("write_run");
        let all = load_dir(&dir).expect("load_dir");
        let sum = summarize(&all);
        assert_eq!(sum.crates, 1);
        assert_eq!(sum.files, 1);
        assert_eq!(sum.items, 1);
        assert_eq!(sum.calls, 1);
        let graph = transitive_adt_graph(&all);
        let reach = &graph[&DefKey::synthetic("demo::Outer")];
        assert!(reach.iter().any(|r| r.path == "tauten::WriteDir"));
        let _ = fs::remove_dir_all(&dir);
    }
}
