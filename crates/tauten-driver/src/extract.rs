use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};
use std::path::Path;
use std::rc::Rc;

use rustc_hir as hir;
use rustc_hir::def::DefKind;
use rustc_hir::def_id::{CrateNum, DefId, LOCAL_CRATE, LocalDefId};
use rustc_hir::intravisit as hir_visit;
use rustc_middle::mir::visit::{PlaceContext, Visitor};
use rustc_middle::mir::{
    AggregateKind, AssertKind, BasicBlock, Body, CastKind, Const, ConstOperand, Local, LocalKind,
    Location, Operand, Place, ProjectionElem, Rvalue, Statement, StatementKind, Terminator,
    TerminatorKind, UnwindAction, VarDebugInfoContents,
};
use rustc_middle::ty::adjustment::PointerCoercion;
use rustc_middle::ty::{self, Ty, TyCtxt, TyKind};
use rustc_session::Session;
use rustc_span::{FileName, SourceFileHash, Span};
use tauten_facts::{
    AdtFacts, AdtKind, AwaitLiveFact, CallEdge, CallKind, CaptureFact, CaptureKind, CrateFacts,
    CrateId, DefKey, DefRef, DefRefKind, DropFact, DynCoercionFact, FORMAT_VERSION, FieldFacts,
    IndexSite, Input, ItemFacts, ItemKind, SerdeBoundaryFact, SerdeDirection, SignatureFacts,
    SourceSpan, TAUTEN_VERSION, TypeRef, UnsafeKind, UnsafeSite, VariantFacts,
};

use crate::structure_extract::{
    FileLineMap, compute_body_metrics, inherent_self_adt_of, is_call_from_macro_expansion,
    is_from_macro,
};

/// Name of Cargo's output for this compilation, without prefix and extension.
pub fn artifact_name(sess: &Session, crate_name: &str) -> String {
    format!("{crate_name}{}", sess.opts.cg.extra_filename)
}

pub fn extract_crate<'tcx>(
    tcx: TyCtxt<'tcx>,
    facts_dir: &Path,
    unit_kind: &str,
    rustc_version: &str,
) -> CrateFacts {
    let crate_name = tcx.crate_name(LOCAL_CRATE).to_string();
    let mut line_map = FileLineMap::from_source_map(tcx);

    let mut adts = Vec::new();
    let mut modules = vec![canonical_def_path(
        tcx,
        rustc_span::def_id::CRATE_DEF_ID.to_def_id(),
    )];
    for local_def_id in tcx.hir_crate_items(()).definitions() {
        let def_kind = tcx.def_kind(local_def_id);
        if def_kind == DefKind::Mod {
            modules.push(canonical_def_path(tcx, local_def_id.to_def_id()));
        }
        let adt_kind = match def_kind {
            DefKind::Struct => AdtKind::Struct,
            DefKind::Enum => AdtKind::Enum,
            DefKind::Union => AdtKind::Union,
            _ => continue,
        };
        let def_id = local_def_id.to_def_id();
        let adt_def = tcx.adt_def(def_id);
        let variants = adt_def
            .variants()
            .iter()
            .map(|v| VariantFacts {
                name: v.name.to_string(),
                fields: v
                    .fields
                    .iter()
                    .map(|f| {
                        let raw_ty = tcx
                            .type_of(f.did)
                            .instantiate_identity()
                            .skip_normalization();
                        FieldFacts {
                            name: f.name.to_string(),
                            ty: type_ref(tcx, raw_ty),
                        }
                    })
                    .collect(),
            })
            .collect();
        let attrs = extract_attrs(tcx, def_id);
        let is_test = has_test_context(tcx, local_def_id, &attrs);
        let ident_span = tcx
            .def_ident_span(def_id)
            .unwrap_or_else(|| tcx.def_span(def_id));
        let is_macro_generated = tcx.is_automatically_derived(def_id) || is_from_macro(ident_span);
        let hir_id = tcx.local_def_id_to_hir_id(local_def_id);
        let span = span_of(tcx, tcx.hir_span_with_body(hir_id));
        if is_test {
            line_map.mark_test_span(&span);
        }
        let has_drop_impl = adt_def.has_dtor(tcx);
        adts.push(AdtFacts {
            def_key: def_key(tcx, def_id),
            def_path: canonical_def_path(tcx, def_id),
            module_path: module_path_of(tcx, local_def_id),
            kind: adt_kind,
            span,
            is_test,
            is_macro_generated,
            has_drop_impl,
            attrs,
            variants,
        });
    }
    adts.sort_by(|a, b| a.def_path.cmp(&b.def_path));

    let mut items = Vec::new();
    let mut captures_by_closure: BTreeMap<DefKey, Vec<CaptureFact>> = BTreeMap::new();

    for &local_def_id in tcx.mir_keys(()) {
        let def_id = local_def_id.to_def_id();
        let def_kind = tcx.def_kind(local_def_id);
        let item_kind = match def_kind {
            DefKind::Fn => ItemKind::Fn,
            DefKind::AssocFn => ItemKind::Method,
            DefKind::Closure => {
                if tcx.is_coroutine(def_id) {
                    ItemKind::Coroutine
                } else {
                    ItemKind::Closure
                }
            }
            DefKind::SyntheticCoroutineBody => ItemKind::Coroutine,
            DefKind::Const | DefKind::AssocConst => ItemKind::Const,
            DefKind::Static { .. } => ItemKind::Static,
            _ => continue,
        };
        if !tcx.is_mir_available(def_id) {
            continue;
        }
        // Prefer post-borrowck, post-drop-elaboration, pre-inlining MIR when not yet stolen;
        // otherwise fall back to `optimized_mir` (which is never stolen). That is always so
        // for async bodies. The driver sets the level of optimization (`main.rs`).
        let stolen_mir = tcx.mir_drops_elaborated_and_const_checked(local_def_id);
        let borrowed_guard;
        let body: &Body<'tcx> = if !stolen_mir.is_stolen() {
            borrowed_guard = stolen_mir.borrow();
            &*borrowed_guard
        } else if matches!(item_kind, ItemKind::Const | ItemKind::Static) {
            tcx.mir_for_ctfe(def_id)
        } else {
            tcx.optimized_mir(def_id)
        };
        let def_path = canonical_def_path(tcx, def_id);
        let module_path = module_path_of(tcx, local_def_id);
        let span = span_of(tcx, body.span);
        let attrs = extract_attrs(tcx, def_id);
        let is_test = has_test_context(tcx, local_def_id, &attrs);
        if is_test {
            line_map.mark_test_span(&span);
        }
        let ident_span = tcx
            .def_ident_span(def_id)
            .unwrap_or_else(|| tcx.def_span(def_id));
        let is_macro_generated = tcx.is_automatically_derived(def_id) || is_from_macro(ident_span);
        let inherent_self_adt = if item_kind == ItemKind::Method {
            inherent_self_adt_of(tcx, def_id, |adt_did| canonical_def_path(tcx, adt_did))
        } else {
            None
        };
        let body_metrics =
            if matches!(item_kind, ItemKind::Fn | ItemKind::Method) && !is_macro_generated {
                let full_span = span_of(
                    tcx,
                    tcx.hir_span_with_body(tcx.local_def_id_to_hir_id(local_def_id)),
                );
                compute_body_metrics(tcx, local_def_id, &full_span, &line_map)
            } else {
                None
            };

        let (is_unsafe_fn, abi, is_exported_extern, signature) =
            extract_signature(tcx, local_def_id, item_kind, &body, &attrs);

        let mut unsafe_sites = collect_hir_unsafe_blocks(tcx, local_def_id);
        let allows_user_unsafe = is_unsafe_fn || !unsafe_sites.is_empty();

        let typing_env = ty::TypingEnv::post_analysis(tcx, local_def_id);
        let moved_ok_locals = collect_moved_ok_some_locals(&body);
        let in_serialization_impl = is_serialization_impl_item(tcx, def_id);
        let mut collector = BodyCollector {
            tcx,
            body: &body,
            typing_env,
            parent_key: def_key(tcx, def_id),
            parent_def_path: &def_path,
            local_names: build_local_names(&body),
            abs_str_locals: collect_abs_path_literal_locals(&body),
            moved_ok_locals,
            allows_user_unsafe,
            in_serialization_impl,
            calls: Vec::new(),
            index_sites: Vec::new(),
            dyn_coercions: Vec::new(),
            unsafe_sites: &mut unsafe_sites,
            drops: Vec::new(),
            serde_boundaries: Vec::new(),
            may_unwind: false,
            captures_by_closure: &mut captures_by_closure,
        };
        collector.visit_body(&body);
        let BodyCollector {
            calls,
            index_sites,
            dyn_coercions,
            drops,
            serde_boundaries,
            may_unwind,
            ..
        } = collector;

        let await_live_types = if item_kind == ItemKind::Coroutine {
            collect_await_live_types(tcx, def_id, body, typing_env)
        } else {
            Vec::new()
        };

        items.push(ItemFacts {
            def_key: def_key(tcx, def_id),
            def_path,
            module_path,
            kind: item_kind,
            span,
            is_test,
            is_macro_generated,
            is_unsafe_fn,
            abi,
            is_exported_extern,
            may_unwind,
            inherent_self_adt,
            body_metrics,
            attrs,
            signature,
            calls,
            index_sites,
            captures: Vec::new(),
            dyn_coercions,
            unsafe_sites,
            drops,
            await_live_types,
            serde_boundaries,
        });
    }

    for item in &mut items {
        if let Some(caps) = captures_by_closure.remove(&item.def_key) {
            item.captures = caps;
        }
    }
    items.sort_by(|a, b| a.def_path.cmp(&b.def_path));

    let files = line_map.build_file_facts(&items, &adts);

    CrateFacts {
        format_version: FORMAT_VERSION,
        tauten_version: TAUTEN_VERSION.to_owned(),
        crate_name: crate_name.clone(),
        crate_id: CrateId(tcx.stable_crate_id(LOCAL_CRATE).as_u64()),
        artifact: artifact_name(tcx.sess, &crate_name),
        root: crate_root(tcx, LOCAL_CRATE),
        extern_roots: tcx
            .crates(())
            .iter()
            .map(|&c| (CrateId(tcx.stable_crate_id(c).as_u64()), crate_root(tcx, c)))
            .collect(),
        inputs: source_inputs(tcx, facts_dir),
        is_variant: false,
        unit_kind: unit_kind.to_owned(),
        rustc_version: rustc_version.to_owned(),
        modules,
        items,
        adts,
        files,
    }
}

fn collect_hir_unsafe_blocks<'tcx>(tcx: TyCtxt<'tcx>, local_def_id: LocalDefId) -> Vec<UnsafeSite> {
    struct UnsafeBlockFinder<'tcx> {
        tcx: TyCtxt<'tcx>,
        sites: Vec<UnsafeSite>,
    }
    impl<'tcx> hir_visit::Visitor<'tcx> for UnsafeBlockFinder<'tcx> {
        fn visit_block(&mut self, block: &'tcx hir::Block<'tcx>) {
            if matches!(
                block.rules,
                hir::BlockCheckMode::UnsafeBlock(hir::UnsafeSource::UserProvided)
            ) {
                self.sites.push(UnsafeSite {
                    kind: UnsafeKind::UnsafeBlock,
                    detail: None,
                    span: span_of(self.tcx, block.span),
                });
            }
            hir_visit::walk_block(self, block);
        }

        // Do not descend into nested item bodies (closures/inner fns are visited on their own LocalDefId).
        fn visit_nested_body(&mut self, _id: hir::BodyId) {}
    }

    let Some(hir_body) = tcx.hir_maybe_body_owned_by(local_def_id) else {
        return Vec::new();
    };
    let mut finder = UnsafeBlockFinder {
        tcx,
        sites: Vec::new(),
    };
    hir_visit::walk_body(&mut finder, hir_body);
    finder.sites
}

/// Structural identity of a definition: rustc computes the same `DefPathHash` for
/// it in its own crate and in every dependent, whatever path it is reached by.
fn def_key(tcx: TyCtxt<'_>, def_id: DefId) -> DefKey {
    let hash = tcx.def_path_hash(def_id);
    DefKey {
        krate: CrateId(hash.stable_crate_id().as_u64()),
        local: hash.local_hash().as_u64(),
    }
}

fn def_ref(tcx: TyCtxt<'_>, def_id: DefId, kind: DefRefKind) -> DefRef {
    let path = canonical_def_path(tcx, def_id);
    DefRef {
        defining_path: path_behind_reexport(tcx, def_id, &path),
        path,
        key: def_key(tcx, def_id),
        crate_name: tcx.crate_name(def_id.krate).to_string(),
        kind,
    }
}

/// True if `def_id` is defined with a body, so that the facts of its crate
/// contain an item for it.
fn has_body(tcx: TyCtxt<'_>, def_id: DefId) -> bool {
    match tcx.def_kind(def_id) {
        DefKind::Fn | DefKind::AssocFn => {
            !tcx.is_foreign_item(def_id)
                && !tcx
                    .intrinsic(def_id)
                    .is_some_and(|intrinsic| intrinsic.must_be_overridden)
                && (tcx.trait_of_assoc(def_id).is_none() || tcx.defaultness(def_id).has_value())
        }
        DefKind::Closure | DefKind::SyntheticCoroutineBody => true,
        _ => false,
    }
}

/// Every file this compilation read: modules, `include!` and the like, and files
/// that a proc macro declares. Not the file in `facts_dir` that the driver declares.
fn source_inputs(tcx: TyCtxt<'_>, facts_dir: &Path) -> Vec<Input> {
    let mut inputs = Vec::new();
    let mut add = |path: &Path, compiled: Option<&SourceFileHash>| {
        let read = std::path::absolute(path).and_then(|p| std::fs::read(&p).map(|b| (p, b)));
        let (path, bytes) = match read {
            Ok(read) => read,
            // A proc macro may declare a path that is no file.
            Err(_) if compiled.is_none() => return,
            Err(e) => {
                let path = path.display();
                tcx.dcx()
                    .err(format!("tauten-driver: cannot read `{path}` again: {e}"));
                return;
            }
        };
        // The compiler keeps no text, and so no hash, of a file that is not UTF-8.
        if let Some(compiled) = compiled
            && std::str::from_utf8(&bytes).is_ok()
            && SourceFileHash::new_in_memory(compiled.kind, &bytes) != *compiled
        {
            tcx.dcx().err(format!(
                "tauten-driver: `{}` changed while it was compiled: run again",
                path.display()
            ));
        }
        inputs.push(Input::new(path, &bytes));
    };
    for file in tcx.sess.source_map().files().iter() {
        if let FileName::Real(name) = &file.name
            && !file.is_imported()
            && let Some(path) = name.local_path()
        {
            add(path, Some(&file.src_hash));
        }
    }
    for path in tcx.sess.file_depinfo.borrow().iter() {
        let path = Path::new(path.as_str());
        if !path.starts_with(facts_dir) {
            add(path, None);
        }
    }
    inputs.sort_by(|a, b| a.path.cmp(&b.path));
    inputs.dedup();
    inputs
}

/// Root source file of a crate, absolute; as recorded by the compiler if it
/// was remapped or is not on this machine.
fn crate_root(tcx: TyCtxt<'_>, krate: CrateNum) -> String {
    let sm = tcx.sess.source_map();
    let file = sm.span_to_filename(tcx.def_span(krate.as_def_id()));
    if let FileName::Real(name) = &file
        && let Some(path) = name.local_path()
        && let Ok(path) = std::path::absolute(path)
    {
        return path.display().to_string();
    }
    file.prefer_remapped_unconditionally().to_string()
}

fn is_sysroot_name(krate: &str) -> bool {
    matches!(krate, "std" | "core" | "alloc" | "proc_macro" | "test")
}

thread_local! {
    /// Shortest public path of every item of a crate, by crate. Filled on demand:
    /// few definitions are reached through another crate.
    static PUBLIC_PATHS: RefCell<BTreeMap<CrateNum, Rc<HashMap<DefId, String>>>> =
        RefCell::default();
}

fn public_paths(tcx: TyCtxt<'_>, krate: CrateNum) -> Rc<HashMap<DefId, String>> {
    if let Some(paths) = PUBLIC_PATHS.with_borrow(|cache| cache.get(&krate).cloned()) {
        return paths;
    }
    let root = (krate.as_def_id(), tcx.crate_name(krate).to_string());
    let mut paths: HashMap<DefId, String> = HashMap::from([root.clone()]);
    let mut queue = VecDeque::from([root]);
    while let Some((module, path)) = queue.pop_front() {
        for child in tcx.module_children(module) {
            let Some(id) = child.res.opt_def_id() else {
                continue;
            };
            if !child.vis.is_public() || child.ident.name.as_str() == "_" || paths.contains_key(&id)
            {
                continue;
            }
            let child_path = format!("{path}::{}", child.ident);
            if tcx.def_kind(id) == DefKind::Mod {
                queue.push_back((id, child_path.clone()));
            }
            paths.insert(id, child_path);
        }
    }
    let paths = Rc::new(paths);
    PUBLIC_PATHS.with_borrow_mut(|cache| cache.insert(krate, paths.clone()));
    paths
}

/// Path of a foreign definition rooted at the crate that defines it (`std` for
/// the whole standard library), as the effect catalog names it.
fn defining_path(tcx: TyCtxt<'_>, def_id: DefId) -> String {
    if tcx.def_kind(def_id) == DefKind::AssocFn {
        let method = tcx.item_name(def_id);
        if let Some(trait_did) = tcx.trait_of_assoc(def_id) {
            return format!("{}::{method}", defining_path(tcx, trait_did));
        }
        if let Some(impl_did) = tcx.impl_of_assoc(def_id)
            && let Some(self_adt) = impl_self_adt(tcx, impl_did)
        {
            let self_path = defining_path(tcx, self_adt);
            return match impl_trait(tcx, impl_did) {
                Some(t) => format!("<{self_path} as {}>::{method}", defining_path(tcx, t)),
                None => format!("{self_path}::{method}"),
            };
        }
    }
    let krate = tcx.crate_name(def_id.krate);
    let is_sysroot = is_sysroot_name(krate.as_str());
    // The catalog lists functions and types by their public path, and the traits of
    // other crates by the path of their definition, because rustc prints them so.
    if krate.as_str() != "tauten" && (is_sysroot || tcx.def_kind(def_id) != DefKind::Trait) {
        let std = tcx
            .crates(())
            .iter()
            .copied()
            .find(|&c| tcx.crate_name(c).as_str() == "std");
        let root = std.filter(|_| is_sysroot).unwrap_or(def_id.krate);
        if let Some(path) = public_paths(tcx, root).get(&def_id) {
            return path.clone();
        }
    }
    let path = tcx.def_path(def_id).to_string_no_crate_verbose();
    format!("{krate}{path}")
}

fn impl_self_adt(tcx: TyCtxt<'_>, impl_did: DefId) -> Option<DefId> {
    let self_ty = tcx
        .type_of(impl_did)
        .instantiate_identity()
        .skip_normalization();
    match self_ty.kind() {
        TyKind::Adt(adt, _) => Some(adt.did()),
        _ => None,
    }
}

fn impl_trait(tcx: TyCtxt<'_>, impl_did: DefId) -> Option<DefId> {
    matches!(tcx.def_kind(impl_did), DefKind::Impl { of_trait: true })
        .then(|| tcx.impl_trait_ref(impl_did).skip_binder().def_id)
}

/// The [`defining_path`] of a foreign definition that is printed through another
/// crate's re-export: as `store::tokio::fs::write`, say, in a crate that does not
/// itself depend on `tokio`.
fn path_behind_reexport(tcx: TyCtxt<'_>, def_id: DefId, printed: &str) -> Option<String> {
    if def_id.is_local() {
        return None;
    }
    if printed.starts_with('<') {
        let impl_did = tcx.impl_of_assoc(def_id)?;
        let parts = [impl_self_adt(tcx, impl_did), impl_trait(tcx, impl_did)];
        let behind = parts
            .into_iter()
            .flatten()
            .any(|part| path_behind_reexport(tcx, part, &printed_def_path(tcx, part)).is_some());
        return behind.then(|| defining_path(tcx, def_id));
    }
    let krate = tcx.crate_name(def_id.krate);
    let root = printed.split("::").next().unwrap_or(printed);
    let same = root == krate.as_str() || is_sysroot_name(root) && is_sysroot_name(krate.as_str());
    (!same).then(|| defining_path(tcx, def_id))
}

fn printed_def_path(tcx: TyCtxt<'_>, def_id: DefId) -> String {
    rustc_middle::ty::print::with_no_trimmed_paths!(tcx.def_path_str(def_id))
}

/// Human-readable path of a definition as rustc prints it from the current crate.
/// The same definition may print differently elsewhere: identity is [`def_key`].
fn canonical_def_path<'tcx>(tcx: TyCtxt<'tcx>, def_id: DefId) -> String {
    let raw = printed_def_path(tcx, def_id);
    // The effect catalog lists tauten's capabilities, and must recognise them
    // however they are imported, so these paths are always rooted at `tauten`.
    if tcx.crate_name(def_id.krate).as_str() == "tauten"
        && let Some(path) = path_behind_reexport(tcx, def_id, &raw)
    {
        return path;
    }
    if def_id.is_local() {
        let krate = tcx.crate_name(LOCAL_CRATE).to_string();
        if raw.is_empty() || raw == krate {
            krate
        } else if raw.starts_with(&format!("{krate}::")) {
            raw
        } else if let Some(rest) = raw.strip_prefix('<') {
            // Qualify local Self type inside `<Type as Trait>::method` so it
            // matches cross-crate `def_path_str` and never collides across crates (#231).
            let starts_with_local_ident = rest
                .chars()
                .next()
                .is_some_and(|c| c.is_ascii_alphabetic() || c == '_');
            let already_qualified = rest.starts_with(&format!("{krate}::"))
                || rest.starts_with("core::")
                || rest.starts_with("std::")
                || rest.starts_with("alloc::");
            if starts_with_local_ident && !already_qualified {
                format!("<{krate}::{rest}")
            } else {
                format!("{krate}::{raw}")
            }
        } else {
            format!("{krate}::{raw}")
        }
    } else {
        let def_crate = tcx.crate_name(def_id.krate).to_string();
        let leading = raw.split("::").next().unwrap_or("");
        let leading_is_extern_crate = leading == def_crate
            || matches!(leading, "std" | "core" | "alloc" | "proc_macro" | "test")
            || tcx
                .crates(())
                .iter()
                .any(|&cnum| tcx.crate_name(cnum).as_str() == leading);
        if raw.starts_with('<') || leading_is_extern_crate {
            raw
        } else {
            // `tcx.def_path_str` resolved a foreign DefId through a local
            // module re-export alias (e.g. `update::_::_serde::__private::de::Content`
            // from `serde_derive`); anchor to the real defining crate (#267).
            let def_path = tcx.def_path(def_id).to_string_no_crate_verbose();
            let suffix = def_path.strip_prefix("::").unwrap_or(&def_path);
            if suffix.is_empty() {
                def_crate
            } else {
                format!("{def_crate}::{suffix}")
            }
        }
    }
}

fn module_path_of<'tcx>(tcx: TyCtxt<'tcx>, local_def_id: LocalDefId) -> String {
    let mod_id = tcx.parent_module_from_def_id(local_def_id).to_def_id();
    canonical_def_path(tcx, mod_id)
}

fn span_of<'tcx>(tcx: TyCtxt<'tcx>, span: Span) -> SourceSpan {
    let sm = tcx.sess.source_map();
    let lo = sm.lookup_char_pos(span.lo());
    let hi = sm.lookup_char_pos(span.hi());
    SourceSpan {
        file: lo.file.name.prefer_remapped_unconditionally().to_string(),
        line: lo.line as u32,
        col: (lo.col_display + 1) as u32,
        end_line: hi.line as u32,
        end_col: (hi.col_display + 1) as u32,
    }
}

fn type_ref<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> TypeRef {
    let mut defs = BTreeSet::new();
    let mut is_raw_ptr = false;
    let mut is_fn_ptr = false;
    let mut is_dyn_trait = false;

    for arg in ty.walk() {
        let Some(sub_ty) = arg.as_type() else {
            continue;
        };
        match sub_ty.kind() {
            TyKind::Adt(adt_def, _) => {
                defs.insert(def_ref(tcx, adt_def.did(), DefRefKind::Adt));
            }
            TyKind::Closure(def_id, _) | TyKind::Coroutine(def_id, _) => {
                defs.insert(def_ref(tcx, *def_id, DefRefKind::Closure));
            }
            TyKind::Dynamic(preds, _) => {
                is_dyn_trait = true;
                for pred in preds.iter() {
                    if let ty::ExistentialPredicate::Trait(tr) = pred.skip_binder() {
                        defs.insert(def_ref(tcx, tr.def_id, DefRefKind::Trait));
                    }
                }
            }
            TyKind::RawPtr(_, _) => is_raw_ptr = true,
            TyKind::FnPtr(_, _) => is_fn_ptr = true,
            _ => {}
        }
    }

    TypeRef {
        display: format!("{ty}"),
        defs: defs.into_iter().collect(),
        is_raw_ptr,
        is_fn_ptr,
        is_dyn_trait,
    }
}

#[allow(deprecated)]
fn collect_attrs_on<'tcx>(tcx: TyCtxt<'tcx>, def_id: DefId, out: &mut BTreeSet<String>) {
    for attr in tcx.get_all_attrs(def_id) {
        if let hir::Attribute::Parsed(hir::attrs::AttributeKind::Doc(doc)) = attr {
            for (sym, _) in &doc.aliases {
                let s = sym.as_str();
                if s.starts_with("tauten::") {
                    out.insert(s.to_owned());
                }
            }
        }
        let path = attr.path();
        let joined = path
            .iter()
            .map(|s| s.as_str())
            .collect::<Vec<_>>()
            .join("::");
        if joined == "doc"
            && let Some(items) = attr.meta_item_list()
        {
            for item in items {
                if item.has_name(rustc_span::sym::alias)
                    && let Some(val) = item.value_str()
                {
                    let s = val.as_str();
                    if s.starts_with("tauten::") {
                        out.insert(s.to_owned());
                    }
                }
            }
        }
        if matches!(
            joined.as_str(),
            "test"
                | "no_mangle"
                | "export_name"
                | "must_use"
                | "repr"
                | "tauten::startup"
                | "tauten::pure"
                | "tauten::must_finish"
                | "tauten::non_suspendable"
                | "tauten::persisted"
                | "must_finish"
                | "non_suspendable"
        ) || joined.starts_with("tauten::")
        {
            out.insert(joined);
        }
    }
}

fn extract_attrs<'tcx>(tcx: TyCtxt<'tcx>, def_id: DefId) -> Vec<String> {
    let mut out = BTreeSet::new();
    collect_attrs_on(tcx, def_id, &mut out);
    // Inherit module-level `#[tauten::startup]` / `#[tauten::pure]` from enclosing
    // `mod` ancestors (#236).
    let mut cur = tcx.opt_parent(def_id);
    while let Some(parent) = cur {
        if tcx.def_kind(parent) == DefKind::Mod {
            let mut mod_attrs = BTreeSet::new();
            collect_attrs_on(tcx, parent, &mut mod_attrs);
            for inherited in ["tauten::startup", "tauten::pure"] {
                if mod_attrs.contains(inherited) {
                    out.insert(inherited.to_owned());
                }
            }
        }
        cur = tcx.opt_parent(parent);
    }
    out.into_iter().collect()
}

fn has_test_context<'tcx>(tcx: TyCtxt<'tcx>, local_def_id: LocalDefId, attrs: &[String]) -> bool {
    if attrs.iter().any(|a| a == "test") {
        return true;
    }
    if tcx.sess.opts.test {
        let mut cur = Some(local_def_id.to_def_id());
        while let Some(did) = cur {
            if tcx
                .opt_item_name(did)
                .is_some_and(|n| n.as_str() == "tests")
            {
                return true;
            }
            cur = tcx.opt_parent(did);
        }
    }
    false
}

fn extract_signature<'tcx>(
    tcx: TyCtxt<'tcx>,
    local_def_id: LocalDefId,
    kind: ItemKind,
    body: &Body<'tcx>,
    attrs: &[String],
) -> (bool, String, bool, SignatureFacts) {
    let def_id = local_def_id.to_def_id();
    let mut is_unsafe_fn = false;
    let mut abi = "Rust".to_owned();

    if matches!(kind, ItemKind::Fn | ItemKind::Method) {
        let sig = tcx
            .fn_sig(def_id)
            .instantiate_identity()
            .skip_normalization()
            .skip_binder();
        is_unsafe_fn = sig.safety().is_unsafe();
        abi = sig.abi().name().to_owned();
    }

    let is_exported_extern = attrs.iter().any(|a| a == "no_mangle" || a == "export_name")
        || (matches!(kind, ItemKind::Fn | ItemKind::Method) && abi != "Rust");

    let param_types = body
        .args_iter()
        .map(|local| type_ref(tcx, body.local_decls[local].ty))
        .collect();
    let return_type = Some(type_ref(tcx, body.return_ty()));

    (
        is_unsafe_fn,
        abi,
        is_exported_extern,
        SignatureFacts {
            param_types,
            return_type,
        },
    )
}

fn build_local_names<'tcx>(body: &Body<'tcx>) -> BTreeMap<Local, String> {
    let mut map = BTreeMap::new();
    for info in &body.var_debug_info {
        if let VarDebugInfoContents::Place(place) = &info.value
            && let Some(local) = place.as_local()
        {
            map.entry(local).or_insert_with(|| info.name.to_string());
        }
    }
    map
}

/// Everything in a body that can write `local`: assignments, results of calls, and
/// mutable borrows.
struct Writes<'tcx> {
    local: Local,
    count: usize,
    /// The constant, if one is assigned.
    constant: Option<Const<'tcx>>,
}

impl<'tcx> Visitor<'tcx> for Writes<'tcx> {
    fn visit_local(&mut self, local: Local, context: PlaceContext, _: Location) {
        if local == self.local && context.is_mutating_use() {
            self.count += 1;
        }
    }

    fn visit_assign(&mut self, place: &Place<'tcx>, rvalue: &Rvalue<'tcx>, location: Location) {
        if place.as_local() == Some(self.local)
            && let Rvalue::Use(Operand::Constant(c), _) = rvalue
        {
            self.constant = Some(c.const_);
        }
        self.super_assign(place, rvalue, location);
    }
}

struct BodyCollector<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    body: &'a Body<'tcx>,
    typing_env: ty::TypingEnv<'tcx>,
    parent_key: DefKey,
    parent_def_path: &'a str,
    local_names: BTreeMap<Local, String>,
    abs_str_locals: BTreeSet<Local>,
    moved_ok_locals: BTreeSet<Local>,
    allows_user_unsafe: bool,
    in_serialization_impl: bool,
    calls: Vec<CallEdge>,
    index_sites: Vec<IndexSite>,
    dyn_coercions: Vec<DynCoercionFact>,
    unsafe_sites: &'a mut Vec<UnsafeSite>,
    drops: Vec<DropFact>,
    serde_boundaries: Vec<SerdeBoundaryFact>,
    may_unwind: bool,
    captures_by_closure: &'a mut BTreeMap<DefKey, Vec<CaptureFact>>,
}

impl<'a, 'tcx> BodyCollector<'a, 'tcx> {
    fn push_index_site(&mut self, indexed: String, span: Span) {
        self.index_sites.push(IndexSite {
            indexed,
            from_macro_expansion: is_call_from_macro_expansion(self.tcx, span),
            span: span_of(self.tcx, span.source_callsite()),
        });
    }

    /// The value of `operand` if the compiler can evaluate it: a constant, or a
    /// temporary that is only ever assigned one.
    fn const_usize(&self, operand: &Operand<'tcx>) -> Option<u64> {
        if let Operand::Constant(c) = operand {
            return c.const_.try_eval_target_usize(self.tcx, self.typing_env);
        }
        let mut writes = Writes {
            local: operand.place()?.as_local()?,
            count: 0,
            constant: None,
        };
        writes.visit_body(self.body);
        // The caller writes an argument.
        if writes.count != 1 || self.body.local_kind(writes.local) == LocalKind::Arg {
            return None;
        }
        let constant = writes.constant?;
        constant.try_eval_target_usize(self.tcx, self.typing_env)
    }

    fn check_place_unsafe(&mut self, place: &Place<'tcx>, span: Span) {
        if !self.allows_user_unsafe {
            return;
        }
        let mut cur_ty = self.body.local_decls[place.local].ty;
        for elem in place.projection {
            match elem {
                ProjectionElem::Deref => {
                    if cur_ty.is_raw_ptr() {
                        self.unsafe_sites.push(UnsafeSite {
                            kind: UnsafeKind::RawPtrDeref,
                            detail: Some(format!("{cur_ty}")),
                            span: span_of(self.tcx, span),
                        });
                    }
                    if let Some(builtin) = cur_ty.builtin_deref(true) {
                        cur_ty = builtin;
                    }
                }
                ProjectionElem::Field(_, field_ty) => {
                    if cur_ty.is_union() {
                        self.unsafe_sites.push(UnsafeSite {
                            kind: UnsafeKind::UnionAccess,
                            detail: Some(format!("{cur_ty}")),
                            span: span_of(self.tcx, span),
                        });
                    }
                    cur_ty = field_ty;
                }
                _ => {}
            }
        }
    }
}

impl<'a, 'tcx> Visitor<'tcx> for BodyCollector<'a, 'tcx> {
    fn visit_statement(&mut self, statement: &Statement<'tcx>, location: Location) {
        let span = statement.source_info.span;

        if let StatementKind::Assign(assign) = &statement.kind {
            let (place, rvalue) = &**assign;
            self.check_place_unsafe(place, span);
            match rvalue {
                Rvalue::Aggregate(kind, operands) => match &**kind {
                    AggregateKind::Closure(def_id, args) => {
                        let closure_key = def_key(self.tcx, *def_id);
                        let upvars: Vec<CaptureFact> = args
                            .as_closure()
                            .upvar_tys()
                            .iter()
                            .enumerate()
                            .map(|(idx, upvar_ty)| {
                                let capture_kind = match upvar_ty.kind() {
                                    TyKind::Ref(_, _, ty::Mutability::Mut) => CaptureKind::MutRef,
                                    TyKind::Ref(_, _, ty::Mutability::Not) => {
                                        CaptureKind::SharedRef
                                    }
                                    _ => CaptureKind::ByValue,
                                };
                                let op_ty = operands
                                    .raw
                                    .get(idx)
                                    .map(|op: &Operand<'tcx>| {
                                        op.ty(&self.body.local_decls, self.tcx)
                                    })
                                    .unwrap_or(upvar_ty);
                                CaptureFact {
                                    parent_key: self.parent_key,
                                    parent_def_path: self.parent_def_path.to_owned(),
                                    ty: type_ref(self.tcx, op_ty),
                                    capture_kind,
                                    span: span_of(self.tcx, span),
                                }
                            })
                            .collect();
                        if !upvars.is_empty() {
                            self.captures_by_closure.insert(closure_key, upvars);
                        }
                    }
                    AggregateKind::Coroutine(def_id, args) => {
                        let coro_key = def_key(self.tcx, *def_id);
                        let upvars: Vec<CaptureFact> = args
                            .as_coroutine()
                            .upvar_tys()
                            .iter()
                            .enumerate()
                            .map(|(idx, upvar_ty)| {
                                let capture_kind = match upvar_ty.kind() {
                                    TyKind::Ref(_, _, ty::Mutability::Mut) => CaptureKind::MutRef,
                                    TyKind::Ref(_, _, ty::Mutability::Not) => {
                                        CaptureKind::SharedRef
                                    }
                                    _ => CaptureKind::ByValue,
                                };
                                let op_ty = operands
                                    .raw
                                    .get(idx)
                                    .map(|op: &Operand<'tcx>| {
                                        op.ty(&self.body.local_decls, self.tcx)
                                    })
                                    .unwrap_or(upvar_ty);
                                CaptureFact {
                                    parent_key: self.parent_key,
                                    parent_def_path: self.parent_def_path.to_owned(),
                                    ty: type_ref(self.tcx, op_ty),
                                    capture_kind,
                                    span: span_of(self.tcx, span),
                                }
                            })
                            .collect();
                        if !upvars.is_empty() {
                            self.captures_by_closure.insert(coro_key, upvars);
                        }
                    }
                    _ => {}
                },
                Rvalue::Cast(
                    CastKind::PointerCoercion(PointerCoercion::Unsize, _),
                    operand,
                    target_ty,
                ) => {
                    let src_ty = operand.ty(&self.body.local_decls, self.tcx);
                    if src_ty != *target_ty
                        && let Some(trait_def_id) = find_dyn_trait(*target_ty)
                    {
                        self.dyn_coercions.push(DynCoercionFact {
                            source_ty: type_ref(self.tcx, src_ty),
                            target_trait: def_ref(self.tcx, trait_def_id, DefRefKind::Trait),
                            span: span_of(self.tcx, span),
                        });
                    }
                }
                _ => {}
            }
        }
        self.super_statement(statement, location);
    }

    fn visit_place(
        &mut self,
        place: &Place<'tcx>,
        context: rustc_middle::mir::visit::PlaceContext,
        location: Location,
    ) {
        let span = self.body.source_info(location).span;
        self.check_place_unsafe(place, span);
        self.super_place(place, context, location);
    }

    fn visit_const_operand(&mut self, constant: &ConstOperand<'tcx>, location: Location) {
        let span = self.body.source_info(location).span;
        let is_borrowed_fd = type_ref(self.tcx, constant.ty())
            .defs
            .iter()
            .any(|d| d.path.ends_with("::BorrowedFd"));
        let is_cwd = match constant.const_ {
            Const::Unevaluated(uv, _) => {
                let p = canonical_def_path(self.tcx, uv.def);
                if (p.starts_with("rustix::") && p.ends_with("::CWD")) || p.ends_with("::AT_FDCWD")
                {
                    true
                } else if is_borrowed_fd
                    && let Ok(val) = self.tcx.const_eval_resolve(self.typing_env, uv, span)
                    && let Some(si) = val.try_to_scalar_int()
                {
                    // `AT_FDCWD` is `-100` on Linux and `-2` on macOS/BSD; valid fds are >= 0 (`#258.1`).
                    let raw = si.to_bits_unchecked() as i32;
                    raw == -100 || raw == -2
                } else {
                    false
                }
            }
            Const::Val(_, _) => {
                if is_borrowed_fd && let Some(si) = constant.const_.try_to_scalar_int() {
                    let raw = si.to_bits_unchecked() as i32;
                    raw == -100 || raw == -2
                } else {
                    false
                }
            }
            Const::Ty(_, _) => false,
        };
        if is_cwd {
            let from_macro = is_call_from_macro_expansion(self.tcx, span);
            let call_span = span_of(self.tcx, span.source_callsite());
            if !self
                .calls
                .iter()
                .any(|c| c.callee == "rustix::fs::CWD" && c.span == call_span)
            {
                self.calls.push(CallEdge {
                    callee: "rustix::fs::CWD".into(),
                    callee_key: None,
                    defining_path: None,
                    callee_has_body: false,
                    trait_key: None,
                    callee_crate: "rustix".into(),
                    kind: CallKind::Direct,
                    is_dyn_dispatch: false,
                    is_unsafe: false,
                    from_macro_expansion: from_macro,
                    span: call_span,
                });
            }
        }
        self.super_const_operand(constant, location);
    }

    fn visit_terminator(&mut self, terminator: &Terminator<'tcx>, location: Location) {
        let span = terminator.source_info.span;

        match &terminator.kind {
            TerminatorKind::Call {
                func,
                args: call_args,
                unwind,
                ..
            } => {
                let func_ty = func.ty(&self.body.local_decls, self.tcx);
                match func_ty.kind() {
                    TyKind::FnDef(callee_def_id, args) => {
                        let resolved_id = args
                            .no_bound_vars()
                            .and_then(|plain_args| {
                                ty::Instance::try_resolve(
                                    self.tcx,
                                    self.typing_env,
                                    *callee_def_id,
                                    plain_args,
                                )
                                .ok()
                                .flatten()
                            })
                            .map(|inst| inst.def_id())
                            .unwrap_or(*callee_def_id);

                        let is_foreign = self.tcx.is_foreign_item(resolved_id);
                        let is_intrinsic = self.tcx.intrinsic(resolved_id).is_some();
                        let kind = if is_foreign {
                            CallKind::Foreign
                        } else if is_intrinsic {
                            CallKind::Intrinsic
                        } else if self.tcx.is_closure_like(resolved_id) {
                            CallKind::ClosureCall
                        } else if self.tcx.trait_of_assoc(resolved_id).is_some() {
                            CallKind::TraitMethod
                        } else {
                            CallKind::Direct
                        };
                        // Distinguish real `dyn Trait` dynamic dispatch from statically
                        // dispatched generic `T: Trait` calls (#226, #234).
                        let is_dyn_dispatch = kind == CallKind::TraitMethod
                            && (args
                                .skip_binder()
                                .types()
                                .next()
                                .is_some_and(|self_ty| find_dyn_trait(self_ty).is_some())
                                || call_args.first().is_some_and(|op| {
                                    let recv_ty = op.node.ty(&self.body.local_decls, self.tcx);
                                    find_dyn_trait(recv_ty).is_some()
                                }));
                        let sig_unsafe = self
                            .tcx
                            .fn_sig(*callee_def_id)
                            .skip_binder()
                            .skip_binder()
                            .safety()
                            .is_unsafe();
                        let is_unsafe = (self.allows_user_unsafe && sig_unsafe) || is_foreign;
                        let raw_callee = canonical_def_path(self.tcx, resolved_id);
                        let callee = qualify_io_trait_default_callee(
                            self.tcx,
                            resolved_id,
                            *args,
                            raw_callee,
                        );
                        let callee_crate = self.tcx.crate_name(resolved_id.krate).to_string();

                        if !matches!(unwind, UnwindAction::Unreachable)
                            && !is_known_nounwind_callee(&callee)
                        {
                            self.may_unwind = true;
                        }

                        if is_foreign {
                            self.unsafe_sites.push(UnsafeSite {
                                kind: UnsafeKind::ExternCall,
                                detail: Some(callee.clone()),
                                span: span_of(self.tcx, span),
                            });
                        } else if self.allows_user_unsafe && sig_unsafe {
                            self.unsafe_sites.push(UnsafeSite {
                                kind: UnsafeKind::UnsafeCall,
                                detail: Some(callee.clone()),
                                span: span_of(self.tcx, span),
                            });
                        }

                        let from_macro = is_call_from_macro_expansion(self.tcx, span);
                        let call_span = span_of(self.tcx, span.source_callsite());

                        // Flag `*at` calls given an absolute path literal starting with `/` (`#258.1`).
                        if is_at_fs_callee(&callee)
                            && call_args.iter().any(|arg| {
                                operand_is_abs_path_literal(&arg.node, &self.abs_str_locals)
                            })
                        {
                            self.calls.push(CallEdge {
                                callee: "rustix::fs::at_absolute_path".into(),
                                callee_key: None,
                                defining_path: None,
                                callee_has_body: false,
                                trait_key: None,
                                callee_crate: "rustix".into(),
                                kind: CallKind::Direct,
                                is_dyn_dispatch: false,
                                is_unsafe: false,
                                from_macro_expansion: from_macro,
                                span: call_span.clone(),
                            });
                        }

                        if !self.in_serialization_impl
                            && !from_macro
                            && let Some(plain_args) = args.no_bound_vars()
                        {
                            collect_serde_boundaries(
                                self.tcx,
                                *callee_def_id,
                                plain_args,
                                &callee,
                                &call_span,
                                &mut self.serde_boundaries,
                            );
                        }

                        // Every other indexing expression, whatever type implements it.
                        let lang = self.tcx.lang_items();
                        let trait_id = self.tcx.trait_of_assoc(*callee_def_id);
                        if trait_id.is_some()
                            && (trait_id == lang.index_trait()
                                || trait_id == lang.index_mut_trait())
                        {
                            let indexed = args.skip_binder().type_at(0);
                            let index = args.skip_binder().type_at(1);
                            if !is_whole_range(self.tcx, indexed, index) {
                                self.push_index_site(indexed.to_string(), span);
                            }
                        }

                        let defining_path = path_behind_reexport(self.tcx, resolved_id, &callee);
                        self.calls.push(CallEdge {
                            callee,
                            defining_path,
                            callee_key: Some(def_key(self.tcx, resolved_id)),
                            callee_has_body: has_body(self.tcx, resolved_id),
                            trait_key: self
                                .tcx
                                .trait_of_assoc(resolved_id)
                                .map(|t| def_key(self.tcx, t)),
                            callee_crate,
                            kind,
                            is_dyn_dispatch,
                            is_unsafe,
                            from_macro_expansion: from_macro,
                            span: call_span,
                        });
                    }
                    TyKind::FnPtr(_sig, hdr) => {
                        if !matches!(unwind, UnwindAction::Unreachable) {
                            self.may_unwind = true;
                        }
                        let is_unsafe = self.allows_user_unsafe && hdr.safety().is_unsafe();
                        if is_unsafe {
                            self.unsafe_sites.push(UnsafeSite {
                                kind: UnsafeKind::UnsafeCall,
                                detail: Some("<fn-ptr>".to_owned()),
                                span: span_of(self.tcx, span),
                            });
                        }
                        self.calls.push(CallEdge {
                            callee: "<fn-ptr>".to_owned(),
                            callee_key: None,
                            defining_path: None,
                            callee_has_body: false,
                            trait_key: None,
                            callee_crate: "<indirect>".to_owned(),
                            kind: CallKind::FnPtr,
                            is_dyn_dispatch: false,
                            is_unsafe,
                            from_macro_expansion: is_call_from_macro_expansion(self.tcx, span),
                            span: span_of(self.tcx, span.source_callsite()),
                        });
                    }
                    _ => {}
                }
            }
            TerminatorKind::Drop { place, .. } => {
                let ty = place.ty(&self.body.local_decls, self.tcx).ty;
                if ty.needs_drop(self.tcx, self.typing_env) {
                    let is_unwind = self.body.basic_blocks[location.block].is_cleanup;
                    // Skip `Result<T, E>` / `Option<T>` drops when the `Ok`/`Some`
                    // payload was moved out on the matching branch (so this Drop only
                    // tears down the `Err` payload, #230).
                    let ok_moved_out = place
                        .as_local()
                        .is_some_and(|l| self.moved_ok_locals.contains(&l))
                        && is_result_or_option_ty(self.tcx, ty);
                    let local_name = place
                        .as_local()
                        .and_then(|l| self.local_names.get(&l).cloned());
                    if !ok_moved_out {
                        self.drops.push(DropFact {
                            ty: drop_type_ref(self.tcx, ty),
                            local_name,
                            is_unwind,
                            span: span_of(self.tcx, span),
                        });
                    }
                }
            }
            TerminatorKind::Assert { msg, unwind, .. } => {
                if !matches!(unwind, UnwindAction::Unreachable) {
                    self.may_unwind = true;
                }
                // An element of a slice or array. The length is a constant for arrays.
                if let AssertKind::BoundsCheck { len, index } = &**msg {
                    let in_bounds = self
                        .const_usize(len)
                        .zip(self.const_usize(index))
                        .is_some_and(|(len, index)| index < len);
                    if !in_bounds {
                        let is_array = matches!(len, Operand::Constant(_));
                        let indexed = if is_array { "array" } else { "slice" };
                        self.push_index_site(indexed.to_owned(), span);
                    }
                }
            }
            TerminatorKind::InlineAsm { .. } => {
                self.unsafe_sites.push(UnsafeSite {
                    kind: UnsafeKind::InlineAsm,
                    detail: None,
                    span: span_of(self.tcx, span),
                });
            }
            _ => {}
        }

        self.super_terminator(terminator, location);
    }
}

/// Whether indexing `indexed` by `index` is `x[..]` on a slice, an array, a `str`, a
/// `Vec` or a `String`, which cannot panic. On any other type it runs code that can.
fn is_whole_range<'tcx>(tcx: TyCtxt<'tcx>, indexed: Ty<'tcx>, index: Ty<'tcx>) -> bool {
    let lang = tcx.lang_items();
    let is_lang = |ty: Ty<'tcx>, item: Option<DefId>| {
        item.is_some() && ty.ty_adt_def().map(|adt| adt.did()) == item
    };
    let is_std = match indexed.kind() {
        TyKind::Slice(_) | TyKind::Array(..) | TyKind::Str => true,
        // `Vec` is no lang item. rustc marks it for diagnostics, wherever it is named.
        TyKind::Adt(adt, _) => {
            is_lang(indexed, lang.string())
                || tcx.is_diagnostic_item(rustc_span::sym::Vec, adt.did())
        }
        _ => false,
    };
    is_std && is_lang(index, lang.range_full_struct())
}

fn find_dyn_trait<'tcx>(ty: Ty<'tcx>) -> Option<DefId> {
    for arg in ty.walk() {
        if let Some(sub) = arg.as_type()
            && let TyKind::Dynamic(preds, _) = sub.kind()
            && let Some(did) = preds.principal_def_id()
        {
            return Some(did);
        }
    }
    None
}

/// For coroutines (`async fn` / `async {}`), collect the types of locals saved
/// across `.await` / yield suspension points (Sovel A08).
///
/// Prefers rustc's own `CoroutineLayout` (from `optimized_mir` state-machine
/// lowering), falling back to `StorageLive` across `TerminatorKind::Yield`
/// if unlowered MIR is inspected.
fn collect_await_live_types<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    body: &Body<'tcx>,
    typing_env: ty::TypingEnv<'tcx>,
) -> Vec<AwaitLiveFact> {
    let mut seen = BTreeSet::new();
    let mut out = Vec::new();

    let opt_layout = body
        .coroutine_layout_raw()
        .or_else(|| tcx.optimized_mir(def_id).coroutine_layout_raw());
    if let Some(layout) = opt_layout {
        for (variant_idx, fields) in layout.variant_fields.iter_enumerated() {
            // Variants 0..=2 are Unresumed, Returned, Panicked; suspended yield states start at 3.
            if variant_idx.as_usize() < 3 {
                continue;
            }
            let suspend_span = layout.variant_source_info[variant_idx].span;
            for &saved_local in fields {
                let saved = &layout.field_tys[saved_local];
                if saved.ignore_for_traits {
                    continue;
                }
                let ty = saved.ty;
                let tr = type_ref(tcx, ty);
                if tr.defs.is_empty() && !tr.is_dyn_trait {
                    continue;
                }
                let key = (tr.display.clone(), suspend_span);
                if seen.insert(key) {
                    out.push(AwaitLiveFact {
                        ty: tr,
                        span: span_of(tcx, suspend_span),
                    });
                }
            }
        }
        return out;
    }

    let mut yield_blocks: Vec<(BasicBlock, Span)> = Vec::new();
    for (bb, data) in body.basic_blocks.iter_enumerated() {
        if let Some(term) = &data.terminator
            && matches!(term.kind, TerminatorKind::Yield { .. })
        {
            yield_blocks.push((bb, term.source_info.span));
        }
    }
    if yield_blocks.is_empty() {
        return out;
    }

    let n = body.basic_blocks.len();
    let mut live_in: Vec<BTreeSet<Local>> = vec![BTreeSet::new(); n];
    let mut live_out: Vec<BTreeSet<Local>> = vec![BTreeSet::new(); n];
    let mut changed = true;
    while changed {
        changed = false;
        for (bb, data) in body.basic_blocks.iter_enumerated() {
            let mut cur = live_in[bb.as_usize()].clone();
            for stmt in &data.statements {
                match stmt.kind {
                    StatementKind::StorageLive(l) => {
                        cur.insert(l);
                    }
                    StatementKind::StorageDead(l) => {
                        cur.remove(&l);
                    }
                    _ => {}
                }
            }
            if cur != live_out[bb.as_usize()] {
                live_out[bb.as_usize()] = cur.clone();
                changed = true;
            }
            if let Some(term) = &data.terminator {
                for succ in term.successors() {
                    let succ_set = &mut live_in[succ.as_usize()];
                    let before = succ_set.len();
                    succ_set.extend(cur.iter().copied());
                    if succ_set.len() != before {
                        changed = true;
                    }
                }
            }
        }
    }

    for (bb, yield_span) in yield_blocks {
        for &local in &live_out[bb.as_usize()] {
            let ty = body.local_decls[local].ty;
            if !ty.needs_drop(tcx, typing_env) {
                continue;
            }
            let tr = type_ref(tcx, ty);
            if tr.defs.is_empty() && !tr.is_dyn_trait {
                continue;
            }
            let key = (tr.display.clone(), yield_span);
            if seen.insert(key) {
                out.push(AwaitLiveFact {
                    ty: tr,
                    span: span_of(tcx, yield_span),
                });
            }
        }
    }
    out
}

fn is_known_nounwind_callee(callee: &str) -> bool {
    callee == "std::panic::catch_unwind"
        || (callee.starts_with("core::num::")
            && (callee.contains("::wrapping_")
                || callee.contains("::saturating_")
                || callee.contains("::checked_")))
}

/// Non-owning guard / shared-pointer wrappers whose `Drop` does NOT drop inner `T` (#230).
fn is_non_owning_drop_wrapper(adt_path: &str) -> bool {
    matches!(
        adt_path,
        "std::sync::MutexGuard"
            | "std::sync::RwLockReadGuard"
            | "std::sync::RwLockWriteGuard"
            | "std::sync::poison::mutex::MutexGuard"
            | "std::sync::poison::rwlock::RwLockReadGuard"
            | "std::sync::poison::rwlock::RwLockWriteGuard"
            | "parking_lot::MutexGuard"
            | "parking_lot::RwLockReadGuard"
            | "parking_lot::RwLockWriteGuard"
            | "parking_lot::MappedMutexGuard"
            | "parking_lot::MappedRwLockReadGuard"
            | "parking_lot::MappedRwLockWriteGuard"
            | "lock_api::MutexGuard"
            | "lock_api::RwLockReadGuard"
            | "lock_api::RwLockWriteGuard"
            | "core::cell::Ref"
            | "core::cell::RefMut"
            | "alloc::sync::Arc"
            | "alloc::sync::Weak"
            | "alloc::rc::Rc"
            | "alloc::rc::Weak"
            | "core::ptr::NonNull"
            | "core::ptr::non_null::NonNull"
            | "core::marker::PhantomData"
            | "core::mem::ManuallyDrop"
            | "core::mem::manually_drop::ManuallyDrop"
            | "core::mem::MaybeUninit"
            | "core::mem::maybe_uninit::MaybeUninit"
    ) || adt_path.ends_with("::MutexGuard")
        || adt_path.ends_with("::RwLockReadGuard")
        || adt_path.ends_with("::RwLockWriteGuard")
        || adt_path.ends_with("::MappedMutexGuard")
        || adt_path.ends_with("::MappedRwLockReadGuard")
        || adt_path.ends_with("::MappedRwLockWriteGuard")
}

/// Build a `TypeRef` for a `TerminatorKind::Drop` site, collecting ONLY types
/// actually owned and dropped by this value (not inner types behind references,
/// `MutexGuard`, `RwLock*Guard`, `Ref`/`RefMut`, `Arc`/`Rc`, `ManuallyDrop`, #230).
fn drop_type_ref<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> TypeRef {
    fn walk_owned<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>, out: &mut BTreeSet<DefRef>) {
        match ty.kind() {
            TyKind::Ref(..) | TyKind::RawPtr(..) | TyKind::FnPtr(..) => {}
            TyKind::Adt(adt_def, args) => {
                let adt = def_ref(tcx, adt_def.did(), DefRefKind::Adt);
                let stop = is_non_owning_drop_wrapper(&adt.path);
                out.insert(adt);
                if !stop {
                    for arg in args.types() {
                        walk_owned(tcx, arg, out);
                    }
                }
            }
            TyKind::Tuple(elems) => {
                for elem in elems.iter() {
                    walk_owned(tcx, elem, out);
                }
            }
            TyKind::Array(elem, _) | TyKind::Slice(elem) => walk_owned(tcx, *elem, out),
            TyKind::Closure(def_id, _) | TyKind::Coroutine(def_id, _) => {
                out.insert(def_ref(tcx, *def_id, DefRefKind::Closure));
            }
            _ => {}
        }
    }

    let mut defs = BTreeSet::new();
    walk_owned(tcx, ty, &mut defs);
    TypeRef {
        display: format!("{ty}"),
        defs: defs.into_iter().collect(),
        is_raw_ptr: false,
        is_fn_ptr: false,
        is_dyn_trait: find_dyn_trait(ty).is_some(),
    }
}

fn is_at_fs_callee(callee: &str) -> bool {
    if !callee.starts_with("rustix::fs::") && !callee.starts_with("nix::") {
        return false;
    }
    let method = callee.rsplit("::").next().unwrap_or(callee);
    matches!(
        method,
        "openat"
            | "openat2"
            | "statat"
            | "statx"
            | "mkdirat"
            | "unlinkat"
            | "renameat"
            | "renameat_with"
            | "linkat"
            | "symlinkat"
            | "readlinkat"
            | "chmodat"
            | "chownat"
            | "utimensat"
            | "accessat"
            | "faccessat"
            | "mknodat"
            | "mkfifoat"
            | "fstatat"
            | "fchmodat"
            | "fchownat"
    )
}

fn const_is_abs_path_literal<'tcx>(c: &Const<'tcx>) -> bool {
    let rendered = format!("{c}");
    rendered.starts_with("\"/") || rendered.starts_with("c\"/") || rendered.starts_with("b\"/")
}

fn collect_abs_path_literal_locals<'tcx>(body: &Body<'tcx>) -> BTreeSet<Local> {
    let mut abs_locals = BTreeSet::new();
    for bb_data in body.basic_blocks.iter() {
        for stmt in &bb_data.statements {
            if let StatementKind::Assign(assign) = &stmt.kind {
                let (place, rvalue) = &**assign;
                if place.projection.is_empty()
                    && let Rvalue::Use(op, _) = rvalue
                    && operand_is_abs_path_literal(op, &abs_locals)
                {
                    abs_locals.insert(place.local);
                }
            }
        }
    }
    abs_locals
}

fn operand_is_abs_path_literal<'tcx>(op: &Operand<'tcx>, abs_locals: &BTreeSet<Local>) -> bool {
    match op {
        Operand::Constant(c) => const_is_abs_path_literal(&c.const_),
        Operand::Copy(p) | Operand::Move(p) => {
            p.projection.is_empty() && abs_locals.contains(&p.local)
        }
        _ => false,
    }
}

fn qualify_io_trait_default_callee<'tcx>(
    tcx: TyCtxt<'tcx>,
    resolved_id: DefId,
    args: ty::Binder<'tcx, ty::GenericArgsRef<'tcx>>,
    raw_callee: String,
) -> String {
    if raw_callee.starts_with('<') {
        return raw_callee;
    }
    let Some(trait_did) = tcx.trait_of_assoc(resolved_id) else {
        return raw_callee;
    };
    let trait_path = canonical_def_path(tcx, trait_did);
    let trait_path = path_behind_reexport(tcx, trait_did, &trait_path).unwrap_or(trait_path);
    let is_io_trait = matches!(
        trait_path.as_str(),
        "std::io::Read"
            | "std::io::BufRead"
            | "std::io::Write"
            | "std::io::Seek"
            | "tokio::io::async_read::AsyncRead"
            | "tokio::io::util::async_read_ext::AsyncReadExt"
            | "tokio::io::async_buf_read::AsyncBufRead"
            | "tokio::io::util::async_buf_read_ext::AsyncBufReadExt"
            | "tokio::io::async_write::AsyncWrite"
            | "tokio::io::util::async_write_ext::AsyncWriteExt"
            | "tokio::io::async_seek::AsyncSeek"
            | "tokio::io::util::async_seek_ext::AsyncSeekExt"
    );
    if !is_io_trait {
        return raw_callee;
    }
    let Some(self_ty) = args.skip_binder().types().next() else {
        return raw_callee;
    };
    let tref = type_ref(tcx, self_ty);
    let paths = tref.defs.iter().filter_map(|d| d.catalog_paths().last());
    let mut paths = paths.map(str::to_owned);
    let io_adt = paths.find(|p| {
        p.as_str() == "std::fs::File"
            || p.ends_with("::fs::File")
            || p.ends_with("::fs::file::File")
            || p.as_str() == "tauten::cap::ReadStream"
            || p.starts_with("std::net::Tcp")
            || p.starts_with("std::net::Udp")
            || p.starts_with("tokio::net::")
            || p.starts_with("std::os::unix::net::Unix")
    });
    if let Some(adt) = io_adt
        && let Some((_, method)) = raw_callee.rsplit_once("::")
    {
        return format!("<{adt} as {trait_path}>::{method}");
    }
    raw_callee
}

fn is_result_or_option_ty<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> bool {
    if let TyKind::Adt(adt_def, _) = ty.kind() {
        let p = canonical_def_path(tcx, adt_def.did());
        p == "core::result::Result" || p == "core::option::Option"
    } else {
        false
    }
}

/// Find locals of `Result<T, E>` / `Option<T>` whose `Ok` / `Some` payload
/// (`Downcast(Ok/Some)` + `Field(0)`) is moved out in `body` (#230).
fn collect_moved_ok_some_locals<'tcx>(body: &Body<'tcx>) -> BTreeSet<Local> {
    struct DowncastMoveFinder {
        moved: BTreeSet<Local>,
    }
    impl DowncastMoveFinder {
        fn record_place(&mut self, place: &Place<'_>) {
            let mut saw_ok_or_some = false;
            for elem in place.projection {
                match elem {
                    ProjectionElem::Downcast(Some(sym), _)
                        if sym.as_str() == "Ok" || sym.as_str() == "Some" =>
                    {
                        saw_ok_or_some = true;
                    }
                    ProjectionElem::Field(f, _) if saw_ok_or_some && f.as_usize() == 0 => {
                        self.moved.insert(place.local);
                        return;
                    }
                    _ => {}
                }
            }
        }
    }
    impl<'tcx> Visitor<'tcx> for DowncastMoveFinder {
        fn visit_operand(&mut self, operand: &Operand<'tcx>, location: Location) {
            if let Operand::Move(place) = operand {
                self.record_place(place);
            }
            self.super_operand(operand, location);
        }
    }
    let mut finder = DowncastMoveFinder {
        moved: BTreeSet::new(),
    };
    finder.visit_body(body);
    finder.moved
}

/// Classify a trait `DefId` as a known serialization/deserialization boundary trait (`#244`).
fn classify_serde_trait<'tcx>(
    tcx: TyCtxt<'tcx>,
    trait_did: DefId,
    callee_name: &str,
) -> Option<SerdeDirection> {
    let krate = tcx.crate_name(trait_did.krate).to_string();
    let item = tcx.item_name(trait_did).to_string();
    match (krate.as_str(), item.as_str()) {
        ("serde" | "serde_core", "Serialize") => Some(SerdeDirection::Serialize),
        ("serde" | "serde_core", "Deserialize" | "DeserializeOwned") => {
            Some(SerdeDirection::Deserialize)
        }
        ("bincode", "Encode") => Some(SerdeDirection::Serialize),
        ("bincode", "Decode" | "BorrowDecode") => Some(SerdeDirection::Deserialize),
        ("rkyv", "Serialize") => Some(SerdeDirection::Serialize),
        ("rkyv", "Deserialize" | "Archive") => Some(SerdeDirection::Deserialize),
        ("prost", "Message") => {
            let lower = callee_name.to_ascii_lowercase();
            if lower.contains("decode") {
                Some(SerdeDirection::Deserialize)
            } else {
                Some(SerdeDirection::Serialize)
            }
        }
        _ => None,
    }
}

/// Returns `true` when `def_id` is inside a trait `impl` for a serialization/visitor
/// trait (so recursive field-by-field serializer calls are skipped, `#244`).
fn is_serialization_impl_item<'tcx>(tcx: TyCtxt<'tcx>, def_id: DefId) -> bool {
    let mut cur = Some(def_id);
    while let Some(did) = cur {
        if let Some(trait_did) = tcx.trait_of_assoc(did) {
            let krate = tcx.crate_name(trait_did.krate).to_string();
            let item = tcx.item_name(trait_did).to_string();
            if matches!(
                (krate.as_str(), item.as_str()),
                (
                    "serde" | "serde_core",
                    "Serialize"
                        | "Deserialize"
                        | "DeserializeOwned"
                        | "DeserializeSeed"
                        | "Visitor"
                        | "Serializer"
                        | "Deserializer"
                ) | ("bincode", "Encode" | "Decode" | "BorrowDecode")
                    | ("rkyv", "Serialize" | "Deserialize" | "Archive")
                    | ("prost", "Message")
            ) {
                return true;
            }
        }
        if matches!(tcx.def_kind(did), DefKind::Impl { of_trait: true }) {
            let trait_ref = tcx.impl_trait_ref(did).skip_binder();
            let krate = tcx.crate_name(trait_ref.def_id.krate).to_string();
            let item = tcx.item_name(trait_ref.def_id).to_string();
            if matches!(
                (krate.as_str(), item.as_str()),
                (
                    "serde" | "serde_core",
                    "Serialize"
                        | "Deserialize"
                        | "DeserializeOwned"
                        | "DeserializeSeed"
                        | "Visitor"
                ) | ("bincode", "Encode" | "Decode" | "BorrowDecode")
                    | ("rkyv", "Serialize" | "Deserialize" | "Archive")
                    | ("prost", "Message")
            ) {
                return true;
            }
        }
        cur = tcx.opt_parent(did);
    }
    false
}

/// Extract serialization boundary ADTs from instantiated `TyCtxt` trait predicates
/// (plus 1-hop supertraits and direct trait method calls, `#244`).
fn collect_serde_boundaries<'tcx>(
    tcx: TyCtxt<'tcx>,
    callee_def_id: DefId,
    plain_args: ty::GenericArgsRef<'tcx>,
    callee: &str,
    span: &SourceSpan,
    out: &mut Vec<SerdeBoundaryFact>,
) {
    let mut by_dir: BTreeMap<SerdeDirection, BTreeSet<DefRef>> = BTreeMap::new();

    let mut record = |dir: SerdeDirection, self_ty: Ty<'tcx>| {
        let tr = type_ref(tcx, self_ty);
        if !tr.defs.is_empty() {
            by_dir.entry(dir).or_default().extend(tr.defs);
        }
    };

    // 1. Direct trait method calls like `<T as serde::Serialize>::serialize`.
    if let Some(trait_did) = tcx.trait_of_assoc(callee_def_id)
        && let Some(dir) = classify_serde_trait(tcx, trait_did, callee)
        && let Some(self_ty) = plain_args.types().next()
    {
        record(dir, self_ty);
    }

    // 2. Elaborated `param_env` caller bounds on `callee_def_id` (already includes
    //    parent impl/trait bounds and transitive supertraits!), instantiated with
    //    `plain_args` (catching both `serde_json::to_string<T: Serialize>` and
    //    project generic wrappers).
    let param_env = tcx.param_env(callee_def_id);
    for clause in param_env.caller_bounds() {
        let inst_clause = ty::EarlyBinder::bind(tcx, clause).instantiate(tcx, plain_args);
        if let ty::ClauseKind::Trait(tp) = inst_clause.kind().skip_binder()
            && let Some(dir) = classify_serde_trait(tcx, tp.trait_ref.def_id, callee)
        {
            record(dir, tp.trait_ref.self_ty());
        }
    }

    for (direction, defs) in by_dir {
        if !defs.is_empty() {
            out.push(SerdeBoundaryFact {
                callee: callee.to_owned(),
                direction,
                defs: defs.into_iter().collect(),
                span: span.clone(),
            });
        }
    }
}
