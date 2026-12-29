//! Compiler-native HIR/MIR structural health & complexity extraction (`#240`).
//!
//! Extracts in the existing `tauten-driver` pass (zero extra compiler runs):
//! - Per-file `FileFacts` (production vs test SLOC via hybrid lexical + HIR
//!   classification so `#[cfg(test)] mod tests` is excluded even without `--test`).
//! - Sonar-style HIR `BodyMetrics` (cognitive complexity, cyclomatic complexity,
//!   max control-flow nesting depth, production SLOC) with macro hygiene,
//!   `?`/`.await` zero-cost desugaring, `async fn` coroutine transparency, and
//!   anti-gaming inline closure rollup at `parent_nesting + 1`.
//! - Macro-aware call expansion hygiene (`is_call_from_macro_expansion`) that
//!   ignores third-party/derive macro internals while catching user-written
//!   `panic!`, `unreachable!`, `todo!`, and `unimplemented!`.
//! - Split-invariant inherent `Self` ADT resolution (`tcx.inherent_impl_of_assoc`).

use std::collections::{BTreeMap, BTreeSet};

use rustc_hir as hir;
use rustc_hir::def_id::{DefId, LocalDefId};
use rustc_hir::intravisit as hir_visit;
use rustc_middle::ty::{TyCtxt, TyKind};
use rustc_span::hygiene::{ExpnKind, MacroKind};
use rustc_span::{FileName, Span};
use tauten_facts::{AdtFacts, BodyMetrics, FileFacts, ItemFacts, ItemKind, SourceSpan};

/// Returns `true` iff `span` originated from a macro or AST pass expansion,
/// transparently peeling compiler HIR desugarings (`while`, `for`, `?`, `.await`, `async`).
pub(crate) fn is_from_macro(mut span: Span) -> bool {
    loop {
        let data = span.ctxt().outer_expn_data();
        match data.kind {
            ExpnKind::Root => return false,
            ExpnKind::Desugaring(_) => {
                if data.call_site == span {
                    return false;
                }
                span = data.call_site;
            }
            ExpnKind::Macro(..) | ExpnKind::AstPass(..) => return true,
        }
    }
}

/// Returns `true` iff a MIR call at `span` originated inside a macro expansion,
/// EXCEPT for direct user-written explicit panic macros (`panic!`, `unreachable!`,
/// `todo!`, `unimplemented!`), which return `false` so `TAU-U004` catches them.
pub(crate) fn is_call_from_macro_expansion<'tcx>(tcx: TyCtxt<'tcx>, span: Span) -> bool {
    let mut cur = span;
    let mut root_macro: Option<(MacroKind, Option<DefId>, rustc_span::Symbol)> = None;
    loop {
        let data = cur.ctxt().outer_expn_data();
        match data.kind {
            ExpnKind::Root => break,
            ExpnKind::Desugaring(_) => {
                if data.call_site == cur {
                    break;
                }
                cur = data.call_site;
            }
            ExpnKind::Macro(kind, sym) => {
                root_macro = Some((kind, data.macro_def_id, sym));
                if data.call_site == cur {
                    break;
                }
                cur = data.call_site;
            }
            ExpnKind::AstPass(_) => return true,
        }
    }

    let Some((kind, macro_def_id, sym)) = root_macro else {
        return false;
    };
    if kind != MacroKind::Bang {
        return true;
    }

    let is_explicit_panic_name =
        |name: &str| matches!(name, "panic" | "unreachable" | "todo" | "unimplemented");

    if let Some(did) = macro_def_id {
        let krate = tcx.crate_name(did.krate);
        let krate_str = krate.as_str();
        if matches!(krate_str, "core" | "std")
            && tcx
                .opt_item_name(did)
                .is_some_and(|n| is_explicit_panic_name(n.as_str()))
        {
            return false;
        }
        return true;
    }

    let tail = sym.as_str().rsplit("::").next().unwrap_or(sym.as_str());
    !is_explicit_panic_name(tail)
}

/// Resolve canonical `DefPath` of the inherent `Self` ADT for an inherent method.
/// Returns `None` for trait impl methods, free functions, or non-ADT inherent impls.
pub(crate) fn inherent_self_adt_of<'tcx, F>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    canonical_path: F,
) -> Option<String>
where
    F: FnOnce(DefId) -> String,
{
    let impl_did = tcx.inherent_impl_of_assoc(def_id)?;
    let self_ty = tcx
        .type_of(impl_did)
        .instantiate_identity()
        .skip_normalization();
    match self_ty.kind() {
        TyKind::Adt(adt_def, _) => Some(canonical_path(adt_def.did())),
        _ => None,
    }
}

/// Per-file lexical + HIR line classification for accurate `prod_sloc` / `test_sloc`.
pub(crate) struct FileLineMap {
    files: BTreeMap<String, ScannedFile>,
}

struct ScannedFile {
    total_lines: u32,
    has_code: Vec<bool>,
    test_lines: Vec<bool>,
}

impl FileLineMap {
    pub(crate) fn from_source_map<'tcx>(tcx: TyCtxt<'tcx>) -> Self {
        let mut files = BTreeMap::new();
        let out_dir_prefix = std::env::var_os("OUT_DIR").map(|p| {
            let s = p.to_string_lossy().replace('\\', "/");
            format!("{}/", s.trim_end_matches('/'))
        });
        let sm = tcx.sess.source_map();
        for sf in sm.files().iter() {
            if sf.is_imported() {
                continue;
            }
            if !matches!(sf.name, FileName::Real(_)) {
                continue;
            }
            let path = sf.name.prefer_remapped_unconditionally().to_string();
            let norm_path = path.replace('\\', "/");
            if out_dir_prefix
                .as_deref()
                .is_some_and(|pref| norm_path.starts_with(pref))
            {
                continue;
            }
            let owned;
            let src_opt: Option<&str> = if let Some(s) = sf.src.as_deref() {
                Some(s)
            } else {
                owned = sf.external_src.borrow().get_source().map(|s| s.to_owned());
                owned.as_deref()
            };
            if let Some(src) = src_opt {
                files.insert(path, scan_rust_source(src));
            }
        }
        Self { files }
    }

    /// Mark an HIR/MIR test item's line span as test lines (covers `--test` builds).
    pub(crate) fn mark_test_span(&mut self, span: &SourceSpan) {
        let Some(sf) = self.files.get_mut(&span.file) else {
            return;
        };
        if span.line == 0 || span.end_line < span.line {
            return;
        }
        let lo = (span.line as usize).saturating_sub(1);
        let hi = (span.end_line as usize).min(sf.test_lines.len());
        for flag in &mut sf.test_lines[lo..hi] {
            *flag = true;
        }
    }

    /// Count non-blank, non-comment production SLOC lines inside `span`.
    pub(crate) fn count_prod_sloc(&self, span: &SourceSpan) -> u32 {
        let Some(sf) = self.files.get(&span.file) else {
            return span.end_line.saturating_sub(span.line).saturating_add(1);
        };
        if span.line == 0 || span.end_line < span.line {
            return 0;
        }
        let lo = (span.line as usize).saturating_sub(1);
        let hi = (span.end_line as usize).min(sf.has_code.len());
        let mut count = 0u32;
        for idx in lo..hi {
            if sf.has_code[idx] && !sf.test_lines[idx] {
                count += 1;
            }
        }
        count
    }

    /// Build sorted per-file `FileFacts` combining line counts with extracted items/ADTs.
    pub(crate) fn build_file_facts(
        &self,
        items: &[ItemFacts],
        adts: &[AdtFacts],
    ) -> Vec<FileFacts> {
        let mut prod_items_by_file: BTreeMap<&str, u32> = BTreeMap::new();
        let mut total_cog_by_file: BTreeMap<&str, u32> = BTreeMap::new();

        for item in items {
            if item.is_test || item.is_macro_generated {
                continue;
            }
            if matches!(
                item.kind,
                ItemKind::Fn | ItemKind::Method | ItemKind::Const | ItemKind::Static
            ) {
                *prod_items_by_file
                    .entry(item.span.file.as_str())
                    .or_default() += 1;
            }
            if let Some(m) = item.body_metrics {
                *total_cog_by_file
                    .entry(item.span.file.as_str())
                    .or_default() += m.cognitive_complexity;
            }
        }
        for adt in adts {
            if adt.is_test || adt.is_macro_generated {
                continue;
            }
            *prod_items_by_file
                .entry(adt.span.file.as_str())
                .or_default() += 1;
        }

        let mut out = Vec::with_capacity(self.files.len());
        for (file, sf) in &self.files {
            let mut prod_sloc = 0u32;
            let mut test_sloc = 0u32;
            for (&code, &is_test) in sf.has_code.iter().zip(sf.test_lines.iter()) {
                if code {
                    if is_test {
                        test_sloc += 1;
                    } else {
                        prod_sloc += 1;
                    }
                }
            }
            out.push(FileFacts {
                file: file.clone(),
                total_lines: sf.total_lines,
                prod_sloc,
                test_sloc,
                prod_items: prod_items_by_file.get(file.as_str()).copied().unwrap_or(0),
                total_cognitive: total_cog_by_file.get(file.as_str()).copied().unwrap_or(0),
            });
        }
        out
    }
}

fn is_test_attr_body(raw: &str) -> bool {
    let norm: String = raw.chars().filter(|c| !c.is_whitespace()).collect();
    if norm == "test"
        || norm.ends_with("::test")
        || norm.starts_with("tokio::test(")
        || norm.starts_with("async_std::test(")
        || norm == "cfg(test)"
    {
        return true;
    }
    if let Some(inner) = norm
        .strip_prefix("cfg(all(")
        .and_then(|s| s.strip_suffix("))"))
    {
        let mut depth = 0usize;
        let mut start = 0usize;
        for (idx, ch) in inner.char_indices() {
            match ch {
                '(' => depth += 1,
                ')' => depth = depth.saturating_sub(1),
                ',' if depth == 0 => {
                    if &inner[start..idx] == "test" {
                        return true;
                    }
                    start = idx + 1;
                }
                _ => {}
            }
        }
        if &inner[start..] == "test" {
            return true;
        }
    }
    false
}

/// Single-pass Rust lexical scanner that classifies blank/comment lines vs code
/// lines and detects `#[cfg(test)]` / `#[test]` / `#![cfg(test)]` ranges even
/// when compiled without `--test`.
fn scan_rust_source(src: &str) -> ScannedFile {
    let total_lines = if src.is_empty() {
        0
    } else {
        src.lines().count()
    };
    let mut has_code = vec![false; total_lines];
    let mut test_lines = vec![false; total_lines];
    if total_lines == 0 {
        return ScannedFile {
            total_lines: 0,
            has_code,
            test_lines,
        };
    }

    let bytes = src.as_bytes();
    let len = bytes.len();
    let mut i = 0usize;
    let mut line = 0usize; // 0-based line index
    let mut brace_depth = 0usize;
    let mut paren_depth = 0usize;
    let mut bracket_depth = 0usize;
    let mut pending_test_attr: Option<(usize, usize)> = None;
    let mut active_test_block: Option<(usize, usize)> = None;

    let mark_code = |has_code: &mut [bool], ln: usize| {
        if let Some(slot) = has_code.get_mut(ln) {
            *slot = true;
        }
    };

    while i < len {
        let b = bytes[i];
        match b {
            b'\n' => {
                line += 1;
                i += 1;
            }
            b' ' | b'\t' | b'\r' => {
                i += 1;
            }
            // Line comment `// ...`
            b'/' if i + 1 < len && bytes[i + 1] == b'/' => {
                i += 2;
                while i < len && bytes[i] != b'\n' {
                    i += 1;
                }
            }
            // Nested block comment `/* ... */`
            b'/' if i + 1 < len && bytes[i + 1] == b'*' => {
                i += 2;
                let mut depth = 1usize;
                while i < len && depth > 0 {
                    if bytes[i] == b'\n' {
                        line += 1;
                        i += 1;
                    } else if bytes[i] == b'/' && i + 1 < len && bytes[i + 1] == b'*' {
                        depth += 1;
                        i += 2;
                    } else if bytes[i] == b'*' && i + 1 < len && bytes[i + 1] == b'/' {
                        depth -= 1;
                        i += 2;
                    } else {
                        i += 1;
                    }
                }
            }
            // Raw string literal: r"...", r#"..."#, br#"..."#, cr#"..."#
            b'r' | b'b' | b'c' if looks_like_raw_string(bytes, i) => {
                mark_code(&mut has_code, line);
                let (next_i, end_line) = skip_raw_string(bytes, i, line, &mut has_code);
                i = next_i;
                line = end_line;
            }
            // Byte/C string literal `b"..."` / `c"..."`
            b'b' | b'c' if i + 1 < len && bytes[i + 1] == b'"' => {
                mark_code(&mut has_code, line);
                let (next_i, end_line) = skip_quoted_string(bytes, i + 1, line, &mut has_code);
                i = next_i;
                line = end_line;
            }
            // Normal string literal `"..."`
            b'"' => {
                mark_code(&mut has_code, line);
                let (next_i, end_line) = skip_quoted_string(bytes, i, line, &mut has_code);
                i = next_i;
                line = end_line;
            }
            // Char literal `'a'` / `'\''` vs lifetime `'a`
            b'\'' => {
                mark_code(&mut has_code, line);
                i = skip_char_or_tick(bytes, i);
            }
            // Attribute `#[...]` or `#![...]`
            b'#' => {
                mark_code(&mut has_code, line);
                let attr_start_line = line;
                let mut j = i + 1;
                let mut j_line = line;
                while j < len && matches!(bytes[j], b' ' | b'\t' | b'\r' | b'\n') {
                    if bytes[j] == b'\n' {
                        j_line += 1;
                    }
                    j += 1;
                }
                let is_inner = if j < len && bytes[j] == b'!' {
                    j += 1;
                    while j < len && matches!(bytes[j], b' ' | b'\t' | b'\r' | b'\n') {
                        if bytes[j] == b'\n' {
                            j_line += 1;
                        }
                        j += 1;
                    }
                    true
                } else {
                    false
                };
                if j < len && bytes[j] == b'[' {
                    let body_start = j + 1;
                    let mut attr_bracket_depth = 1usize;
                    j += 1;
                    mark_code(&mut has_code, j_line);
                    while j < len && attr_bracket_depth > 0 {
                        match bytes[j] {
                            b'\n' => {
                                j_line += 1;
                                j += 1;
                            }
                            b' ' | b'\t' | b'\r' => j += 1,
                            b'r' | b'b' | b'c' if looks_like_raw_string(bytes, j) => {
                                mark_code(&mut has_code, j_line);
                                let (nj, nl) = skip_raw_string(bytes, j, j_line, &mut has_code);
                                j = nj;
                                j_line = nl;
                            }
                            b'b' | b'c' if j + 1 < len && bytes[j + 1] == b'"' => {
                                mark_code(&mut has_code, j_line);
                                let (nj, nl) =
                                    skip_quoted_string(bytes, j + 1, j_line, &mut has_code);
                                j = nj;
                                j_line = nl;
                            }
                            b'"' => {
                                mark_code(&mut has_code, j_line);
                                let (nj, nl) = skip_quoted_string(bytes, j, j_line, &mut has_code);
                                j = nj;
                                j_line = nl;
                            }
                            b'\'' => {
                                mark_code(&mut has_code, j_line);
                                j = skip_char_or_tick(bytes, j);
                            }
                            b'/' if j + 1 < len && bytes[j + 1] == b'/' => {
                                j += 2;
                                while j < len && bytes[j] != b'\n' {
                                    j += 1;
                                }
                            }
                            b'/' if j + 1 < len && bytes[j + 1] == b'*' => {
                                j += 2;
                                let mut cdepth = 1usize;
                                while j < len && cdepth > 0 {
                                    if bytes[j] == b'\n' {
                                        j_line += 1;
                                        j += 1;
                                    } else if bytes[j] == b'/'
                                        && j + 1 < len
                                        && bytes[j + 1] == b'*'
                                    {
                                        cdepth += 1;
                                        j += 2;
                                    } else if bytes[j] == b'*'
                                        && j + 1 < len
                                        && bytes[j + 1] == b'/'
                                    {
                                        cdepth -= 1;
                                        j += 2;
                                    } else {
                                        j += 1;
                                    }
                                }
                            }
                            b'[' => {
                                mark_code(&mut has_code, j_line);
                                attr_bracket_depth += 1;
                                j += 1;
                            }
                            b']' => {
                                mark_code(&mut has_code, j_line);
                                attr_bracket_depth -= 1;
                                j += 1;
                            }
                            _ => {
                                mark_code(&mut has_code, j_line);
                                j += 1;
                            }
                        }
                    }
                    let body_end = j.saturating_sub(1);
                    if body_end >= body_start
                        && let Ok(body_str) = std::str::from_utf8(&bytes[body_start..body_end])
                        && is_test_attr_body(body_str)
                    {
                        if is_inner {
                            for flag in &mut test_lines {
                                *flag = true;
                            }
                        } else if active_test_block.is_none() && pending_test_attr.is_none() {
                            pending_test_attr = Some((attr_start_line, brace_depth));
                        }
                    }
                    i = j;
                    line = j_line;
                } else {
                    i += 1;
                }
            }
            b'(' => {
                mark_code(&mut has_code, line);
                paren_depth += 1;
                i += 1;
            }
            b')' => {
                mark_code(&mut has_code, line);
                paren_depth = paren_depth.saturating_sub(1);
                i += 1;
            }
            b'[' => {
                mark_code(&mut has_code, line);
                bracket_depth += 1;
                i += 1;
            }
            b']' => {
                mark_code(&mut has_code, line);
                bracket_depth = bracket_depth.saturating_sub(1);
                i += 1;
            }
            b'{' => {
                mark_code(&mut has_code, line);
                if let Some((start_line, target_depth)) = pending_test_attr
                    && brace_depth == target_depth
                    && paren_depth == 0
                    && bracket_depth == 0
                {
                    active_test_block = Some((start_line, target_depth));
                    pending_test_attr = None;
                }
                brace_depth += 1;
                i += 1;
            }
            b'}' => {
                mark_code(&mut has_code, line);
                brace_depth = brace_depth.saturating_sub(1);
                if let Some((start_line, target_depth)) = active_test_block
                    && brace_depth == target_depth
                {
                    let hi = (line + 1).min(test_lines.len());
                    for flag in &mut test_lines[start_line..hi] {
                        *flag = true;
                    }
                    active_test_block = None;
                }
                i += 1;
            }
            b';' => {
                mark_code(&mut has_code, line);
                if let Some((start_line, target_depth)) = pending_test_attr
                    && brace_depth == target_depth
                    && paren_depth == 0
                    && bracket_depth == 0
                {
                    let hi = (line + 1).min(test_lines.len());
                    for flag in &mut test_lines[start_line..hi] {
                        *flag = true;
                    }
                    pending_test_attr = None;
                }
                i += 1;
            }
            _ => {
                mark_code(&mut has_code, line);
                i += 1;
            }
        }
    }

    ScannedFile {
        total_lines: total_lines as u32,
        has_code,
        test_lines,
    }
}

fn looks_like_raw_string(bytes: &[u8], i: usize) -> bool {
    let mut k = i;
    if matches!(bytes[k], b'b' | b'c') {
        k += 1;
        if k >= bytes.len() || bytes[k] != b'r' {
            return false;
        }
    }
    if bytes[k] != b'r' {
        return false;
    }
    // Must not be part of an identifier (e.g. `bar#` or `for`).
    if i > 0 && (bytes[i - 1].is_ascii_alphanumeric() || bytes[i - 1] == b'_') {
        return false;
    }
    k += 1;
    while k < bytes.len() && bytes[k] == b'#' {
        k += 1;
    }
    k < bytes.len() && bytes[k] == b'"'
}

fn skip_raw_string(
    bytes: &[u8],
    i: usize,
    mut line: usize,
    has_code: &mut [bool],
) -> (usize, usize) {
    let mut k = i;
    if matches!(bytes[k], b'b' | b'c') {
        k += 1;
    }
    k += 1; // skip 'r'
    let mut hashes = 0usize;
    while k < bytes.len() && bytes[k] == b'#' {
        hashes += 1;
        k += 1;
    }
    k += 1; // skip opening '"'
    while k < bytes.len() {
        if bytes[k] == b'\n' {
            line += 1;
            if let Some(slot) = has_code.get_mut(line) {
                *slot = true;
            }
            k += 1;
        } else if bytes[k] == b'"' {
            let mut matched = 0usize;
            while matched < hashes
                && k + 1 + matched < bytes.len()
                && bytes[k + 1 + matched] == b'#'
            {
                matched += 1;
            }
            if matched == hashes {
                return (k + 1 + hashes, line);
            }
            k += 1;
        } else {
            k += 1;
        }
    }
    (k, line)
}

fn skip_quoted_string(
    bytes: &[u8],
    i: usize,
    mut line: usize,
    has_code: &mut [bool],
) -> (usize, usize) {
    let mut k = i + 1;
    while k < bytes.len() {
        match bytes[k] {
            b'\\' => {
                if k + 1 < bytes.len() {
                    if bytes[k + 1] == b'\n' {
                        line += 1;
                        if let Some(slot) = has_code.get_mut(line) {
                            *slot = true;
                        }
                    }
                    k += 2;
                } else {
                    k += 1;
                }
            }
            b'\n' => {
                line += 1;
                if let Some(slot) = has_code.get_mut(line) {
                    *slot = true;
                }
                k += 1;
            }
            b'"' => return (k + 1, line),
            _ => k += 1,
        }
    }
    (k, line)
}

fn skip_char_or_tick(bytes: &[u8], i: usize) -> usize {
    if i + 1 >= bytes.len() {
        return i + 1;
    }
    if bytes[i + 1] == b'\\' {
        // Escaped char literal like `'\''`, `'\n'`, `'\x7f'`, `'\u{1234}'`
        if i + 2 >= bytes.len() || bytes[i + 2] == b'\n' {
            return i + 1;
        }
        let mut k = i + 3;
        while k < bytes.len() && k < i + 14 {
            if bytes[k] == b'\'' {
                return k + 1;
            }
            if bytes[k] == b'\n' {
                break;
            }
            k += 1;
        }
        return i + 1;
    }
    // Single-character literal like `'a'`, `'{'`, `'λ'`
    if let Ok(rest) = std::str::from_utf8(&bytes[i + 1..])
        && let Some(ch) = rest.chars().next()
        && ch != '\n'
        && ch != '\''
    {
        let after = i + 1 + ch.len_utf8();
        if after < bytes.len() && bytes[after] == b'\'' {
            return after + 1;
        }
    }
    // Otherwise it's a lifetime / loop label (`'a`, `'static`, `'outer`).
    i + 1
}

/// Compute Sonar-style HIR `BodyMetrics` for a function or method body (`#240`).
pub(crate) fn compute_body_metrics<'tcx>(
    tcx: TyCtxt<'tcx>,
    local_def_id: LocalDefId,
    full_span: &SourceSpan,
    line_map: &FileLineMap,
) -> Option<BodyMetrics> {
    let hir_body = tcx.hir_maybe_body_owned_by(local_def_id)?;
    let mut calc = MetricsVisitor {
        tcx,
        cognitive: 0,
        cyclomatic: 1,
        max_nesting: 0,
        nesting: 0,
        charged_spans: BTreeSet::new(),
    };
    calc.visit_expr(hir_body.value);
    Some(BodyMetrics {
        sloc: line_map.count_prod_sloc(full_span),
        cognitive_complexity: calc.cognitive,
        cyclomatic_complexity: calc.cyclomatic,
        max_nesting: calc.max_nesting,
    })
}

fn span_key(span: Span) -> (u32, u32) {
    (span.lo().0, span.hi().0)
}

fn peel_drop_temps<'tcx>(mut expr: &'tcx hir::Expr<'tcx>) -> &'tcx hir::Expr<'tcx> {
    while let hir::ExprKind::DropTemps(inner) = expr.kind {
        expr = inner;
    }
    expr
}

struct MetricsVisitor<'tcx> {
    tcx: TyCtxt<'tcx>,
    cognitive: u32,
    cyclomatic: u32,
    max_nesting: u16,
    nesting: u16,
    charged_spans: BTreeSet<(u32, u32)>,
}

impl<'tcx> MetricsVisitor<'tcx> {
    fn try_charge(&mut self, span: Span) -> bool {
        !is_from_macro(span) && self.charged_spans.insert(span_key(span))
    }

    fn visit_at_nesting(&mut self, next_nesting: u16, f: impl FnOnce(&mut Self)) {
        let prev = self.nesting;
        self.nesting = next_nesting;
        f(self);
        self.nesting = prev;
    }

    fn visit_if(&mut self, expr: &'tcx hir::Expr<'tcx>, is_else_if: bool) {
        let hir::ExprKind::If(cond, then_e, opt_else) = expr.kind else {
            self.visit_expr(expr);
            return;
        };
        let user_node = self.try_charge(expr.span);
        if user_node {
            if is_else_if {
                self.cognitive += 1;
            } else {
                self.cognitive += 1 + u32::from(self.nesting);
            }
            self.cyclomatic += 1;
            self.max_nesting = self.max_nesting.max(self.nesting + 1);
        }

        // Condition evaluated at current nesting level.
        self.visit_expr(cond);

        let body_nesting = if user_node {
            self.nesting + 1
        } else {
            self.nesting
        };
        self.visit_at_nesting(body_nesting, |v| v.visit_expr(then_e));

        if let Some(else_raw) = opt_else {
            let else_e = peel_drop_temps(else_raw);
            if matches!(else_e.kind, hir::ExprKind::If(..)) {
                // `else if` stays at the SAME nesting level and scores flat +1.
                self.visit_if(else_e, true);
            } else {
                if self.try_charge(else_e.span) {
                    self.cognitive += 1;
                }
                self.visit_at_nesting(body_nesting, |v| v.visit_expr(else_e));
            }
        }
    }

    fn visit_bool_chain(&mut self, raw: &'tcx hir::Expr<'tcx>, parent_op: Option<hir::BinOpKind>) {
        let expr = peel_drop_temps(raw);
        if let hir::ExprKind::Binary(op, lhs, rhs) = expr.kind
            && matches!(op.node, hir::BinOpKind::And | hir::BinOpKind::Or)
        {
            if self.try_charge(expr.span) {
                self.cyclomatic += 1;
                if parent_op != Some(op.node) {
                    self.cognitive += 1;
                }
            }
            self.visit_bool_chain(lhs, Some(op.node));
            self.visit_bool_chain(rhs, Some(op.node));
            return;
        }
        self.visit_expr(expr);
    }

    fn visit_expr(&mut self, raw: &'tcx hir::Expr<'tcx>) {
        let expr = peel_drop_temps(raw);
        match expr.kind {
            hir::ExprKind::If(..) => {
                self.visit_if(expr, false);
            }
            hir::ExprKind::Match(scrut, arms, source) => match source {
                // `?` and `.await` desugars contribute +0 complexity and +0 nesting.
                // Visit ONLY `scrut` (skipping synthetic residual / polling loop arms).
                hir::MatchSource::TryDesugar(_) | hir::MatchSource::AwaitDesugar => {
                    self.visit_expr(scrut);
                }
                hir::MatchSource::ForLoopDesugar => {
                    self.visit_expr(scrut);
                    for arm in arms {
                        if let Some(guard) = arm.guard {
                            self.visit_expr(guard);
                        }
                        self.visit_expr(arm.body);
                    }
                }
                hir::MatchSource::Normal => {
                    let user_node = self.try_charge(expr.span);
                    if user_node {
                        self.cognitive += 1 + u32::from(self.nesting);
                        self.cyclomatic += arms.len().saturating_sub(1) as u32;
                        self.max_nesting = self.max_nesting.max(self.nesting + 1);
                    }
                    self.visit_expr(scrut);
                    let arm_nesting = if user_node {
                        self.nesting + 1
                    } else {
                        self.nesting
                    };
                    self.visit_at_nesting(arm_nesting, |v| {
                        for arm in arms {
                            if let Some(guard) = arm.guard {
                                if v.try_charge(guard.span) {
                                    v.cognitive += 1;
                                    v.cyclomatic += 1;
                                }
                                v.visit_expr(guard);
                            }
                            v.visit_expr(arm.body);
                        }
                    });
                }
                _ => {
                    self.visit_expr(scrut);
                    for arm in arms {
                        if let Some(guard) = arm.guard {
                            self.visit_expr(guard);
                        }
                        self.visit_expr(arm.body);
                    }
                }
            },
            hir::ExprKind::Loop(block, _label, source, _span) => {
                let user_node = self.try_charge(expr.span);
                if user_node {
                    self.cognitive += 1 + u32::from(self.nesting);
                    self.cyclomatic += 1;
                    self.max_nesting = self.max_nesting.max(self.nesting + 1);
                }
                let body_nesting = if user_node {
                    self.nesting + 1
                } else {
                    self.nesting
                };
                if source == hir::LoopSource::While
                    && block.stmts.is_empty()
                    && let Some(tail) = block.expr
                    && let hir::ExprKind::If(cond, then_e, _else_break) = peel_drop_temps(tail).kind
                {
                    // `while cond { body }` desugars to `loop { if cond { body } else { break } }`.
                    self.visit_expr(cond);
                    self.visit_at_nesting(body_nesting, |v| v.visit_expr(then_e));
                } else {
                    self.visit_at_nesting(body_nesting, |v| hir_visit::walk_block(v, block));
                }
            }
            hir::ExprKind::Binary(op, _, _)
                if matches!(op.node, hir::BinOpKind::And | hir::BinOpKind::Or) =>
            {
                self.visit_bool_chain(expr, None);
            }
            hir::ExprKind::Closure(closure) => {
                let is_async_fn_wrapper = matches!(
                    closure.kind,
                    hir::ClosureKind::Coroutine(hir::CoroutineKind::Desugared(
                        _,
                        hir::CoroutineSource::Fn
                    ))
                );
                let inner_nesting = if is_async_fn_wrapper {
                    self.nesting
                } else {
                    self.nesting + 1
                };
                let nested_body = self.tcx.hir_body(closure.body);
                self.visit_at_nesting(inner_nesting, |v| v.visit_expr(nested_body.value));
            }
            hir::ExprKind::Break(dest, val) => {
                if dest.label.is_some()
                    && !expr.span.from_expansion()
                    && self.charged_spans.insert(span_key(expr.span))
                {
                    self.cognitive += 1;
                }
                if let Some(v) = val {
                    self.visit_expr(v);
                }
            }
            hir::ExprKind::Continue(dest) => {
                if dest.label.is_some()
                    && !expr.span.from_expansion()
                    && self.charged_spans.insert(span_key(expr.span))
                {
                    self.cognitive += 1;
                }
            }
            _ => hir_visit::walk_expr(self, expr),
        }
    }
}

impl<'tcx> hir_visit::Visitor<'tcx> for MetricsVisitor<'tcx> {
    fn visit_expr(&mut self, expr: &'tcx hir::Expr<'tcx>) {
        MetricsVisitor::visit_expr(self, expr);
    }

    fn visit_stmt(&mut self, stmt: &'tcx hir::Stmt<'tcx>) {
        match stmt.kind {
            hir::StmtKind::Let(local) => {
                if let Some(init) = local.init {
                    self.visit_expr(init);
                }
                if let Some(els) = local.els {
                    let user_node = self.try_charge(els.span);
                    if user_node {
                        self.cognitive += 1;
                        self.cyclomatic += 1;
                        self.max_nesting = self.max_nesting.max(self.nesting + 1);
                    }
                    let els_nesting = if user_node {
                        self.nesting + 1
                    } else {
                        self.nesting
                    };
                    self.visit_at_nesting(els_nesting, |v| hir_visit::walk_block(v, els));
                }
            }
            // Nested `fn`/`struct`/`impl` items have their own MIR/HIR entries.
            hir::StmtKind::Item(_) => {}
            _ => hir_visit::walk_stmt(self, stmt),
        }
    }

    // Closures are walked explicitly in `ExprKind::Closure` at `nesting + 1`.
    fn visit_nested_body(&mut self, _id: hir::BodyId) {}
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lexical_scanner_separates_prod_and_cfg_test_sloc() {
        let src = r#"// header comment
/// doc comment
pub fn prod_one(x: u32) -> u32 {
    /* inline block
       comment */
    x + 1
}

#[cfg(not(test))]
pub fn prod_only() -> &'static str {
    "contains } brace in string"
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_a() {
        assert_eq!(prod_one(1), 2);
    }
}
"#;
        let scanned = scan_rust_source(src);
        let prod = scanned
            .has_code
            .iter()
            .zip(scanned.test_lines.iter())
            .filter(|&(&c, &t)| c && !t)
            .count();
        let test = scanned
            .has_code
            .iter()
            .zip(scanned.test_lines.iter())
            .filter(|&(&c, &t)| c && t)
            .count();
        // prod lines: `pub fn prod_one...`, `x + 1`, `}`, `#[cfg(not(test))]`, `pub fn prod_only...`, `"contains..."`, `}` = 7
        assert_eq!(prod, 7, "unexpected prod_sloc: {prod}");
        // test lines: `#[cfg(test)]`, `mod tests {`, `use super::*;`, `#[test]`, `fn test_a() {`, `assert_eq!...`, `}`, `}` = 8
        assert_eq!(test, 8, "unexpected test_sloc: {test}");
    }

    #[test]
    fn lexical_scanner_handles_inner_cfg_test_and_external_mod() {
        let src = "#![cfg(test)]\npub fn helper() {}\n";
        let s = scan_rust_source(src);
        assert!(s.test_lines.iter().all(|&t| t));

        let src2 = "pub fn a() {}\n#[cfg(test)]\nmod tests;\n";
        let s2 = scan_rust_source(src2);
        assert_eq!(s2.test_lines, vec![false, true, true]);
    }

    #[test]
    fn lexical_scanner_handles_array_sig_raw_attr_strings_and_escaped_quotes() {
        let src = r##"#[doc = r#"example "quoted" ] { "#]
#[allow(unused)]
pub fn prod_with_quote() -> char {
    '\''
}

#[cfg(test)]
fn helper(buf: &[u8; 32]) -> [u8; 4] {
    [buf[0], buf[1], buf[2], buf[3]]
}

#[tokio::test(flavor = "multi_thread")]
async fn async_test() {
    let _ = prod_with_quote();
}
"##;
        let s = scan_rust_source(src);
        let prod = s
            .has_code
            .iter()
            .zip(s.test_lines.iter())
            .filter(|&(&c, &t)| c && !t)
            .count();
        let test = s
            .has_code
            .iter()
            .zip(s.test_lines.iter())
            .filter(|&(&c, &t)| c && t)
            .count();
        // prod lines: #[doc...], #[allow...], pub fn..., '\'', } = 5
        assert_eq!(
            prod, 5,
            "unexpected prod_sloc: {prod}, test_lines={:?}",
            s.test_lines
        );
        // test lines: #[cfg(test)], fn helper..., [...], }, #[tokio::test...], async fn..., let _..., } = 8
        assert_eq!(
            test, 8,
            "unexpected test_sloc: {test}, test_lines={:?}",
            s.test_lines
        );
    }
}
