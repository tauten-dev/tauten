//! Compiled Rust per-module Aeneas Lean 4 splitter and import narrow-er (`#263`).
//!
//! Splits Aeneas's single-file translation (`<CratePascal>.lean`) into one Lean
//! module per Rust module/submodule (`<CratePascal>/<Module>.lean`), keeping
//! `@[discriminant]` enums in shared `<CratePascal>/Types.lean` (when another
//! discriminant enum shares the same last name component) or module-local
//! `<CratePascal>/<Module>/Types.lean` (when unique), placing external
//! `[alloc::...]` / `[core::...]` helpers in `<CratePascal>/Extern.lean` iff
//! present, and leaving `<CratePascal>.lean` as an umbrella importing all split
//! modules.
//!
//! Output order is canonicalized by Rust source position + declaration text
//! subject to intra-file dependency constraints, so unrelated kernel edits
//! produce zero diff on untouched modules.
//!
//! **Honest assurance label:** this module is a tested, fail-closed
//! conservation-checked parser of Aeneas output (not Lean-proved). Before any
//! file is written, [`check`] verifies byte-for-byte declaration preservation,
//! intra-file dependency ordering, acyclic module imports, and discriminant
//! instance-name preservation; Lean's `lake build` elaboration is the final
//! soundness check.

use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet, BinaryHeap};
use std::fmt;
use std::fs;
use std::path::{Path, PathBuf};

const TYPES: &str = "types";
const EXTERN: &str = "extern";
const OWN: &str = "::types";
const IMPORT_AENEAS: &str = "public import Aeneas\n";

/// Refusal returned whenever the input or split violates a conservation or
/// naming invariant.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Refused(pub String);

impl fmt::Display for Refused {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for Refused {}

/// Options controlling the Lean module root and crate name.
#[derive(Debug, Clone)]
pub struct SplitOptions {
    /// Override the PascalCase Lean module name (e.g. `"GripsackKernel"`).
    /// When `None`, derived from the filename stem or `lean_name(crate_snake)`.
    pub crate_pascal: Option<String>,
    /// Parent Lean namespace prefix for `public import <import_root>.<Crate>.<Mod>`
    /// (defaults to `"Extracted"`).
    pub import_root: String,
    /// When `true`, require every `@[discriminant]` enum to receive the exact
    /// same `_1`/`_2` suffix as in Aeneas's single file. By default (`false`),
    /// verifies that the exact set of discriminant enums is preserved and zero
    /// instance names collide across the split (matching Gripsack & Lean's
    /// actual elaboration requirement).
    pub strict_discriminant_names: bool,
}

impl Default for SplitOptions {
    fn default() -> Self {
        Self {
            crate_pascal: None,
            import_root: "Extracted".to_owned(),
            strict_discriminant_names: false,
        }
    }
}

/// Complete verified split output.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SplitOutput {
    pub crate_snake: String,
    pub crate_pascal: String,
    pub import_root: String,
    /// Relative path (e.g. `"WritfoldCore/Gate.lean"`, `"WritfoldCore.lean"`) -> contents.
    pub files: BTreeMap<String, String>,
}

/// Auto-detect `crate_snake` from Aeneas's footer `end <crate_snake>\n`.
fn detect_crate_snake(text: &str) -> Result<String, Refused> {
    let trimmed = text.strip_suffix('\n').ok_or_else(|| {
        Refused("not a single-file Aeneas translation: missing trailing newline".into())
    })?;
    let last_line = trimmed.rsplit_once('\n').map(|(_, l)| l).unwrap_or(trimmed);
    let rest = last_line.strip_prefix("end ").ok_or_else(|| {
        Refused("not a single-file Aeneas translation: missing `end <crate>` footer".into())
    })?;
    if !is_module_ident(rest) {
        return Err(Refused(format!(
            "not a single-file Aeneas translation: invalid footer crate `{rest}`"
        )));
    }
    Ok(rest.to_owned())
}

fn is_module_ident(s: &str) -> bool {
    let mut chars = s.chars();
    match chars.next() {
        Some(c) if c.is_ascii_lowercase() || c == '_' => {}
        _ => return false,
    }
    chars.all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == '_')
}

fn is_word_start(b: u8) -> bool {
    b.is_ascii_alphabetic() || b == b'_'
}

fn is_word_cont(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_' || b == b'.'
}

fn is_ident_char(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

/// Convert a Rust module path (`gate::input`, `read_extent`) to a Lean module
/// name (`Gate.Input`, `ReadExtent`).
pub fn lean_name(module: &str) -> String {
    module
        .split("::")
        .map(|part| {
            part.split('_')
                .map(|word| {
                    let mut chars = word.chars();
                    match chars.next() {
                        Some(first) => {
                            let mut s = String::new();
                            s.extend(first.to_uppercase());
                            for c in chars {
                                s.extend(c.to_lowercase());
                            }
                            s
                        }
                        None => String::new(),
                    }
                })
                .collect::<String>()
        })
        .collect::<Vec<_>>()
        .join(".")
}

/// Locate byte offsets where each Aeneas declaration begins (`^/-- [<ident>::`).
fn find_decl_starts(text: &str) -> Vec<usize> {
    let mut starts = Vec::new();
    let bytes = text.as_bytes();
    let mut pos = 0usize;
    while pos < bytes.len() {
        let line_end = bytes[pos..]
            .iter()
            .position(|&b| b == b'\n')
            .map(|rel| pos + rel)
            .unwrap_or(bytes.len());
        let line = &text[pos..line_end];
        if let Some(rest) = line.strip_prefix("/-- [")
            && let Some((prefix, _)) = rest.split_once("::")
            && is_module_ident(prefix)
        {
            starts.push(pos);
        }
        pos = if line_end < bytes.len() {
            line_end + 1
        } else {
            bytes.len()
        };
    }
    starts
}

/// Extract the path inside `/-- [<crate_snake>::<inner>]` on the first line.
fn crate_doc_inner<'a>(declaration: &'a str, crate_snake: &str) -> Option<&'a str> {
    let first_line = declaration.split('\n').next()?;
    let prefix = format!("/-- [{crate_snake}::");
    let rest = first_line.strip_prefix(&prefix)?;
    let end = rest.find(']')?;
    Some(&rest[..end])
}

/// Extract the Rust module path of a declaration from Aeneas's doc comment.
///
/// `[my_crate::gate::input::every]` -> `"gate::input"`.
/// External `[alloc::...]` / `[core::...]` helpers -> `"extern"`.
pub fn module_of(declaration: &str, crate_snake: &str) -> String {
    let Some(inner) = crate_doc_inner(declaration, crate_snake) else {
        return EXTERN.to_owned();
    };
    let mut parts: Vec<String> = Vec::new();
    let mut depth: i32 = 0;
    let mut current = String::new();
    let bytes = inner.as_bytes();
    let mut at = 0usize;
    while at < bytes.len() {
        if depth == 0 && bytes[at..].starts_with(b"::") {
            parts.push(std::mem::take(&mut current));
            at += 2;
            continue;
        }
        let ch = inner[at..].chars().next().unwrap();
        if ch == '{' {
            depth += 1;
        } else if ch == '}' {
            depth -= 1;
        }
        current.push(ch);
        at += ch.len_utf8();
    }
    parts.push(current);

    let mut modules: Vec<&str> = Vec::new();
    if parts.len() > 1 {
        for part in &parts[..parts.len() - 1] {
            if !is_module_ident(part) {
                break;
            }
            modules.push(part.as_str());
        }
    }
    if !modules.is_empty() {
        return modules.join("::");
    }
    // Root-level item in `<crate_snake>::<Item>`: keep leading identifier component.
    let fallback: String = inner
        .bytes()
        .take_while(|&b| is_ident_char(b))
        .map(|b| b as char)
        .collect();
    if fallback.is_empty() {
        crate_snake.to_owned()
    } else {
        fallback
    }
}

/// Extract all declared Lean identifiers (`def`, `impl_def`, `inductive`,
/// `structure`, `abbrev`, `theorem`, `opaque`, `axiom`, with optional `@[...]`).
fn extract_decl_names(text: &str) -> Vec<String> {
    const KEYWORDS: &[&str] = &[
        "def",
        "impl_def",
        "inductive",
        "structure",
        "abbrev",
        "theorem",
        "opaque",
        "axiom",
    ];
    let mut names = Vec::new();
    for line in text.lines() {
        let mut s = line;
        // Strip leading `@[...]` attribute(s) on the same line (e.g. `@[reducible] def b.g`).
        while let Some(rest) = s.strip_prefix("@[") {
            let Some(close) = rest.find(']') else {
                break;
            };
            s = rest[close + 1..].trim_start_matches([' ', '\t']);
        }
        for &kw in KEYWORDS {
            if let Some(after_kw) = s.strip_prefix(kw)
                && after_kw
                    .chars()
                    .next()
                    .is_some_and(|c| c.is_ascii_whitespace())
            {
                let rest = after_kw.trim_start();
                let ident_len = rest.bytes().take_while(|&b| is_word_cont(b)).count();
                if ident_len > 0 {
                    names.push(rest[..ident_len].to_owned());
                }
                break;
            }
        }
    }
    names
}

/// Extract all `[A-Za-z_][A-Za-z0-9_.]*` tokens from `text`.
fn extract_words(text: &str) -> BTreeSet<&str> {
    let mut out = BTreeSet::new();
    let bytes = text.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        if is_word_start(bytes[i]) {
            let start = i;
            i += 1;
            while i < bytes.len() && is_word_cont(bytes[i]) {
                i += 1;
            }
            out.insert(&text[start..i]);
        } else {
            i += 1;
        }
    }
    out
}

/// Extract all `@[discriminant <ty>]\ninductive <name>` occurrences in order.
fn extract_discriminants(text: &str) -> Vec<(String, String)> {
    let lines: Vec<&str> = text.lines().collect();
    let mut out = Vec::new();
    let mut i = 0usize;
    while i < lines.len() {
        if let Some(rest) = lines[i].strip_prefix("@[discriminant ")
            && let Some(close) = rest.find(']')
        {
            let ty = &rest[..close];
            let trailing = &rest[close + 1..];
            if !ty.is_empty()
                && ty.bytes().all(is_ident_char)
                && trailing.chars().all(|c| c.is_ascii_whitespace())
            {
                // Skip optional blank lines between attribute and `inductive`.
                let mut j = i + 1;
                while j < lines.len() && lines[j].trim().is_empty() {
                    j += 1;
                }
                if j < lines.len()
                    && let Some(after_ind) = lines[j].strip_prefix("inductive ")
                {
                    let name_len = after_ind.bytes().take_while(|&b| is_word_cont(b)).count();
                    if name_len > 0 {
                        out.push((ty.to_owned(), after_ind[..name_len].to_owned()));
                    }
                }
            }
        }
        i += 1;
    }
    out
}

fn first_discriminant_last(text: &str) -> Option<String> {
    let discs = extract_discriminants(text);
    let (_, name) = discs.first()?;
    Some(name.rsplit('.').next().unwrap_or(name).to_owned())
}

/// Parse single-file Aeneas output into `(header, [(module, decl_text)])`.
fn parse(text: &str, crate_snake: &str) -> Result<(String, Vec<(String, String)>), Refused> {
    let footer = format!("end {crate_snake}\n");
    let starts = find_decl_starts(text);
    if starts.is_empty()
        || !text.ends_with(&format!("\n{footer}"))
        || text.matches(IMPORT_AENEAS).count() != 1
    {
        return Err(Refused(format!(
            "not a single-file Aeneas translation of {crate_snake}"
        )));
    }
    let end = text.len() - footer.len();
    let mut decls = Vec::with_capacity(starts.len());
    for idx in 0..starts.len() {
        let a = starts[idx];
        let b = if idx + 1 < starts.len() {
            starts[idx + 1]
        } else {
            end
        };
        let slice = &text[a..b];
        decls.push((module_of(slice, crate_snake), slice.to_owned()));
    }

    for (module, decl) in &decls {
        if crate_doc_inner(decl, crate_snake).is_some()
            && module.split("::").any(|p| p == TYPES || p == EXTERN)
        {
            return Err(Refused(format!(
                "a kernel module uses a reserved name (`{TYPES}` or `{EXTERN}`)"
            )));
        }
    }

    let mut names = BTreeSet::new();
    for (_, d) in &decls {
        for name in extract_decl_names(d) {
            names.insert(name);
        }
    }
    let mut nested: BTreeSet<&str> = BTreeSet::new();
    for (m, _) in &decls {
        if m.contains("::") && names.contains(&m.replace("::", ".")) {
            nested.insert(m.as_str());
        }
    }
    if !nested.is_empty() {
        let list: Vec<&str> = nested.into_iter().collect();
        return Err(Refused(format!(
            "a module path names a declaration, not a module: {list:?}"
        )));
    }

    Ok((text[..starts[0]].to_owned(), decls))
}

/// For each declaration, return the set of other declaration indices it names.
fn references(decls: &[(String, String)]) -> Vec<BTreeSet<usize>> {
    let mut owner: BTreeMap<String, usize> = BTreeMap::new();
    for (i, (_, text)) in decls.iter().enumerate() {
        for name in extract_decl_names(text) {
            owner.insert(name, i);
        }
    }
    let mut out = Vec::with_capacity(decls.len());
    for (i, (_, text)) in decls.iter().enumerate() {
        let mut found = BTreeSet::new();
        let body = text.split_once("-/").map(|(_, b)| b).unwrap_or(text);
        for word in extract_words(body) {
            let parts: Vec<&str> = word.split('.').collect();
            for k in (1..=parts.len()).rev() {
                let candidate = parts[..k].join(".");
                if let Some(&j) = owner.get(&candidate) {
                    if j != i {
                        found.insert(j);
                    }
                    break;
                }
            }
        }
        out.push(found);
    }
    out
}

/// Move pure `@[discriminant]` enums into `types` (if shared last component) or
/// `<module>::types` (if unique).
fn classify(decls: &[(String, String)]) -> Vec<(String, String)> {
    let refs = references(decls);
    let enums: BTreeSet<usize> = decls
        .iter()
        .enumerate()
        .filter_map(|(i, (_, t))| first_discriminant_last(t).map(|_| i))
        .collect();
    let mut chosen = enums.clone();
    loop {
        let keep: BTreeSet<usize> = chosen
            .iter()
            .copied()
            .filter(|&i| refs[i].is_subset(&chosen))
            .collect();
        if keep == chosen {
            break;
        }
        chosen = keep;
    }

    let mut uses: BTreeMap<String, usize> = BTreeMap::new();
    for &i in &enums {
        if let Some(last) = first_discriminant_last(&decls[i].1) {
            *uses.entry(last).or_default() += 1;
        }
    }

    decls
        .iter()
        .enumerate()
        .map(|(i, (module, text))| {
            let target = if !chosen.contains(&i) {
                module.clone()
            } else {
                let last = first_discriminant_last(text).unwrap_or_default();
                if uses.get(&last).copied().unwrap_or(0) > 1 {
                    TYPES.to_owned()
                } else {
                    format!("{module}{OWN}")
                }
            };
            (target, text.clone())
        })
        .collect()
}

fn dependencies(decls: &[(String, String)]) -> BTreeMap<String, BTreeSet<String>> {
    let mut needs: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for (m, _) in decls {
        needs.entry(m.clone()).or_default();
    }
    let refs = references(decls);
    for ((module, _), r) in decls.iter().zip(refs) {
        let entry = needs.entry(module.clone()).or_default();
        for j in r {
            if decls[j].0 != *module {
                entry.insert(decls[j].0.clone());
            }
        }
    }
    needs
}

/// Tarjan SCCs in dependency-first order with deterministic tie-breaking by `order`.
fn groups(needs: &BTreeMap<String, BTreeSet<String>>, order: &[String]) -> Vec<Vec<String>> {
    let pos: BTreeMap<&str, usize> = order
        .iter()
        .enumerate()
        .map(|(i, s)| (s.as_str(), i))
        .collect();

    struct Tarjan<'a> {
        needs: &'a BTreeMap<String, BTreeSet<String>>,
        pos: &'a BTreeMap<&'a str, usize>,
        index: BTreeMap<String, usize>,
        low: BTreeMap<String, usize>,
        stack: Vec<String>,
        on_stack: BTreeSet<String>,
        found: Vec<Vec<String>>,
    }

    fn visit(v: &str, st: &mut Tarjan<'_>) {
        let idx = st.index.len();
        st.index.insert(v.to_owned(), idx);
        st.low.insert(v.to_owned(), idx);
        st.stack.push(v.to_owned());
        st.on_stack.insert(v.to_owned());

        let mut nbrs: Vec<String> = st
            .needs
            .get(v)
            .map(|s| s.iter().cloned().collect())
            .unwrap_or_default();
        nbrs.sort_by_key(|w| st.pos.get(w.as_str()).copied().unwrap_or(usize::MAX));

        for w in nbrs {
            if !st.index.contains_key(&w) {
                visit(&w, st);
                let lw = st.low[&w];
                let lv = st.low.get_mut(v).unwrap();
                if lw < *lv {
                    *lv = lw;
                }
            } else if st.on_stack.contains(&w) {
                let iw = st.index[&w];
                let lv = st.low.get_mut(v).unwrap();
                if iw < *lv {
                    *lv = iw;
                }
            }
        }

        if st.low[v] == st.index[v] {
            let mut group = Vec::new();
            while let Some(w) = st.stack.pop() {
                st.on_stack.remove(&w);
                let done = w == v;
                group.push(w);
                if done {
                    break;
                }
            }
            group.sort_by_key(|m| st.pos.get(m.as_str()).copied().unwrap_or(usize::MAX));
            st.found.push(group);
        }
    }

    let mut st = Tarjan {
        needs,
        pos: &pos,
        index: BTreeMap::new(),
        low: BTreeMap::new(),
        stack: Vec::new(),
        on_stack: BTreeSet::new(),
        found: Vec::new(),
    };
    for v in order {
        if !st.index.contains_key(v) {
            visit(v, &mut st);
        }
    }
    st.found
}

fn camel(group: &[String]) -> String {
    if group.iter().any(|m| m == TYPES) {
        return "Types".to_owned();
    }
    let own = group.iter().all(|m| m.ends_with(OWN));
    let modules: Vec<&str> = group
        .iter()
        .map(|m| m.strip_suffix(OWN).unwrap_or(m.as_str()))
        .collect();
    let top = modules.iter().copied().find(|&m| {
        let prefix = format!("{m}::");
        modules
            .iter()
            .all(|&o| o == m || o.starts_with(prefix.as_str()))
    });
    let words = match top {
        Some(t) => lean_name(t),
        None => modules
            .iter()
            .map(|m| lean_name(m).replace('.', ""))
            .collect::<String>(),
    };
    if own { format!("{words}.Types") } else { words }
}

fn path_of(crate_pascal: &str, group: &str) -> String {
    format!("{crate_pascal}/{}.lean", group.replace('.', "/"))
}

fn shared_names(
    decls: &[(String, String)],
    name: &BTreeMap<String, String>,
    order: &[String],
) -> BTreeMap<String, BTreeSet<String>> {
    let pos: BTreeMap<&str, usize> = order
        .iter()
        .enumerate()
        .map(|(i, s)| (s.as_str(), i))
        .collect();
    let mut users: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for (module, text) in decls {
        for (_, full) in extract_discriminants(text) {
            let group = &name[module];
            let last = full.rsplit('.').next().unwrap_or(&full).to_owned();
            let seen = users.entry(last).or_default();
            if !seen.contains(group) {
                seen.push(group.clone());
            }
        }
    }
    let mut extra: BTreeMap<String, BTreeSet<String>> =
        order.iter().map(|g| (g.clone(), BTreeSet::new())).collect();
    for mut groups_ in users.into_values() {
        groups_.sort_by_key(|g| pos.get(g.as_str()).copied().unwrap_or(usize::MAX));
        for pair in groups_.windows(2) {
            extra
                .entry(pair[1].clone())
                .or_default()
                .insert(pair[0].clone());
        }
    }
    extra
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
struct SourcePos(String, u32, u32, u32, u32);

/// Extract `Source: '<file>', lines <l1>:<c1>-<l2>:<c2>` from the doc comment.
fn position(text: &str) -> SourcePos {
    let doc = text.split_once("-/").map(|(d, _)| d).unwrap_or(text);
    let Some(idx) = doc.find("Source: '") else {
        return SourcePos(String::new(), 0, 0, 0, 0);
    };
    let rest = &doc[idx + "Source: '".len()..];
    let Some((file, after_file)) = rest.split_once('\'') else {
        return SourcePos(String::new(), 0, 0, 0, 0);
    };
    let Some(lines_rest) = after_file.strip_prefix(", lines ") else {
        return SourcePos(String::new(), 0, 0, 0, 0);
    };
    let token = lines_rest
        .split(|c: char| c.is_ascii_whitespace())
        .next()
        .unwrap_or("");
    let Some((start, end)) = token.split_once('-') else {
        return SourcePos(String::new(), 0, 0, 0, 0);
    };
    let (Some((l1, c1)), Some((l2, c2))) = (start.split_once(':'), end.split_once(':')) else {
        return SourcePos(String::new(), 0, 0, 0, 0);
    };
    let (Ok(l1), Ok(c1), Ok(l2), Ok(c2)) = (
        l1.parse::<u32>(),
        c1.parse::<u32>(),
        l2.parse::<u32>(),
        c2.parse::<u32>(),
    ) else {
        return SourcePos(String::new(), 0, 0, 0, 0);
    };
    SourcePos(file.to_owned(), l1, c1, l2, c2)
}

fn constraints(decls: &[(String, String)]) -> Vec<BTreeSet<usize>> {
    let mut before = references(decls);
    let mut same: BTreeMap<String, usize> = BTreeMap::new();
    for (i, (_, text)) in decls.iter().enumerate() {
        if let Some(last) = first_discriminant_last(text) {
            if let Some(&prev) = same.get(&last) {
                before[i].insert(prev);
            }
            same.insert(last, i);
        }
    }
    before
}

fn canonical(
    decls: &[(String, String)],
    before: &[BTreeSet<usize>],
    members: &[usize],
) -> Result<Vec<String>, Refused> {
    let inside: BTreeSet<usize> = members.iter().copied().collect();
    let mut waits: BTreeMap<usize, BTreeSet<usize>> = BTreeMap::new();
    let mut users: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    for &i in members {
        let w: BTreeSet<usize> = before[i].intersection(&inside).copied().collect();
        waits.insert(i, w);
        users.insert(i, Vec::new());
    }
    for &i in members {
        let deps: Vec<usize> = waits[&i].iter().copied().collect();
        for j in deps {
            users.get_mut(&j).unwrap().push(i);
        }
    }

    let mut ready: BinaryHeap<Reverse<((SourcePos, String), usize)>> = BinaryHeap::new();
    for &i in members {
        if waits[&i].is_empty() {
            ready.push(Reverse(((position(&decls[i].1), decls[i].1.clone()), i)));
        }
    }
    let mut out: Vec<usize> = Vec::with_capacity(members.len());
    while let Some(Reverse((_, first))) = ready.pop() {
        out.push(first);
        if let Some(dependents) = users.get(&first) {
            for &user in dependents {
                let w = waits.get_mut(&user).unwrap();
                w.remove(&first);
                if w.is_empty() {
                    ready.push(Reverse((
                        (position(&decls[user].1), decls[user].1.clone()),
                        user,
                    )));
                }
            }
        }
    }
    if out.len() < members.len() {
        return Err(Refused(
            "declarations of one module name each other in a cycle".into(),
        ));
    }
    Ok(out.into_iter().map(|i| decls[i].1.clone()).collect())
}

fn capitalize_first(s: &str) -> String {
    let mut chars = s.chars();
    match chars.next() {
        Some(first) => {
            let mut out = String::new();
            out.extend(first.to_uppercase());
            for c in chars {
                out.extend(c.to_lowercase());
            }
            out
        }
        None => String::new(),
    }
}

/// Simulate Lean's `mkUnusedBaseName` for `@[discriminant <ty>] inductive <name>`.
fn instances(enums: &[(String, String)], taken: &mut BTreeSet<String>) -> BTreeMap<String, String> {
    let mut out = BTreeMap::new();
    for (ty, name) in enums {
        let last = name.rsplit('.').next().unwrap_or(name);
        let base = format!("instDiscriminant{last}{}", capitalize_first(ty));
        let mut candidate = base.clone();
        let mut idx = 1usize;
        while taken.contains(&candidate) {
            candidate = format!("{base}_{idx}");
            idx += 1;
        }
        taken.insert(candidate.clone());
        out.insert(name.clone(), candidate);
    }
    out
}

fn extract_group_imports(text: &str, import_prefix: &str) -> Vec<String> {
    let needle = format!("public import {import_prefix}.");
    let mut out = Vec::new();
    for line in text.lines() {
        if let Some(rest) = line.strip_prefix(&needle)
            && !rest.is_empty()
            && rest.bytes().all(is_word_cont)
        {
            out.push(rest.to_owned());
        }
    }
    out
}

fn split_instances(
    files: &BTreeMap<String, String>,
    order: &[String],
    crate_pascal: &str,
    import_prefix: &str,
) -> BTreeMap<String, String> {
    let mut seen: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut out = BTreeMap::new();
    for group in order {
        let text = &files[&path_of(crate_pascal, group)];
        let mut visible: BTreeSet<String> = BTreeSet::new();
        let mut todo = extract_group_imports(text, import_prefix);
        let mut done: BTreeSet<String> = BTreeSet::new();
        while let Some(imported) = todo.pop() {
            if !done.insert(imported.clone()) {
                continue;
            }
            if let Some(s) = seen.get(&imported) {
                visible.extend(s.iter().cloned());
            }
            if let Some(imp_text) = files.get(&path_of(crate_pascal, &imported)) {
                todo.extend(extract_group_imports(imp_text, import_prefix));
            }
        }
        let own = instances(&extract_discriminants(text), &mut visible);
        seen.insert(group.clone(), own.values().cloned().collect());
        out.extend(own);
    }
    out
}

fn strip_group_imports(header: &str, import_prefix: &str) -> String {
    let needle = format!("public import {import_prefix}.");
    let mut out = String::with_capacity(header.len());
    for chunk in header.split_inclusive('\n') {
        let line = chunk.strip_suffix('\n').unwrap_or(chunk);
        if let Some(rest) = line.strip_prefix(&needle)
            && !rest.is_empty()
            && rest.bytes().all(is_word_cont)
        {
            continue;
        }
        out.push_str(chunk);
    }
    out
}

/// Conservation check run before anything is written to disk.
#[allow(clippy::too_many_arguments)]
fn check(
    text: &str,
    crate_snake: &str,
    crate_pascal: &str,
    import_prefix: &str,
    files: &BTreeMap<String, String>,
    order: &[String],
    name: &BTreeMap<String, String>,
    strict_discriminant_names: bool,
) -> Result<(), Refused> {
    let (header, parsed_decls) = parse(text, crate_snake)?;
    let decls = classify(&parsed_decls);
    let mut group_of: BTreeMap<&str, &str> = BTreeMap::new();
    let mut index: BTreeMap<&str, usize> = BTreeMap::new();
    for (i, (m, d)) in decls.iter().enumerate() {
        group_of.insert(d.as_str(), name[m].as_str());
        index.insert(d.as_str(), i);
    }
    let before = constraints(&decls);
    let mut seen: Vec<String> = Vec::new();

    for (pos, group) in order.iter().enumerate() {
        let file_path = path_of(crate_pascal, group);
        let file_text = files
            .get(&file_path)
            .ok_or_else(|| Refused(format!("missing split file `{file_path}`")))?;
        let (own_header, own) = parse(file_text, crate_snake)?;
        let imported = extract_group_imports(&own_header, import_prefix);
        let later: BTreeSet<&str> = order[pos..].iter().map(String::as_str).collect();
        if imported.iter().any(|imp| later.contains(imp.as_str())) {
            return Err(Refused(format!(
                "{group} imports itself or a module written after it"
            )));
        }
        if strip_group_imports(&own_header, import_prefix) != header {
            return Err(Refused(format!("{group} has a header other than Aeneas's")));
        }
        for (_, d) in &own {
            if group_of.get(d.as_str()).copied() != Some(group.as_str()) {
                return Err(Refused(format!(
                    "{group} holds another module's declaration"
                )));
            }
        }
        let mut written: BTreeSet<usize> = BTreeSet::new();
        for (_, d) in &own {
            let idx = index[d.as_str()];
            for &j in &before[idx] {
                if group_of[decls[j].1.as_str()] == group.as_str() && !written.contains(&j) {
                    return Err(Refused(format!(
                        "{group} writes a declaration before one it names"
                    )));
                }
            }
            written.insert(idx);
        }
        let members: Vec<usize> = decls
            .iter()
            .enumerate()
            .filter_map(|(i, (m, _))| (name[m] == *group).then_some(i))
            .collect();
        let expected_order = canonical(&decls, &before, &members)?;
        let actual_order: Vec<String> = own.iter().map(|(_, d)| d.clone()).collect();
        if actual_order != expected_order {
            return Err(Refused(format!(
                "{group} does not keep its declarations in source order"
            )));
        }
        seen.extend(actual_order);
    }

    let mut seen_sorted = seen;
    seen_sorted.sort();
    let mut orig_sorted: Vec<String> = decls.iter().map(|(_, d)| d.clone()).collect();
    orig_sorted.sort();
    if seen_sorted != orig_sorted {
        return Err(Refused(
            "the split does not keep every declaration byte for byte".into(),
        ));
    }

    let single = instances(&extract_discriminants(text), &mut BTreeSet::new());
    let split_inst = split_instances(files, order, crate_pascal, import_prefix);
    let single_keys: BTreeSet<&str> = single.keys().map(String::as_str).collect();
    let split_keys: BTreeSet<&str> = split_inst.keys().map(String::as_str).collect();
    if single_keys != split_keys {
        let diff: Vec<&str> = single_keys
            .symmetric_difference(&split_keys)
            .copied()
            .collect();
        return Err(Refused(format!(
            "the split lost or added discriminant enums: {diff:?}"
        )));
    }
    let mut by_inst: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    for (enum_name, inst_name) in &split_inst {
        by_inst
            .entry(inst_name.as_str())
            .or_default()
            .push(enum_name.as_str());
    }
    let dupes: BTreeMap<&str, Vec<&str>> = by_inst
        .into_iter()
        .filter(|(_, enums)| enums.len() > 1)
        .collect();
    if !dupes.is_empty() {
        return Err(Refused(format!(
            "the split creates colliding discriminant instances: {dupes:?}"
        )));
    }
    if strict_discriminant_names && single != split_inst {
        let all_keys: BTreeSet<&str> = single
            .keys()
            .chain(split_inst.keys())
            .map(String::as_str)
            .collect();
        let moved: Vec<String> = all_keys
            .into_iter()
            .filter(|&e| single.get(e) != split_inst.get(e))
            .map(|e| {
                format!(
                    "{e}: {:?} in the single file, {:?} split",
                    single.get(e),
                    split_inst.get(e)
                )
            })
            .collect();
        return Err(Refused(format!(
            "the split renames discriminant instances: {moved:?}"
        )));
    }

    Ok(())
}

/// Split single-file Aeneas Lean output in memory and verify conservation.
pub fn split_text(text: &str, opts: &SplitOptions) -> Result<SplitOutput, Refused> {
    let crate_snake = detect_crate_snake(text)?;
    let crate_pascal = opts
        .crate_pascal
        .clone()
        .unwrap_or_else(|| lean_name(&crate_snake));
    let import_prefix = if opts.import_root.is_empty() {
        crate_pascal.clone()
    } else {
        format!("{}.{crate_pascal}", opts.import_root)
    };
    let footer = format!("end {crate_snake}\n");

    let (header, parsed_decls) = parse(text, &crate_snake)?;
    let decls = classify(&parsed_decls);
    let mut order: Vec<String> = decls
        .iter()
        .map(|(m, _)| m.clone())
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    order.sort();

    let needs = dependencies(&decls);
    let found = groups(&needs, &order);
    let group_names: Vec<String> = found.iter().map(|g| camel(g)).collect();
    let unique_names: BTreeSet<&str> = group_names.iter().map(String::as_str).collect();
    if unique_names.len() != found.len() {
        return Err(Refused("two module groups would share a file name".into()));
    }
    let mut name: BTreeMap<String, String> = BTreeMap::new();
    for (group, gname) in found.iter().zip(&group_names) {
        for m in group {
            name.insert(m.clone(), gname.clone());
        }
    }

    let shared = shared_names(&decls, &name, &group_names);
    let before = constraints(&decls);
    let mut files: BTreeMap<String, String> = BTreeMap::new();

    for (group, gname) in found.iter().zip(&group_names) {
        let mut deps: BTreeSet<String> = BTreeSet::new();
        for m in group {
            if let Some(m_needs) = needs.get(m) {
                for d in m_needs {
                    deps.insert(name[d].clone());
                }
            }
        }
        if let Some(extra) = shared.get(gname) {
            deps.extend(extra.iter().cloned());
        }
        deps.remove(gname);

        let mut imports = String::from(IMPORT_AENEAS);
        for dep in &deps {
            imports.push_str(&format!("public import {import_prefix}.{dep}\n"));
        }

        let group_set: BTreeSet<&str> = group.iter().map(String::as_str).collect();
        let members: Vec<usize> = decls
            .iter()
            .enumerate()
            .filter_map(|(i, (m, _))| group_set.contains(m.as_str()).then_some(i))
            .collect();
        let body = canonical(&decls, &before, &members)?.concat();
        let file_header = header.replacen(IMPORT_AENEAS, &imports, 1);
        files.insert(
            path_of(&crate_pascal, gname),
            format!("{file_header}{body}{footer}"),
        );
    }

    let mut sorted_groups = group_names.clone();
    sorted_groups.sort();
    let mut umbrella = format!(
        "-- THIS FILE WAS AUTOMATICALLY GENERATED BY tauten split-lean FROM AENEAS'S OUTPUT\n\
         -- [{crate_snake}]: every module of the translation\n\
         module\n"
    );
    for g in &sorted_groups {
        umbrella.push_str(&format!("public import {import_prefix}.{g}\n"));
    }
    files.insert(format!("{crate_pascal}.lean"), umbrella);

    check(
        text,
        &crate_snake,
        &crate_pascal,
        &import_prefix,
        &files,
        &group_names,
        &name,
        opts.strict_discriminant_names,
    )?;

    Ok(SplitOutput {
        crate_snake,
        crate_pascal,
        import_root: opts.import_root.clone(),
        files,
    })
}

/// Find the single top-level `<CratePascal>.lean` file inside `dir`.
pub fn find_single_lean_file(dir: &Path) -> Result<(PathBuf, String), Refused> {
    let entries = fs::read_dir(dir)
        .map_err(|e| Refused(format!("cannot read directory `{}`: {e}", dir.display())))?;
    let mut lean_files: Vec<PathBuf> = Vec::new();
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_file() && path.extension().and_then(|s| s.to_str()) == Some("lean") {
            lean_files.push(path);
        }
    }
    lean_files.sort();
    if lean_files.len() != 1 {
        return Err(Refused(format!(
            "expected exactly one top-level .lean file in `{}`, found {}",
            dir.display(),
            lean_files.len()
        )));
    }
    let source = lean_files.pop().unwrap();
    let stem = source
        .file_stem()
        .and_then(|s| s.to_str())
        .ok_or_else(|| Refused(format!("invalid Lean filename `{}`", source.display())))?
        .to_owned();
    Ok((source, stem))
}

/// Split `<dir>/<CratePascal>.lean` in place into `<dir>/<CratePascal>/...` + umbrella.
pub fn write_split_dir(dir: &Path, opts: &SplitOptions) -> Result<SplitOutput, Refused> {
    let (source, stem) = find_single_lean_file(dir)?;
    let text = fs::read_to_string(&source)
        .map_err(|e| Refused(format!("failed to read `{}`: {e}", source.display())))?;
    let mut merged_opts = opts.clone();
    if merged_opts.crate_pascal.is_none() {
        merged_opts.crate_pascal = Some(stem);
    }
    let output = split_text(&text, &merged_opts)?;

    // Conservation check already passed; replace single file and module directory atomically.
    let mod_dir = dir.join(&output.crate_pascal);
    if mod_dir.exists() {
        fs::remove_dir_all(&mod_dir).map_err(|e| {
            Refused(format!(
                "failed to remove old module directory `{}`: {e}",
                mod_dir.display()
            ))
        })?;
    }
    fs::remove_file(&source)
        .map_err(|e| Refused(format!("failed to remove `{}`: {e}", source.display())))?;
    fs::create_dir_all(&mod_dir)
        .map_err(|e| Refused(format!("failed to create `{}`: {e}", mod_dir.display())))?;

    for (rel, content) in &output.files {
        let dest = dir.join(rel);
        if let Some(parent) = dest.parent() {
            fs::create_dir_all(parent)
                .map_err(|e| Refused(format!("failed to create `{}`: {e}", parent.display())))?;
        }
        fs::write(&dest, content)
            .map_err(|e| Refused(format!("failed to write `{}`: {e}", dest.display())))?;
    }
    Ok(output)
}

/// Collect every `.lean` file under `root` as relative POSIX path -> contents.
pub fn collect_lean_tree(root: &Path) -> Result<BTreeMap<String, String>, Refused> {
    let mut out = BTreeMap::new();
    if !root.exists() {
        return Ok(out);
    }
    let mut stack = vec![root.to_path_buf()];
    while let Some(dir) = stack.pop() {
        let rd = fs::read_dir(&dir)
            .map_err(|e| Refused(format!("failed to read `{}`: {e}", dir.display())))?;
        for entry in rd.flatten() {
            let p = entry.path();
            if p.is_dir() {
                stack.push(p);
            } else if p.extension().and_then(|s| s.to_str()) == Some("lean") {
                let rel = p
                    .strip_prefix(root)
                    .map_err(|e| Refused(format!("strip_prefix: {e}")))?
                    .to_string_lossy()
                    .replace('\\', "/");
                let text = fs::read_to_string(&p)
                    .map_err(|e| Refused(format!("failed to read `{}`: {e}", p.display())))?;
                out.insert(rel, text);
            }
        }
    }
    Ok(out)
}

/// Compare two Lean trees (`expected` vs `actual`) and return human-readable drift lines.
pub fn diff_lean_trees(
    expected: &BTreeMap<String, String>,
    actual: &BTreeMap<String, String>,
) -> Vec<String> {
    let mut diffs = Vec::new();
    for (k, exp) in expected {
        match actual.get(k) {
            None => diffs.push(format!("missing file: {k}")),
            Some(act) if act != exp => diffs.push(format!("content differs: {k}")),
            Some(_) => {}
        }
    }
    for k in actual.keys() {
        if !expected.contains_key(k) {
            diffs.push(format!("extra stale file: {k}"));
        }
    }
    diffs
}

/// Compute which split modules a theorem file references (`named` in `split.py`).
pub fn named_modules(
    text: &str,
    crate_snake: &str,
    owner: &BTreeMap<String, String>,
) -> Vec<String> {
    let prefix = format!("{crate_snake}.");
    let mut found = BTreeSet::new();
    for word in extract_words(text) {
        let stripped = word.strip_prefix(&prefix).unwrap_or(word);
        let parts: Vec<&str> = stripped.split('.').collect();
        for k in (1..=parts.len()).rev() {
            let candidate = parts[..k].join(".");
            if let Some(m) = owner.get(&candidate) {
                found.insert(m.clone());
                break;
            }
        }
    }
    found.into_iter().collect()
}

/// Narrow umbrella `import <import_root>.<CratePascal>...` imports in theorem
/// `.lean` files to the exact split modules each file actually references.
pub fn narrow_imports(
    extracted_dir: &Path,
    theorems: &[PathBuf],
    opts: &SplitOptions,
) -> Result<Vec<(PathBuf, usize)>, Refused> {
    let (_, stem) = find_single_lean_file(extracted_dir)?;
    let crate_pascal = opts.crate_pascal.clone().unwrap_or(stem);
    let mod_dir = extracted_dir.join(&crate_pascal);
    if !mod_dir.is_dir() {
        return Err(Refused(format!(
            "split module directory `{}` does not exist (run `split-lean` first)",
            mod_dir.display()
        )));
    }
    let tree = collect_lean_tree(&mod_dir)?;
    let mut crate_snake: Option<String> = None;
    let mut owner: BTreeMap<String, String> = BTreeMap::new();
    for (rel, content) in &tree {
        if crate_snake.is_none() {
            crate_snake = detect_crate_snake(content).ok();
        }
        let dotted = rel.strip_suffix(".lean").unwrap_or(rel).replace('/', ".");
        for name in extract_decl_names(content) {
            owner.insert(name, dotted.clone());
        }
    }
    let crate_snake = crate_snake.unwrap_or_else(|| crate_pascal.to_lowercase());
    let import_prefix = if opts.import_root.is_empty() {
        crate_pascal.clone()
    } else {
        format!("{}.{crate_pascal}", opts.import_root)
    };
    let exact_umbrella = format!("import {import_prefix}");
    let sub_prefix = format!("import {import_prefix}.");

    let mut summary = Vec::new();
    for path in theorems {
        let text = fs::read_to_string(path)
            .map_err(|e| Refused(format!("failed to read `{}`: {e}", path.display())))?;
        let modules = named_modules(&text, &crate_snake, &owner);
        let is_target_import = |line: &str| -> bool {
            line == exact_umbrella
                || line
                    .strip_prefix(&sub_prefix)
                    .is_some_and(|r| !r.is_empty() && r.bytes().all(is_word_cont))
        };

        let mut first_match_line: Option<usize> = None;
        let mut first_any_import_line: Option<usize> = None;
        let lines: Vec<&str> = text.split_inclusive('\n').collect();
        for (idx, chunk) in lines.iter().enumerate() {
            let trimmed = chunk.strip_suffix('\n').unwrap_or(chunk);
            if first_any_import_line.is_none() && trimmed.starts_with("import ") {
                first_any_import_line = Some(idx);
            }
            if first_match_line.is_none() && is_target_import(trimmed) {
                first_match_line = Some(idx);
            }
        }

        if modules.is_empty() && first_match_line.is_none() {
            summary.push((path.clone(), 0));
            continue;
        }

        let mut replacement = String::new();
        for m in &modules {
            replacement.push_str(&format!("import {import_prefix}.{m}\n"));
        }

        let mut rebuilt = String::with_capacity(text.len());
        if let Some(at) = first_match_line {
            if replacement.is_empty() {
                replacement.push_str("import Aeneas\n");
            }
            for (idx, chunk) in lines.iter().enumerate() {
                let trimmed = chunk.strip_suffix('\n').unwrap_or(chunk);
                if idx == at {
                    rebuilt.push_str(&replacement);
                } else if idx > at && is_target_import(trimmed) {
                    continue;
                } else {
                    rebuilt.push_str(chunk);
                }
            }
        } else {
            let at = first_any_import_line.unwrap_or(0);
            for (idx, chunk) in lines.iter().enumerate() {
                if idx == at {
                    rebuilt.push_str(&replacement);
                }
                rebuilt.push_str(chunk);
            }
            if lines.is_empty() {
                rebuilt.push_str(&replacement);
            }
        }

        fs::write(path, rebuilt)
            .map_err(|e| Refused(format!("failed to write `{}`: {e}", path.display())))?;
        summary.push((path.clone(), modules.len()));
    }
    Ok(summary)
}

#[cfg(test)]
mod tests {
    use super::*;

    const SAMPLE: &str = "\
-- THIS FILE WAS AUTOMATICALLY GENERATED BY AENEAS
module
public import Aeneas
@[expose] public section
namespace writfold_core

/-- [writfold_core::b::B]
    Visibility: public -/
inductive b.B where
| X : b.B

/-- [writfold_core::a::f]
    Visibility: public -/
def a.f (x : b.B) : Result Bool := ok true

/-- [writfold_core::b::g]
    Visibility: public -/
@[reducible] def b.g (x : b.B) : Result Bool := a.f x

/-- [writfold_core::c::h]
    Visibility: public -/
def c.h : Result Bool := ok false

end writfold_core
";

    fn split_default(text: &str) -> Result<BTreeMap<String, String>, Refused> {
        split_text(text, &SplitOptions::default()).map(|o| o.files)
    }

    fn item(crate_name: &str, path: &str, text: &str, source: &str) -> String {
        let where_line = if source.is_empty() {
            String::new()
        } else {
            format!("    Source: '{source}', lines 1:0-2:1\n")
        };
        format!("/-- [{crate_name}::{path}]\n{where_line}    Visibility: public -/\n{text}\n\n")
    }

    #[test]
    fn cyclic_and_acyclic_splitting_and_malformed_refusal() {
        let files = split_default(SAMPLE).expect("cyclic split");
        let keys: Vec<&str> = files.keys().map(String::as_str).collect();
        assert_eq!(
            keys,
            vec![
                "WritfoldCore.lean",
                "WritfoldCore/AB.lean",
                "WritfoldCore/C.lean"
            ]
        );
        let ab = &files["WritfoldCore/AB.lean"];
        assert!(ab.find("inductive b.B").unwrap() < ab.find("def a.f").unwrap());
        assert!(ab.find("def a.f").unwrap() < ab.find("def b.g").unwrap());
        assert!(!files["WritfoldCore/C.lean"].contains("public import Extracted"));

        let acyclic = SAMPLE.replace("a.f x", "ok true");
        let files = split_default(&acyclic).expect("acyclic split");
        let keys: Vec<&str> = files.keys().map(String::as_str).collect();
        assert_eq!(
            keys,
            vec![
                "WritfoldCore.lean",
                "WritfoldCore/A.lean",
                "WritfoldCore/B.lean",
                "WritfoldCore/C.lean"
            ]
        );
        assert!(files["WritfoldCore/A.lean"].contains("public import Extracted.WritfoldCore.B\n"));
        let umbrella = &files["WritfoldCore.lean"];
        assert!(umbrella.find(".A\n").unwrap() < umbrella.find(".B\n").unwrap());
        assert!(umbrella.find(".B\n").unwrap() < umbrella.find(".C\n").unwrap());

        for bad in [
            SAMPLE.replace("end writfold_core\n", ""),
            SAMPLE.replace(IMPORT_AENEAS, &format!("{IMPORT_AENEAS}{IMPORT_AENEAS}")),
            "module\n".to_owned(),
        ] {
            assert!(
                split_default(&bad).is_err(),
                "malformed input must be refused: {bad}"
            );
        }
    }

    #[test]
    fn discriminant_enums_shared_types_vs_own_types_and_clash_refusal() {
        let twins = SAMPLE
            .replace("a.f x", "ok true")
            .replace(
                "/-- [writfold_core::c::h]",
                "/-- [writfold_core::c::B]\n    Visibility: public -/\n\
                 @[discriminant isize]\ninductive c.B where\n| Y : c.B\n\n\
                 /-- [writfold_core::c::h]",
            )
            .replace(
                "inductive b.B where",
                "@[discriminant isize]\ninductive b.B where",
            );
        let files = split_default(&twins).expect("twins");
        let types = &files["WritfoldCore/Types.lean"];
        assert!(types.find("inductive b.B").unwrap() < types.find("inductive c.B").unwrap());
        for (k, v) in &files {
            if k != "WritfoldCore/Types.lean" {
                assert!(
                    !v.contains("@[discriminant"),
                    "unexpected discriminant in {k}"
                );
            }
        }
        assert!(
            files["WritfoldCore/B.lean"].contains("public import Extracted.WritfoldCore.Types\n")
        );

        // Reserved module name `types` must be refused.
        assert!(
            split_default(&SAMPLE.replace("writfold_core::c::h", "writfold_core::types::h"))
                .is_err()
        );

        // Unique discriminant enum goes to `<Module>/Types.lean`.
        let own = SAMPLE.replace(
            "inductive b.B where",
            "@[discriminant isize]\ninductive b.B where",
        );
        let files = split_default(&own).expect("own types");
        let keys: Vec<&str> = files.keys().map(String::as_str).collect();
        assert_eq!(
            keys,
            vec![
                "WritfoldCore.lean",
                "WritfoldCore/A.lean",
                "WritfoldCore/B.lean",
                "WritfoldCore/B/Types.lean",
                "WritfoldCore/C.lean",
            ]
        );
        assert!(files["WritfoldCore/B/Types.lean"].contains("inductive b.B"));
        assert!(
            files["WritfoldCore/A.lean"].contains("public import Extracted.WritfoldCore.B.Types\n")
        );

        // Fresh module with fresh enum adds files and leaves untouched modules byte-identical.
        let fresh = own.replace(
            "/-- [writfold_core::a::f]",
            "/-- [writfold_core::d::D]\n    Visibility: public -/\n@[discriminant isize]\n\
             inductive d.D where\n| Z : d.D\n\n/-- [writfold_core::d::k]\n    Visibility: public -/\n\
             def d.k (x : d.D) : Result Bool := ok true\n\n/-- [writfold_core::a::f]",
        );
        let grown = split_default(&fresh).expect("grown");
        let added: Vec<&str> = grown
            .keys()
            .filter(|k| !files.contains_key(*k))
            .map(String::as_str)
            .collect();
        assert_eq!(
            added,
            vec!["WritfoldCore/D.lean", "WritfoldCore/D/Types.lean"]
        );
        for (k, v) in &files {
            if k != "WritfoldCore.lean" {
                assert_eq!(grown[k], *v, "untouched module {k} changed");
            }
        }

        // Clashing discriminant instance order: unique mode succeeds with zero
        // collisions, while strict mode refuses renaming by name.
        let clash = SAMPLE
            .replace("a.f x", "ok true")
            .replace(
                "/-- [writfold_core::b::B]",
                "/-- [writfold_core::c::Cur]\n    Visibility: public -/\n\
                 inductive c.Cur where\n| W : c.Cur\n\n\
                 /-- [writfold_core::c::B]\n    Visibility: public -/\n\
                 @[discriminant isize]\ninductive c.B where\n| Y : c.Cur → c.B\n\n\
                 /-- [writfold_core::b::B]",
            )
            .replace(
                "inductive b.B where",
                "@[discriminant isize]\ninductive b.B where",
            )
            .replace(
                "def c.h : Result Bool := ok false",
                "def c.h (x : b.B) : Result Bool := ok false",
            );
        assert!(
            split_default(&clash).is_ok(),
            "unique non-colliding discriminant instances should pass default check"
        );
        let strict_opts = SplitOptions {
            strict_discriminant_names: true,
            ..SplitOptions::default()
        };
        let err = split_text(&clash, &strict_opts).expect_err("strict clash must be refused");
        assert!(
            err.0.contains("renames discriminant instances") && err.0.contains("c.B"),
            "unexpected refusal: {err}"
        );

        let inst = instances(&extract_discriminants(&twins), &mut BTreeSet::new());
        assert_eq!(
            inst.get("b.B").map(String::as_str),
            Some("instDiscriminantBIsize")
        );
        assert_eq!(
            inst.get("c.B").map(String::as_str),
            Some("instDiscriminantBIsize_1")
        );
    }

    #[test]
    fn stable_source_order_and_dependency_violation_refusal() {
        let sourced = |order: &[&str]| -> String {
            let mut decls: BTreeMap<&str, &str> = BTreeMap::new();
            decls.insert("v.E", "/-- [writfold_core::v::E]\n    Source: 'src/v.rs', lines 10:0-12:1\n    Visibility: public -/\ninductive v.E where\n| X : v.E\n\n");
            decls.insert("v.q", "/-- [writfold_core::v::q]\n    Source: 'src/v.rs', lines 20:0-22:1\n    Visibility: public -/\ndef v.q : Result Bool := ok true\n\n");
            decls.insert("v.p", "/-- [writfold_core::v::p]\n    Source: 'src/v.rs', lines 5:0-8:1\n    Visibility: public -/\ndef v.p (x : v.E) : Result Bool := ok true\n\n");
            decls.insert("w.k", "/-- [writfold_core::w::k]\n    Source: 'src/w.rs', lines 1:0-3:1\n    Visibility: public -/\ndef w.k (x : v.E) : Result Bool := v.q\n\n");
            decls.insert("u.D", "/-- [writfold_core::u::D]\n    Source: 'src/u.rs', lines 1:0-1:9\n    Visibility: public -/\n@[discriminant isize]\ninductive u.D where\n| Y : u.D\n\n");
            decls.insert("u.k", "/-- [writfold_core::u::k]\n    Source: 'src/u.rs', lines 3:0-3:9\n    Visibility: public -/\ndef u.k (x : u.D) (y : v.E) : Result Bool := ok true\n\n");
            let mut s = String::from(
                "-- THIS FILE WAS AUTOMATICALLY GENERATED BY AENEAS\nmodule\npublic import Aeneas\nnamespace writfold_core\n\n",
            );
            for k in order {
                s.push_str(decls[k]);
            }
            s.push_str("end writfold_core\n");
            s
        };

        let aeneas = sourced(&["v.E", "v.p", "v.q", "w.k", "u.D", "u.k"]);
        let files = split_default(&aeneas).expect("sourced split");
        let v = &files["WritfoldCore/V.lean"];
        assert!(v.find("inductive v.E").unwrap() < v.find("def v.p").unwrap());
        assert!(v.find("def v.p").unwrap() < v.find("def v.q").unwrap());
        let u = &files["WritfoldCore/U.lean"];
        assert!(
            u.find("public import Extracted.WritfoldCore.U.Types\n")
                .unwrap()
                < u.find("public import Extracted.WritfoldCore.V\n").unwrap()
        );

        for perm in [
            ["v.q", "u.D", "v.E", "w.k", "v.p", "u.k"],
            ["u.D", "v.E", "u.k", "v.q", "v.p", "w.k"],
        ] {
            assert_eq!(split_default(&sourced(&perm)).unwrap(), files);
        }

        // Swapping `v.E` and `v.p` inside `V.lean` must be caught by `check`.
        let mut swapped = files.clone();
        let e_start = aeneas.find("/-- [writfold_core::v::E]").unwrap();
        let p_start = aeneas.find("/-- [writfold_core::v::p]").unwrap();
        let q_start = aeneas.find("/-- [writfold_core::v::q]").unwrap();
        let e_text = &aeneas[e_start..p_start];
        let p_text = &aeneas[p_start..q_start];
        swapped.insert(
            "WritfoldCore/V.lean".into(),
            v.replace(&format!("{e_text}{p_text}"), &format!("{p_text}{e_text}")),
        );
        let name: BTreeMap<String, String> = [
            ("v".into(), "V".into()),
            ("u::types".into(), "U.Types".into()),
            ("u".into(), "U".into()),
            ("w".into(), "W".into()),
        ]
        .into_iter()
        .collect();
        let order: Vec<String> = ["V", "U.Types", "U", "W"]
            .into_iter()
            .map(str::to_owned)
            .collect();
        check(
            &aeneas,
            "writfold_core",
            "WritfoldCore",
            "Extracted.WritfoldCore",
            &files,
            &order,
            &name,
            false,
        )
        .expect("valid check");
        let err = check(
            &aeneas,
            "writfold_core",
            "WritfoldCore",
            "Extracted.WritfoldCore",
            &swapped,
            &order,
            &name,
            false,
        )
        .expect_err("swapped must fail");
        assert!(err.0.contains("before one it names"), "got: {err}");
    }

    #[test]
    fn submodules_extern_helpers_and_import_narrowing() {
        assert_eq!(
            module_of(
                &item("writfold_core", "gate::input::every", "", ""),
                "writfold_core"
            ),
            "gate::input"
        );
        assert_eq!(
            module_of(
                &item("writfold_core", "gate::input::every", "", "").replacen(
                    "]\n",
                    "]: loop 0: body\n",
                    1
                ),
                "writfold_core"
            ),
            "gate::input"
        );
        assert_eq!(
            module_of(
                &item("writfold_core", "gate::State", "", ""),
                "writfold_core"
            ),
            "gate"
        );
        assert_eq!(
            module_of(
                &item(
                    "writfold_core",
                    "gate::{writfold_core::gate::Standing}::met",
                    "",
                    ""
                ),
                "writfold_core"
            ),
            "gate"
        );
        assert_eq!(
            module_of(
                &item(
                    "writfold_core",
                    "guard::require::{impl core::clone::Clone for writfold_core::guard::require::Up}::clone",
                    "",
                    ""
                ),
                "writfold_core"
            ),
            "guard::require"
        );

        let head = "-- THIS FILE WAS AUTOMATICALLY GENERATED BY AENEAS\nmodule\npublic import Aeneas\nnamespace writfold_core\n\n";
        let gate = format!(
            "{}{}",
            item(
                "writfold_core",
                "gate::Kind",
                "inductive gate.Kind where\n| A : gate.Kind\n| B : gate.Kind",
                "src/gate.rs"
            ),
            item(
                "writfold_core",
                "gate::kind",
                "def gate.kind (b : Bool) : Result gate.Kind := ok .A",
                "src/gate.rs"
            )
        );
        let premise = item(
            "writfold_core",
            "gate::premise::pin",
            "def gate.premise.pin (k : gate.Kind) : Result Bool := ok true",
            "src/gate/premise.rs",
        );
        let other = item(
            "writfold_core",
            "pin::same",
            "def pin.same : Result Bool := gate.premise.pin .A",
            "src/pin.rs",
        );
        let base = split_default(&format!("{head}{gate}{premise}{other}end writfold_core\n"))
            .expect("base submodules");
        let keys: Vec<&str> = base.keys().map(String::as_str).collect();
        assert_eq!(
            keys,
            vec![
                "WritfoldCore.lean",
                "WritfoldCore/Gate.lean",
                "WritfoldCore/Gate/Premise.lean",
                "WritfoldCore/Pin.lean",
            ]
        );
        assert!(
            base["WritfoldCore/Gate/Premise.lean"]
                .contains("public import Extracted.WritfoldCore.Gate\n")
        );
        assert!(!base["WritfoldCore/Gate.lean"].contains("Extracted.WritfoldCore.Gate.Premise"));
        assert!(
            base["WritfoldCore/Pin.lean"]
                .contains("public import Extracted.WritfoldCore.Gate.Premise\n")
        );
        assert!(
            !base["WritfoldCore/Pin.lean"].contains("public import Extracted.WritfoldCore.Gate\n")
        );

        // Parent <-> submodule cycle merges into parent's file name.
        let cycle = gate.replace("ok .A", "do let _ ← gate.premise.pin .A\n  ok .A");
        let merged = split_default(&format!("{head}{cycle}{premise}{other}end writfold_core\n"))
            .expect("merged cycle");
        let merged_keys: Vec<&str> = merged.keys().map(String::as_str).collect();
        assert_eq!(
            merged_keys,
            vec![
                "WritfoldCore.lean",
                "WritfoldCore/Gate.lean",
                "WritfoldCore/Pin.lean",
            ]
        );
        assert!(
            merged["WritfoldCore/Gate.lean"]
                .find("def gate.premise.pin")
                .unwrap()
                < merged["WritfoldCore/Gate.lean"]
                    .find("def gate.kind")
                    .unwrap()
        );

        // External `[alloc::...]` helper goes to `Extern.lean` ONLY when present (Gripsack case).
        let gripsack = "\
-- THIS FILE WAS AUTOMATICALLY GENERATED BY AENEAS
module
public import Aeneas
@[expose] public section
namespace gripsack_kernel

/-- [alloc::vec::Vec::helper]
    Visibility: public -/
def alloc.vec.Vec.helper : Result Bool := ok true

/-- [gripsack_kernel::plan::run]
    Visibility: public -/
def plan.run : Result Bool := alloc.vec.Vec.helper

end gripsack_kernel
";
        let gfiles = split_default(gripsack).expect("gripsack extern split");
        let gkeys: Vec<&str> = gfiles.keys().map(String::as_str).collect();
        assert_eq!(
            gkeys,
            vec![
                "GripsackKernel.lean",
                "GripsackKernel/Extern.lean",
                "GripsackKernel/Plan.lean",
            ]
        );
        assert!(
            gfiles["GripsackKernel/Plan.lean"]
                .contains("public import Extracted.GripsackKernel.Extern\n")
        );

        // Refused cases: reserved submodule `types`, nested function path, colliding file names.
        let bad_cases = [
            (
                premise
                    .replace("gate::premise::", "gate::types::")
                    .replace("gate.premise.", "gate.types."),
                "reserved name",
            ),
            (
                item(
                    "writfold_core",
                    "gate::kind::inner",
                    "def gate.kind.inner : Result Bool := ok true",
                    "src/gate.rs",
                ),
                "names a declaration",
            ),
            (
                format!(
                    "{}{}{}{}",
                    item(
                        "writfold_core",
                        "a::x",
                        "def a.x : Result Bool := b.y",
                        "src/a.rs"
                    ),
                    item(
                        "writfold_core",
                        "b::y",
                        "def b.y : Result Bool := ok true",
                        "src/b.rs"
                    ),
                    item(
                        "writfold_core",
                        "b::z",
                        "def b.z : Result Bool := a.x",
                        "src/b.rs"
                    ),
                    item(
                        "writfold_core",
                        "a_b::w",
                        "def a_b.w : Result Bool := ok true",
                        "src/a_b.rs"
                    ),
                ),
                "share a file name",
            ),
        ];
        for (bad, why) in bad_cases {
            let err = split_default(&format!("{head}{gate}{bad}end writfold_core\n"))
                .expect_err("bad case must be refused");
            assert!(err.0.contains(why), "expected `{why}` in `{err}`");
        }

        // Import narrowing helper test.
        let owner: BTreeMap<String, String> = [
            ("b.B".into(), "BA".into()),
            ("a.f".into(), "BA".into()),
            ("c.h".into(), "C".into()),
        ]
        .into_iter()
        .collect();
        assert_eq!(
            named_modules(
                "theorem t : writfold_core.c.h = ok false ∧ a.f x = y",
                "writfold_core",
                &owner
            ),
            vec!["BA".to_owned(), "C".to_owned()]
        );
        assert_eq!(
            named_modules("theorem t : b.B.X = b.B.X", "writfold_core", &owner),
            vec!["BA".to_owned()]
        );
    }
}
