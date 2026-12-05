//! What a claim's recorded result depends on, input by input (D2, #36).
//!
//! A claim's mutant calibration is about the translation of its function
//! and of everything that translation uses, about the Lean files that state
//! and prove its theorems, and about its mutants' definitions. Each becomes
//! one named input with a fingerprint; a ship-level gate re-runs a claim's
//! mutants only when the proved `binding::fresh` says an input moved
//! ([`super::unchanged`]). An edit to Rust code the translation does not
//! reach changes no input.
//!
//! Read from the committed `proofs/Extracted/`, which the same gate run
//! checks against a fresh translation (the drift stage), so the inputs are
//! about the current source whenever the run passes.
//!
//! Trusted, not proved: this scanner of Lean declarations (tested), which
//! over-approximates references (any identifier naming a declaration).

use std::collections::{BTreeMap, BTreeSet};

use tauten_check_kernel::registry::{Entry, conserves};

use super::{fingerprint, mention};

/// Keywords that open a declaration in the translation and in proof files.
const DECLARATION: &[&str] = &[
    "def",
    "structure",
    "inductive",
    "abbrev",
    "instance",
    "theorem",
    "lemma",
    "opaque",
    "axiom",
    "class",
];

/// Modifiers that may precede a declaration keyword.
const MODIFIERS: &[&str] = &[
    "private",
    "protected",
    "noncomputable",
    "partial",
    "unsafe",
    "nonrec",
];

/// Lines that end a declaration without starting another.
const SECTION: &[&str] = &[
    "namespace",
    "end",
    "open",
    "section",
    "import",
    "set_option",
];

/// The declaration a line opens, if any: its name (`instance` without a
/// name is keyed by its line).
pub(super) fn opens(line: &str, number: usize) -> Option<String> {
    let mut words = line.split_whitespace().peekable();
    while let Some(word) = words.peek() {
        if word.starts_with("@[") {
            // An attribute on the same line: skip to the word that closes it.
            for w in words.by_ref() {
                if w.ends_with(']') {
                    break;
                }
            }
            continue;
        }
        if MODIFIERS.contains(word) {
            words.next();
            continue;
        }
        break;
    }
    let keyword = words.next()?;
    if !DECLARATION.contains(&keyword) {
        return None;
    }
    let name: String = words
        .next()
        .unwrap_or("")
        .chars()
        .take_while(|c| !matches!(c, ':' | '(' | '{' | '[' | ' '))
        .collect();
    Some(
        if name.is_empty() || keyword == "instance" && name.starts_with(':') {
            format!("instance@{number}")
        } else {
            name
        },
    )
}

/// The declarations of a Lean file: name -> text, without doc comments,
/// comments and attribute-only lines (so a moved `Source:` line number or a
/// reworded doc comment changes nothing).
#[must_use]
pub fn declarations(text: &str) -> BTreeMap<String, String> {
    let mut out = BTreeMap::new();
    let mut current: Option<(String, String)> = None;
    let mut in_comment = 0usize;
    for (number, raw) in text.lines().enumerate() {
        let mut line = raw.to_owned();
        if in_comment > 0 || line.trim_start().starts_with("/-") {
            in_comment = in_comment
                .saturating_add(line.matches("/-").count())
                .saturating_sub(line.matches("-/").count());
            continue;
        }
        if let Some(i) = line.find("--") {
            line.truncate(i);
        }
        let trimmed = line.trim_start();
        if trimmed.is_empty() {
            continue;
        }
        let first = trimmed.split_whitespace().next().unwrap_or("");
        let attribute_only = trimmed.starts_with("@[") && trimmed.ends_with(']');
        if let Some(name) = opens(trimmed, number) {
            if let Some((n, t)) = current.take() {
                out.insert(n, t);
            }
            current = Some((name, format!("{}\n", line.trim_end())));
        } else if SECTION.contains(&first) {
            if let Some((n, t)) = current.take() {
                out.insert(n, t);
            }
        } else if !attribute_only && let Some((_, t)) = current.as_mut() {
            t.push_str(line.trim_end());
            t.push('\n');
        }
    }
    if let Some((n, t)) = current {
        out.insert(n, t);
    }
    out
}

/// Identifiers in `text` (dotted names, with every dotted prefix).
fn references(text: &str) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for token in text.split(|c: char| !(c.is_alphanumeric() || matches!(c, '_' | '.' | '\''))) {
        let token = token.trim_matches('.');
        if token.is_empty() {
            continue;
        }
        let mut name = token;
        loop {
            out.insert(name.to_owned());
            match name.rsplit_once('.') {
                Some((prefix, _)) => name = prefix,
                None => break,
            }
        }
    }
    out
}

/// The declaration `lean` names in `decls`: the one whose name is `lean` or
/// a suffix of it at a dot (the translation omits the crate namespace).
fn resolve<'a>(decls: &'a BTreeMap<String, String>, lean: &str) -> Option<&'a String> {
    decls
        .keys()
        .filter(|name| lean == name.as_str() || lean.ends_with(&format!(".{name}")))
        .max_by_key(|name| name.len())
}

/// Every declaration reachable from `root` through references, `root`
/// included; empty when `root` is not declared.
#[must_use]
pub fn closure(decls: &BTreeMap<String, String>, root: &str) -> BTreeSet<String> {
    let mut seen = BTreeSet::new();
    let Some(start) = resolve(decls, root) else {
        return seen;
    };
    let mut todo = vec![start.clone()];
    while let Some(name) = todo.pop() {
        if !seen.insert(name.clone()) {
            continue;
        }
        if let Some(text) = decls.get(&name) {
            for r in references(text) {
                if r != name && decls.contains_key(&r) && !seen.contains(&r) {
                    todo.push(r);
                }
            }
        }
    }
    seen
}

/// The modules a Lean file imports (`import A.B`, also `public import`,
/// `private import`, `meta import` and `import all`), as written.
fn import_modules(text: &str) -> Vec<String> {
    text.lines()
        .filter_map(|l| {
            let mut words = l.split_whitespace().peekable();
            while words
                .peek()
                .is_some_and(|w| matches!(*w, "public" | "private" | "meta"))
            {
                words.next();
            }
            (words.next() == Some("import")).then_some(words)
        })
        .flatten()
        .filter(|m| *m != "all")
        .map(str::to_owned)
        .collect()
}

/// The local modules a Lean file imports (`A.B` -> `A/B.lean`), except the
/// translation itself.
fn imports(text: &str) -> Vec<String> {
    import_modules(text)
        .into_iter()
        .filter(|m| !m.starts_with("Extracted"))
        .map(|m| format!("{}.lean", m.replace('.', "/")))
        .collect()
}

/// What one claim depends on.
pub struct Sources<'a> {
    /// `proofs/Extracted/**/*.lean`: path below `Extracted/` -> text.
    pub extracted: &'a BTreeMap<String, String>,
    /// The project's other Lean files, relative to `proofs/` -> text.
    pub lean: &'a BTreeMap<String, String>,
    /// Mutant name -> its definition text.
    pub mutants: &'a BTreeMap<String, String>,
    /// The mutants whose kill depends only on the claim's own theorems
    /// breaking (`[[mutant]]` entries without `direct`). Every other mutant
    /// (an exact `direct` set, or a custom gate's "no other theorem may
    /// fail") is also bound to every Lean file of the project.
    pub monotone: &'a BTreeSet<String>,
    /// The toolchain pins and gate configuration, one text.
    pub toolchain: &'a str,
    /// The gate's own files as inputs of every claim, computed by the
    /// caller from the tree (#91): `proofs:<path>` for each non-Lean,
    /// non-Markdown file under `proofs/` except the mutant definitions,
    /// `gate:<path>` for each file under a `[gate] code` entry, and an
    /// [`UNBOUND`] `gate:<path>` for an entry that names nothing.
    pub gate: &'a BTreeMap<String, String>,
    /// The translation files each exact mutant changed, as its last result
    /// reported them (#92): paths relative to `proofs/`. A mutant with no
    /// entry keeps the every-Lean-file binding.
    pub changed: &'a BTreeMap<String, Vec<String>>,
    /// `[gate] mutant_roots`: the files the mutant stage builds. Empty
    /// means every Lean file of the project.
    pub mutant_roots: &'a [String],
    /// Lower-cased names of the packages the project's Lean files may
    /// import from outside the project (`lake-manifest.json`, `[[require]]`),
    /// besides Lean's own.
    pub packages: &'a BTreeSet<String>,
    /// The bytes of every file under `[gate] mutants`: what a mutant that
    /// neither `claims.toml` nor `mutants.py` defines is bound to (#92).
    pub custom_mutants: Option<&'a str>,
}

/// The prefix of an input that is never recorded: binding was incomplete,
/// so the claim (or mutant) it belongs to is re-calibrated on every
/// ship-level run.
pub const UNBOUND: &str = "unbound:";

/// The inputs of a claim as recorded: without the [`UNBOUND`] ones, so the
/// proved `binding::fresh` finds a current input the record does not
/// mention, and the claim stale, on every later run.
#[must_use]
pub fn recordable(inputs: &BTreeMap<String, String>) -> BTreeMap<String, String> {
    inputs
        .iter()
        .filter(|(k, _)| !k.starts_with(UNBOUND))
        .map(|(k, v)| (k.clone(), v.clone()))
        .collect()
}

/// The prefix of an input naming a tool the gate reported it ran, with the
/// identity it reported (`tool:proofs-image`). Known only once the gate's
/// `tools` stage has run, so never part of the plan-time inputs: it is
/// recorded, and compared when the gate reports (#91).
pub const TOOL: &str = "tool:";

/// The recorded `tool:` inputs: name (without the prefix) -> identity.
#[must_use]
pub fn tools_of(inputs: &BTreeMap<String, String>) -> BTreeMap<String, String> {
    inputs
        .iter()
        .filter_map(|(k, v)| k.strip_prefix(TOOL).map(|n| (n.to_owned(), v.clone())))
        .collect()
}

/// The mutant an input is about (`mutant:<m>`, `exact:<m>`,
/// `unbound:mutant:<m>`, `unbound:exact:<m>`); `None` for an input of the whole claim.
#[must_use]
pub fn mutant_of(key: &str) -> Option<&str> {
    key.strip_prefix("mutant:")
        .or_else(|| key.strip_prefix("exact:"))
        .or_else(|| key.strip_prefix("unbound:mutant:"))
        .or_else(|| key.strip_prefix("unbound:exact:"))
}

/// The translation as one set of declarations, whatever its file layout
/// (one file, Aeneas `-split-files`, a per-module split, or the same
/// declaration kept in several files): name -> every distinct text it has.
pub struct Index {
    decls: BTreeMap<String, BTreeSet<String>>,
    /// Every dotted suffix of a declared name -> the names with it.
    suffixes: BTreeMap<String, BTreeSet<String>>,
    /// Extracted files whose namespaces nest: names there may be referred
    /// to by qualifications this scanner does not follow.
    nested: Vec<String>,
    /// The fingerprint of every Lean file of the project, paths included.
    world: String,
    /// First components of the translation's namespaces (the crate's own,
    /// and those of the declared names): a name written under one is a
    /// qualified name, any other dotted name is field notation (#94).
    namespaces: BTreeSet<String>,
    /// The project's Lean files as an import graph (#92).
    graph: Graph,
}

/// One Lean file of the import graph.
struct Node {
    /// The modules it imports, as written.
    imports: Vec<String>,
    /// Whether it holds nothing but `import` lines.
    only_imports: bool,
    /// The fingerprint of its path and bytes.
    print: String,
}

/// The project's Lean files (path relative to `proofs/`, the translation
/// under `Extracted/`) and what each imports (#92).
struct Graph {
    nodes: BTreeMap<String, Node>,
    /// `[gate] mutant_roots`, as paths.
    roots: Vec<String>,
    /// Lower-cased roots of the modules that need no project file.
    packages: BTreeSet<String>,
}

/// Lean's own module roots.
const CORE_MODULES: &[&str] = &["init", "std", "lean", "lake"];

/// The path of a module of the project.
fn module_file(module: &str) -> String {
    format!("{}.lean", module.replace('.', "/"))
}

/// Whether a Lean file holds nothing but `import` lines (and the module
/// header): it cannot fail on its own.
fn only_imports(text: &str) -> bool {
    mention::code(text).is_some_and(|code| {
        code.lines()
            .map(str::trim)
            .filter(|l| !l.is_empty())
            .all(|l| {
                let mut words = l.split_whitespace();
                let first = words.next().unwrap_or("");
                match first {
                    "module" | "prelude" => words.next().is_none(),
                    // `public section` is not an import; `public import` is.
                    "public" | "private" | "meta" => words.next() == Some("import"),
                    "import" => true,
                    _ => false,
                }
            })
    })
}

impl Graph {
    /// The project files `path` imports, or `None` when an import is a
    /// module neither of the project nor of a known package.
    fn edges(&self, path: &str) -> Option<Vec<String>> {
        let node = self.nodes.get(path)?;
        let mut out = Vec::new();
        for module in &node.imports {
            let file = module_file(module);
            if self.nodes.contains_key(&file) {
                out.push(file);
                continue;
            }
            let root = module.split('.').next().unwrap_or("").to_lowercase();
            if !CORE_MODULES.contains(&root.as_str()) && !self.packages.contains(&root) {
                return None;
            }
        }
        Some(out)
    }

    /// The files whose bytes `changed` mutants' verdicts can depend on:
    /// the files of the build that hold something and import a changed
    /// file, those files, and everything they import. `None` when the cone
    /// cannot be shown: a changed or root file that does not exist, an
    /// import that resolves nowhere, or no changed file.
    fn cone(&self, changed: &[String]) -> Option<BTreeSet<String>> {
        if changed.is_empty() {
            return None;
        }
        let strip = |p: &String| p.strip_prefix("proofs/").unwrap_or(p).to_owned();
        let changed: Vec<String> = changed.iter().map(strip).collect();
        if changed.iter().any(|p| !self.nodes.contains_key(p)) {
            return None;
        }
        // What the mutant stage builds: the roots and what they import,
        // else every file.
        let mut built: BTreeSet<String> = BTreeSet::new();
        if self.roots.is_empty() {
            built.extend(self.nodes.keys().cloned());
        } else {
            let mut todo: Vec<String> = Vec::new();
            for root in &self.roots {
                let root = strip(root);
                if !self.nodes.contains_key(&root) {
                    return None;
                }
                todo.push(root);
            }
            while let Some(path) = todo.pop() {
                if built.insert(path.clone()) {
                    todo.extend(self.edges(&path)?);
                }
            }
        }
        let mut edges: BTreeMap<&String, Vec<String>> = BTreeMap::new();
        for path in built.iter().chain(&changed) {
            edges.insert(path, self.edges(path)?);
        }
        // The files that import a changed file, directly or not.
        let mut importers: BTreeSet<String> = changed.iter().cloned().collect();
        // One pass adds every file that imports one already found; as many
        // passes as there are files reach the fixpoint.
        for _ in 0..edges.len().saturating_add(1) {
            for (path, imported) in &edges {
                if !importers.contains(*path) && imported.iter().any(|i| importers.contains(i)) {
                    importers.insert((*path).clone());
                }
            }
        }
        let mut cone: BTreeSet<String> = BTreeSet::new();
        let mut todo: Vec<String> = importers
            .into_iter()
            .filter(|p| changed.contains(p) || self.nodes.get(p).is_some_and(|n| !n.only_imports))
            .collect();
        while let Some(path) = todo.pop() {
            if cone.insert(path.clone()) {
                todo.extend(self.edges(&path)?);
            }
        }
        Some(cone)
    }

    /// The fingerprint of the paths and bytes of `files`.
    fn print(&self, files: &BTreeSet<String>) -> String {
        let prints: Vec<(String, Vec<u8>)> = files
            .iter()
            .map(|p| {
                (
                    p.clone(),
                    self.nodes
                        .get(p)
                        .map_or_else(Vec::new, |n| n.print.as_bytes().to_vec()),
                )
            })
            .collect();
        fingerprint(&prints)
    }
}

/// The deepest `namespace` nesting of a Lean file (`section`s do not count).
fn namespace_depth(text: &str) -> usize {
    let mut stack: Vec<bool> = Vec::new();
    let mut deepest = 0;
    for line in text.lines() {
        let mut words = line.split_whitespace();
        match words.next() {
            Some("namespace") => {
                stack.push(true);
                deepest = deepest.max(stack.iter().filter(|n| **n).count());
            }
            Some("section") => stack.push(false),
            Some("end") => {
                stack.pop();
            }
            _ => {}
        }
    }
    deepest
}

impl Index {
    /// Index the extracted declarations and fingerprint the Lean files.
    #[must_use]
    pub fn new(sources: &Sources<'_>) -> Self {
        let mut decls: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        let mut nested = Vec::new();
        let mut namespaces: BTreeSet<String> = BTreeSet::new();
        for (path, text) in sources.extracted {
            if namespace_depth(text) > 1 {
                nested.push(path.clone());
            }
            for line in text.lines() {
                if let Some(name) = line.strip_prefix("namespace ") {
                    let first = name.split('.').next().unwrap_or("").trim();
                    if !first.is_empty() {
                        namespaces.insert(first.to_owned());
                    }
                }
            }
            for (name, body) in declarations(text) {
                decls.entry(name).or_default().insert(body);
            }
        }
        let mut suffixes: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        for name in decls.keys() {
            if let Some((first, _)) = name.split_once('.') {
                namespaces.insert(first.to_owned());
            }
            let mut rest = name.as_str();
            loop {
                suffixes
                    .entry(rest.to_owned())
                    .or_default()
                    .insert(name.clone());
                match rest.split_once('.') {
                    Some((_, tail)) => rest = tail,
                    None => break,
                }
            }
        }
        let files: Vec<(String, Vec<u8>)> = sources
            .extracted
            .iter()
            .map(|(p, t)| (format!("Extracted/{p}"), t.as_bytes().to_vec()))
            .chain(
                sources
                    .lean
                    .iter()
                    .map(|(p, t)| (p.clone(), t.as_bytes().to_vec())),
            )
            .collect();
        let nodes = files
            .iter()
            .map(|(path, bytes)| {
                let text = String::from_utf8_lossy(bytes);
                (
                    path.clone(),
                    Node {
                        // Not those a comment shows as an example.
                        imports: import_modules(
                            &mention::code(&text).unwrap_or_else(|| text.to_string()),
                        ),
                        only_imports: only_imports(&text),
                        print: fingerprint(&[(path.clone(), bytes.clone())]),
                    },
                )
            })
            .collect();
        Self {
            decls,
            suffixes,
            nested,
            world: fingerprint(&files),
            namespaces,
            graph: Graph {
                nodes,
                roots: sources.mutant_roots.to_vec(),
                packages: sources.packages.clone(),
            },
        }
    }

    /// What an exact mutant that changed `changed` is bound to: the
    /// fingerprint of its import cone, or of every Lean file when the cone
    /// cannot be shown (#92).
    fn exact(&self, changed: Option<&Vec<String>>) -> String {
        changed
            .and_then(|c| self.graph.cone(c))
            .map_or_else(|| self.world.clone(), |cone| self.graph.print(&cone))
    }

    /// How many Lean files an exact mutant that changed `changed` is bound
    /// to, when its import cone can be shown (#92).
    #[must_use]
    pub fn cone_size(&self, changed: &[String]) -> Option<usize> {
        self.graph.cone(changed).map(|cone| cone.len())
    }

    /// The files `rebuilt` names that a build under a mutant changing
    /// `changed` should not have rebuilt: outside its cone and holding
    /// something. Empty when they are all inside, decided by the proved
    /// `registry::conserves`; `None` when the cone cannot be shown.
    #[must_use]
    pub fn outside_cone(&self, changed: &[String], rebuilt: &[String]) -> Option<Vec<String>> {
        let cone = self.graph.cone(changed)?;
        let strip = |p: &String| p.strip_prefix("proofs/").unwrap_or(p).to_owned();
        let rebuilt: Vec<String> = rebuilt
            .iter()
            .map(strip)
            .filter(|p| self.graph.nodes.get(p).is_none_or(|n| !n.only_imports))
            .collect();
        let ids: BTreeMap<&String, usize> = cone.iter().zip(0..).collect();
        let bound: Vec<Entry> = ids.values().map(|&id| Entry { id, strength: 0 }).collect();
        let used: Vec<Entry> = rebuilt
            .iter()
            .enumerate()
            .map(|(i, p)| Entry {
                // A file outside the cone gets an identifier the cone has not.
                id: ids
                    .get(p)
                    .copied()
                    .unwrap_or_else(|| cone.len().saturating_add(i)),
                strength: 0,
            })
            .collect();
        if conserves(&used, &bound, &[]) {
            return Some(Vec::new());
        }
        Some(rebuilt.into_iter().filter(|p| !cone.contains(p)).collect())
    }

    /// The declared names a reference in extracted code may mean: the
    /// reference itself, or a suffix of it at a dot (another crate's
    /// namespace is written out, the declaring file's is not).
    fn meant(&self, reference: &str) -> Vec<&String> {
        let mut out = Vec::new();
        let mut rest = reference;
        loop {
            if let Some((name, _)) = self.decls.get_key_value(rest) {
                out.push(name);
            }
            match rest.split_once('.') {
                Some((_, tail)) => rest = tail,
                None => break,
            }
        }
        out
    }

    /// The declared names a token of a proof file may mean under the broad
    /// rule of 0.2.1: as in extracted code, plus every name it is a dotted
    /// suffix of (after `open`, a proof refers to `ns.f` as `f`). Kept for
    /// a file the narrowed rule cannot read ([`Self::mentioned_in`]).
    fn mentioned(&self, token: &str) -> Vec<&String> {
        let mut out = self.meant(token);
        if let Some(names) = self.suffixes.get(token) {
            out.extend(names);
        }
        out
    }

    /// The declared names a token of a proof file may mean, with the
    /// namespaces `scope` the file has open (#94):
    /// - the names the token and its dotted suffixes spell, as in extracted
    ///   code;
    /// - a longer name the token is a suffix of, when the namespace dropped
    ///   from it is in scope;
    /// - when the token is dotted and its first part is not a namespace of
    ///   the translation, or it follows a bare `.`, field notation: every
    ///   name `N.f` such that a dotted suffix of the token past its first
    ///   part is `f` or ends in `.f`, and `N` is itself a declaration (the
    ///   type the notation resolves through is not known here, but it is a
    ///   type, never a namespace; #124).
    fn mentioned_in(&self, token: &mention::Token, scope: &BTreeSet<String>) -> Vec<&String> {
        let name = token.name.as_str();
        let mut out = self.meant(name);
        if let Some(longer) = self.suffixes.get(name) {
            for full in longer {
                let dropped = full
                    .strip_suffix(name)
                    .and_then(|head| head.strip_suffix('.'));
                if dropped.is_some_and(|p| mention::in_scope(scope, p)) {
                    out.push(full);
                }
            }
        }
        let first = name.split('.').next().unwrap_or("");
        let qualified = !token.field && self.namespaces.contains(first);
        if !qualified {
            let mut rest = if token.field {
                Some(name)
            } else {
                name.split_once('.').map(|(_, tail)| tail)
            };
            while let Some(tail) = rest {
                if let Some(names) = self.suffixes.get(tail) {
                    // Field notation resolves through a type (#124): `x.f`
                    // reaches `N.f` only when `N` is a declaration, never
                    // when it is only a namespace (a Rust module path).
                    out.extend(names.iter().filter(|full| {
                        full.as_str() == tail
                            || full
                                .strip_suffix(tail)
                                .and_then(|head| head.strip_suffix('.'))
                                .is_some_and(|head| self.decls.contains_key(head))
                    }));
                }
                rest = tail.split_once('.').map(|(_, t)| t);
            }
        }
        out
    }

    /// The extracted declaration a constant the audit reports is, if it is
    /// one: the name with the crate's namespace left out, or the
    /// declaration a generated constant (a constructor, a projection, a
    /// recursor) belongs to.
    fn declaration_of(&self, used: &str) -> Option<&String> {
        let mut whole = used;
        loop {
            let mut rest = whole;
            loop {
                if let Some((name, _)) = self.decls.get_key_value(rest) {
                    return Some(name);
                }
                match rest.split_once('.') {
                    Some((_, tail)) => rest = tail,
                    None => break,
                }
            }
            whole = whole.rsplit_once('.')?.0;
        }
    }

    /// The declarations of `used` (what a theorem's checked proof uses, as
    /// the audit prints them) that are not among `bound`, decided by the
    /// proved `registry::conserves`: the scanner under-bound them (#94).
    /// Constants that are no extracted declaration are not reported.
    #[must_use]
    pub fn unbound_uses(&self, used: &[String], bound: &BTreeSet<String>) -> Vec<String> {
        let names: BTreeSet<&String> = used.iter().filter_map(|u| self.declaration_of(u)).collect();
        let ids: BTreeMap<&String, usize> = bound.iter().zip(0..).collect();
        let list: Vec<Entry> = ids.values().map(|&id| Entry { id, strength: 0 }).collect();
        let reported: Vec<Entry> = names
            .iter()
            .enumerate()
            .map(|(i, n)| Entry {
                id: ids
                    .get(*n)
                    .copied()
                    .unwrap_or_else(|| bound.len().saturating_add(i)),
                strength: 0,
            })
            .collect();
        if conserves(&reported, &list, &[]) {
            return Vec::new();
        }
        names
            .into_iter()
            .filter(|n| !bound.contains(*n))
            .cloned()
            .collect()
    }

    /// Every declaration reachable from `roots` through references.
    fn reach<'a>(&'a self, roots: impl IntoIterator<Item = &'a String>) -> BTreeSet<&'a String> {
        let mut seen = BTreeSet::new();
        let mut todo: Vec<&String> = roots.into_iter().collect();
        while let Some(name) = todo.pop() {
            if !seen.insert(name) {
                continue;
            }
            for text in self.decls.get(name).into_iter().flatten() {
                for r in references(text) {
                    for m in self.meant(&r) {
                        if !seen.contains(m) {
                            todo.push(m);
                        }
                    }
                }
            }
        }
        seen
    }

    /// The fingerprint of one declaration: its text, or every distinct
    /// text it has across files, order-independently.
    fn print(&self, name: &str) -> String {
        let texts: Vec<(String, Vec<u8>)> = self
            .decls
            .get(name)
            .into_iter()
            .flatten()
            .map(|t| (name.to_owned(), t.as_bytes().to_vec()))
            .collect();
        fingerprint(&texts)
    }
}

/// The named inputs of a claim and their fingerprints:
/// - `lean:<decl>` for each extracted declaration reachable from its
///   function, from the extracted instances, and from every extracted name
///   its bound proof files mention (their tactics may unfold any of them);
/// - `proof:<file>` for each Lean file declaring one of its theorems and
///   the local files those import;
/// - `mutant:<name>` for each of its mutants' definitions, and
///   `exact:<name>` (every Lean file of the project) for each mutant whose
///   kill also requires that no other theorem fails;
/// - `toolchain`;
/// - the gate's own files ([`Sources::gate`]);
/// - [`UNBOUND`] inputs where binding is incomplete: a function that names
///   no extracted declaration, nested namespaces in the translation, a
///   mutant whose definition is not known.
#[must_use]
pub fn claim_inputs(
    claim: &super::Claim,
    sources: &Sources<'_>,
    index: &Index,
) -> BTreeMap<String, String> {
    let print = |key: &str, text: &str| fingerprint(&[(key.to_owned(), text.as_bytes().to_vec())]);
    let mut out = BTreeMap::new();

    let theorems: BTreeSet<&str> = super::required_theorems(claim)
        .into_iter()
        .map(|t| t.rsplit('.').next().unwrap_or(t))
        .collect();
    let mut files: Vec<String> = sources
        .lean
        .iter()
        .filter(|(_, text)| {
            declarations(text)
                .keys()
                .any(|d| theorems.contains(d.rsplit('.').next().unwrap_or(d)))
        })
        .map(|(path, _)| path.clone())
        .collect();
    let mut bound = BTreeSet::new();
    while let Some(path) = files.pop() {
        if !bound.insert(path.clone()) {
            continue;
        }
        if let Some(text) = sources.lean.get(&path) {
            out.insert(format!("proof:{path}"), print(&path, text));
            files.extend(
                imports(text)
                    .into_iter()
                    .filter(|p| sources.lean.contains_key(p)),
            );
        }
    }

    let function = {
        let mut best: Option<&String> = None;
        for name in index.decls.keys() {
            let fits = claim.lean == *name || claim.lean.ends_with(&format!(".{name}"));
            if fits && best.is_none_or(|b| name.len() > b.len()) {
                best = Some(name);
            }
        }
        best
    };
    if function.is_none() {
        out.insert(
            format!("{UNBOUND}lean-root"),
            format!("`{}` names no extracted declaration", claim.lean),
        );
    }
    for path in &index.nested {
        out.insert(
            format!("{UNBOUND}layout:{path}"),
            "nested namespaces".to_owned(),
        );
    }
    let mut roots: Vec<&String> = function.into_iter().collect();
    roots.extend(index.decls.keys().filter(|n| n.starts_with("instance@")));
    let mut broad: BTreeMap<String, bool> = BTreeMap::new();
    for path in &bound {
        if let Some(text) = sources.lean.get(path) {
            let scanned = mention::scan(text);
            if scanned.broad || broad_import(sources, path, &mut broad) {
                for token in references(text) {
                    roots.extend(index.mentioned(&token));
                }
            } else {
                for token in &scanned.tokens {
                    roots.extend(index.mentioned_in(token, &scanned.scope));
                }
            }
        }
    }
    for name in index.reach(roots) {
        out.insert(format!("lean:{name}"), index.print(name));
    }

    for mutant in &claim.mutants {
        match sources
            .mutants
            .get(mutant)
            .map(String::as_str)
            .or(sources.custom_mutants)
        {
            Some(text) => {
                out.insert(format!("mutant:{mutant}"), print(mutant, text));
            }
            None => {
                out.insert(
                    format!("{UNBOUND}mutant:{mutant}"),
                    "definition not found".to_owned(),
                );
            }
        }
        if !sources.monotone.contains(mutant) {
            out.insert(
                format!("exact:{mutant}"),
                index.exact(sources.changed.get(mutant)),
            );
        }
    }
    out.insert(
        "toolchain".to_owned(),
        print("toolchain", sources.toolchain),
    );
    out.extend(sources.gate.iter().map(|(k, v)| (k.clone(), v.clone())));
    out
}

/// Whether a Lean file `path` imports, transitively among the project's
/// proof files, one the narrowed mention rule cannot read (`export`,
/// notation, macros, ...): the names such a file brings in are unknown.
fn broad_import(sources: &Sources<'_>, path: &str, memo: &mut BTreeMap<String, bool>) -> bool {
    let mut seen = BTreeSet::new();
    let mut todo = vec![path.to_owned()];
    while let Some(next) = todo.pop() {
        if !seen.insert(next.clone()) {
            continue;
        }
        let Some(text) = sources.lean.get(&next) else {
            continue;
        };
        let broad = *memo
            .entry(next.clone())
            .or_insert_with(|| mention::scan(text).broad);
        if broad && next != path {
            return true;
        }
        todo.extend(imports(text));
    }
    false
}

/// One scanned `Mutant(...)` call in `proofs/mutants.py`: its byte span and
/// its name, when its first argument is a plain string literal.
struct Call {
    start: usize,
    end: usize,
    name: Option<String>,
}

/// A byte span of a text.
type Span = (usize, usize);

/// Whether `b[at..]` starts with `prefix`.
fn starts(b: &[u8], at: usize, prefix: &[u8]) -> bool {
    b.get(at..).is_some_and(|rest| rest.starts_with(prefix))
}

/// A Python string literal whose opening quote is at `at`: the index after
/// it and, for a plain single-line literal without escapes, its contents.
/// `None` if it is unterminated.
fn python_string(text: &str, at: usize, raw: bool) -> Option<(usize, Option<String>)> {
    let b = text.as_bytes();
    let q = *b.get(at)?;
    let close = [q, q, q];
    let triple = starts(b, at, &close);
    let open = if triple { 3 } else { 1 };
    let body = at.checked_add(open)?;
    let mut j = body;
    let mut plain = !triple;
    while let Some(&c) = b.get(j) {
        if c == b'\\' && !raw {
            plain = false;
            j = j.checked_add(2)?;
            continue;
        }
        if c == b'\n' && !triple {
            return None;
        }
        if c == q && (!triple || starts(b, j, &close)) {
            let contents = text.get(body..j).map(str::to_owned).filter(|_| plain);
            return Some((j.checked_add(open)?, contents));
        }
        j = j.checked_add(1)?;
    }
    None
}

/// The first byte at or after `at` that is not whitespace.
fn next_visible(b: &[u8], at: usize) -> Option<u8> {
    b.get(at..)?
        .iter()
        .copied()
        .find(|c| !c.is_ascii_whitespace())
}

/// A `Mutant(` call being scanned.
struct Open {
    start: usize,
    depth: usize,
    name: Option<String>,
    /// Whether anything after `(` has been read.
    seen: bool,
}

/// Scan `text` as Python: the `Mutant(...)` calls, and the comment spans
/// outside them and outside strings. `None` if a string or a call is
/// unterminated.
fn python_scan(text: &str) -> Option<(Vec<Call>, Vec<Span>)> {
    let b = text.as_bytes();
    let ident = |c: u8| c.is_ascii_alphanumeric() || c == b'_' || c >= 0x80;
    let mut calls = Vec::new();
    let mut comments = Vec::new();
    let mut call: Option<Open> = None;
    let mut i = 0usize;
    while let Some(&c) = b.get(i) {
        if c == b'#' {
            let end = text
                .get(i..)
                .and_then(|rest| rest.find('\n'))
                .and_then(|n| i.checked_add(n))
                .unwrap_or(b.len());
            if call.is_none() {
                comments.push((i, end));
            }
            i = end;
            continue;
        }
        if c == b'"' || c == b'\'' {
            let (next, contents) = python_string(text, i, false)?;
            if let Some(open) = call.as_mut()
                && !open.seen
            {
                open.seen = true;
                let alone = matches!(next_visible(b, next), Some(b',' | b')'));
                open.name = contents.filter(|_| alone);
            }
            i = next;
            continue;
        }
        if ident(c) {
            let len = b
                .get(i..)
                .map_or(0, |rest| rest.iter().take_while(|c| ident(**c)).count());
            let j = i.checked_add(len)?;
            let word = text.get(i..j).unwrap_or("");
            let quoted = matches!(b.get(j), Some(b'"' | b'\''));
            if quoted && word.len() <= 2 && word.chars().all(|c| "rRbBuUfF".contains(c)) {
                let (next, _) = python_string(text, j, word.contains(['r', 'R']))?;
                if let Some(open) = call.as_mut() {
                    open.seen = true;
                }
                i = next;
                continue;
            }
            if let Some(open) = call.as_mut() {
                open.seen = true;
            } else if word == "Mutant" {
                let spaces = b
                    .get(j..)
                    .map_or(0, |rest| rest.iter().take_while(|c| **c == b' ').count());
                let k = j.checked_add(spaces)?;
                if b.get(k) == Some(&b'(') {
                    call = Some(Open {
                        start: i,
                        depth: 1,
                        name: None,
                        seen: false,
                    });
                    i = k.checked_add(1)?;
                    continue;
                }
            }
            i = j;
            continue;
        }
        if let Some(open) = call.as_mut() {
            if matches!(c, b'(' | b'[' | b'{') {
                open.seen = true;
                open.depth = open.depth.checked_add(1)?;
            } else if matches!(c, b')' | b']' | b'}') {
                open.depth = open.depth.checked_sub(1)?;
                if open.depth == 0 {
                    calls.push(Call {
                        start: open.start,
                        end: i.checked_add(1)?,
                        name: open.name.take(),
                    });
                    call = None;
                }
            } else if !c.is_ascii_whitespace() {
                open.seen = true;
            }
        }
        i = i.checked_add(1)?;
    }
    call.is_none().then_some((calls, comments))
}

/// Whitespace or a comma: what separates the entries of a tuple or list.
fn separator(c: char) -> bool {
    c.is_whitespace() || c == ','
}

/// The text of `proofs/mutants.py` that is not a named `Mutant(...)` call,
/// without comments, trailing spaces and blank lines, each removed call a
/// NUL, runs of calls (with the commas between them) one NUL: what every
/// definition also depends on (module constants, the runner), and unchanged
/// when an entry is added or removed.
fn python_shared(text: &str, calls: &[Call], comments: &[Span]) -> String {
    let mut cuts: Vec<(usize, usize, bool)> = calls
        .iter()
        .filter(|c| c.name.is_some())
        .map(|c| (c.start, c.end, true))
        .chain(comments.iter().map(|&(s, e)| (s, e, false)))
        .collect();
    cuts.sort_unstable();
    let mut raw = String::new();
    let mut at = 0;
    for (s, e, call) in cuts {
        if s < at {
            continue;
        }
        raw.push_str(text.get(at..s).unwrap_or(""));
        if call {
            raw.push('\0');
        }
        at = e;
    }
    raw.push_str(text.get(at..).unwrap_or(""));
    let pieces: Vec<&str> = raw.split('\0').collect();
    let mut kept: Vec<&str> = Vec::new();
    for (n, piece) in pieces.iter().enumerate() {
        let last = n > 0 && n.checked_add(1) == Some(pieces.len());
        if last {
            kept.push(piece.trim_start_matches(separator));
        } else if n == 0 || !piece.trim_matches(separator).is_empty() {
            kept.push(piece);
        }
    }
    kept.join("\0")
        .lines()
        .map(str::trim_end)
        .filter(|l| !l.is_empty())
        .collect::<Vec<_>>()
        .join("\n")
}

/// Each mutant's definition in `proofs/mutants.py` (tauten's own gate and
/// those adapted from it): the text of its `Mutant("name", ...)` call, plus
/// the rest of the file (module constants such as expected-failure sets,
/// and the runner), so an edit to anything but another entry changes it.
/// A name defined twice, an entry whose name is not a plain string
/// literal, and a file the scanner cannot read give no definition, so
/// those mutants are unbound.
#[must_use]
pub fn python_mutants(text: &str) -> BTreeMap<String, String> {
    let Some((calls, comments)) = python_scan(text) else {
        return BTreeMap::new();
    };
    let shared = python_shared(text, &calls, &comments);
    let mut count: BTreeMap<&str, usize> = BTreeMap::new();
    for name in calls.iter().filter_map(|c| c.name.as_deref()) {
        let n = count.entry(name).or_default();
        *n = n.saturating_add(1);
    }
    calls
        .iter()
        .filter_map(|c| {
            let name = c.name.as_deref()?;
            let entry = text.get(c.start..c.end)?;
            (count.get(name) == Some(&1)).then(|| (name.to_owned(), format!("{entry}\n\0{shared}")))
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    const EXTRACTED: &str = r#"
namespace k

/-- [k::rank]:
    Source: 'src/lib.rs', lines 10:0-14:1 -/
def tiers.rank (of : tiers.Tier) : Result U8 := do
  match of with
  | tiers.Tier.Kernel => ok 0#u8
  | tiers.Tier.Core => ok 1#u8

/-- [k::Tier] -/
inductive tiers.Tier where
| Kernel : tiers.Tier
| Core : tiers.Tier

@[reducible]
def tiers.may (of : tiers.Tier) (dep : tiers.Tier) : Result Bool := do
  let i ← tiers.rank dep
  let i1 ← tiers.rank of
  ok (i <= i1)

def other.f (x : U8) : Result U8 := ok x

end k
"#;

    #[test]
    fn declarations_and_their_closure() {
        let decls = declarations(EXTRACTED);
        assert_eq!(
            decls.keys().collect::<Vec<_>>(),
            vec!["other.f", "tiers.Tier", "tiers.may", "tiers.rank"]
        );
        let reach = closure(&decls, "k.tiers.may");
        assert_eq!(
            reach.into_iter().collect::<Vec<_>>(),
            vec!["tiers.Tier", "tiers.may", "tiers.rank"]
        );
        assert!(closure(&decls, "k.missing").is_empty());
    }

    #[test]
    fn source_lines_and_doc_comments_do_not_count() {
        let moved = EXTRACTED
            .replace("lines 10:0-14:1", "lines 40:0-44:1")
            .replace("[k::Tier]", "[k::Tier] reworded");
        assert_eq!(declarations(EXTRACTED), declarations(&moved));
        let edited = EXTRACTED.replace("ok 1#u8", "ok 2#u8");
        assert_ne!(
            declarations(EXTRACTED).get("tiers.rank"),
            declarations(&edited).get("tiers.rank")
        );
        assert_eq!(
            declarations(EXTRACTED).get("other.f"),
            declarations(&edited).get("other.f")
        );
    }

    #[test]
    fn python_mutants_are_split_by_name() {
        let text = "M = (\n    Mutant(\"a\", \"f.rs\",\n x),\n    Mutant(\"b\", \"g.rs\", y),\n)";
        let m = python_mutants(text);
        assert_eq!(m.keys().collect::<Vec<_>>(), vec!["a", "b"]);
        assert!(m["a"].contains("f.rs") && !m["a"].contains("g.rs"));
    }

    #[test]
    fn python_mutants_read_whole_calls_and_the_shared_rest() {
        let text = "K = (\"x\",)\nM = (\n    # first\n    Mutant(\"a\", \"f.rs\", \"(\", ')', K),\n    Mutant(\"b\", r\"g\\.rs\", \"\"\"t\n)\"\"\", K),\n)\n";
        let m = python_mutants(text);
        assert_eq!(m.keys().collect::<Vec<_>>(), vec!["a", "b"]);
        assert!(m["a"].starts_with("Mutant(\"a\", \"f.rs\", \"(\", ')', K)\n"));
        assert!(m["b"].contains("\"\"\"t\n)\"\"\""), "{}", m["b"]);
        // The shared rest: constants and the list, without entries or comments.
        let shared = m["a"].split_once('\0').map(|(_, s)| s).unwrap_or("");
        assert_eq!(shared, "K = (\"x\",)\nM = (\n    \0)");
        // A comment, another entry's edit and a new entry change nothing.
        let edited = text
            .replace("# first", "# reworded\n    # more")
            .replace("\"g\\\\.rs\"", "\"h.rs\"")
            .replace(
                "K),\n)",
                "K),\n    Mutant(\"c\", \"z\", \"\", \"\", ()),\n)",
            );
        assert_eq!(python_mutants(&edited)["a"], m["a"]);
        // A constant does.
        assert_ne!(
            python_mutants(&text.replace("(\"x\",)", "(\"y\",)"))["a"],
            m["a"]
        );
    }

    #[test]
    fn python_mutants_leave_unreadable_entries_unbound() {
        // Defined twice: neither is known.
        let twice = "Mutant(\"a\", 1)\nMutant(\"a\", 2)\nMutant(\"b\", 3)\n";
        assert_eq!(python_mutants(twice).keys().collect::<Vec<_>>(), vec!["b"]);
        // A keyword or computed name is not read, and stays in the shared rest.
        let keyword = "Mutant(name=\"a\")\nMutant(\"b\" + s, 1)\nMutant(\"c\", 1)\n";
        let m = python_mutants(keyword);
        assert_eq!(m.keys().collect::<Vec<_>>(), vec!["c"]);
        assert!(m["c"].contains("name=\"a\""));
        // Unterminated: nothing is known.
        assert!(python_mutants("Mutant(\"a\", \"oops)\n").is_empty());
        assert!(python_mutants("Mutant(\"a\", 1\n").is_empty());
        // Not a call, or another name.
        let other = "class Mutant:\n    pass\nx = SubMutant(\"a\")\ndef f(m: Mutant): pass\n";
        assert!(python_mutants(other).is_empty());
    }

    #[test]
    fn module_system_imports_are_local_modules() {
        let text = "import Extracted.K\npublic import A.B\nmeta import C\nimport all D\nprivate import E F\n";
        assert_eq!(
            imports(text),
            vec!["A/B.lean", "C.lean", "D.lean", "E.lean", "F.lean"]
        );
    }

    /// A project of two modules, each declaring one function and sharing
    /// the helper namespace `helpers`.
    const SPLIT_A: &str = "module\npublic import Aeneas\nnamespace sub_kernel\ndef f (a : U32) : Result U32 := ok a\ndef helpers.val (a : U32) : Result U32 := ok a\ndef helpers.spec (a : U32) : Result U32 := ok a\nend sub_kernel\n";
    const SPLIT_B: &str = "module\npublic import Aeneas\nnamespace sub_kernel\ndef g (a : U32) : Result U32 := ok a\ndef other.val (a : U32) : Result U32 := ok a\nend sub_kernel\n";

    fn claim(lean: &str, theorems: &[&str], mutants: &[&str]) -> crate::proofs::Claim {
        crate::proofs::Claim {
            krate: "k".into(),
            file: "k/src/lib.rs".into(),
            function: lean.into(),
            lean: format!("sub_kernel.{lean}"),
            theorems: theorems.iter().map(|t| (*t).into()).collect(),
            total: None,
            subsumes: Vec::new(),
            mutants: mutants.iter().map(|t| (*t).into()).collect(),
            assumes: Vec::new(),
            witness: None,
            necessity: Vec::new(),
            inherit: None,
        }
    }

    struct World {
        extracted: BTreeMap<String, String>,
        lean: BTreeMap<String, String>,
        roots: Vec<String>,
        changed: BTreeMap<String, Vec<String>>,
        monotone: BTreeSet<String>,
        mutants: BTreeMap<String, String>,
    }

    impl World {
        fn new(proof: &str) -> Self {
            let mut w = Self {
                extracted: BTreeMap::new(),
                lean: BTreeMap::new(),
                roots: Vec::new(),
                changed: BTreeMap::new(),
                monotone: BTreeSet::new(),
                mutants: [("m".to_owned(), "def".to_owned())].into(),
            };
            w.extracted.insert("A.lean".into(), SPLIT_A.into());
            w.extracted.insert("B.lean".into(), SPLIT_B.into());
            w.lean.insert("Proofs/T.lean".into(), proof.into());
            w
        }

        fn inputs(&self, c: &crate::proofs::Claim) -> BTreeMap<String, String> {
            let gate = BTreeMap::new();
            let packages: BTreeSet<String> = ["aeneas".to_owned()].into();
            let sources = Sources {
                extracted: &self.extracted,
                lean: &self.lean,
                mutants: &self.mutants,
                monotone: &self.monotone,
                toolchain: "t",
                gate: &gate,
                changed: &self.changed,
                mutant_roots: &self.roots,
                packages: &packages,
                custom_mutants: None,
            };
            let index = Index::new(&sources);
            claim_inputs(c, &sources, &index)
        }

        fn lean_keys(&self, c: &crate::proofs::Claim) -> Vec<String> {
            self.inputs(c)
                .keys()
                .filter_map(|k| k.strip_prefix("lean:").map(str::to_owned))
                .collect()
        }
    }

    fn bound(proof: &str) -> Vec<String> {
        World::new(proof).lean_keys(&claim("f", &["Proofs.T.t"], &[]))
    }

    #[test]
    fn a_bare_name_binds_only_in_a_namespace_in_scope() {
        let head = "import Extracted.A\nnamespace Proofs\ntheorem t : True := by\n";
        // Not opened: `val` is not `helpers.val`, so it binds nothing.
        assert_eq!(bound(&format!("{head}  simp [val]\n")), vec!["f"]);
        // Opened: it is.
        assert_eq!(
            bound(&format!("open sub_kernel.helpers\n{head}  simp [val]\n")),
            vec!["f", "helpers.val"]
        );
        // A namespace block of the file counts too, and a prefix of an open.
        assert_eq!(
            bound(&format!(
                "namespace sub_kernel.helpers\n{head}  simp [spec]\nend sub_kernel.helpers\n"
            )),
            vec!["f", "helpers.spec"]
        );
        // Another namespace's `val` stays unbound.
        assert_eq!(
            bound(&format!("open sub_kernel.helpers\n{head}  simp [val]\n")),
            vec!["f", "helpers.val"]
        );
        // Qualified names bind as they always did.
        assert_eq!(
            bound(&format!("{head}  simp [sub_kernel.helpers.spec, g]\n")),
            vec!["f", "g", "helpers.spec"]
        );
    }

    #[test]
    fn comments_and_strings_bind_nothing() {
        let head = "import Extracted.A\nopen sub_kernel.helpers\ntheorem t : True := by\n";
        assert_eq!(
            bound(&format!(
                "{head}  -- val spec g\n  /- helpers.val -/\n  trivial\n  \"val\"\n"
            )),
            vec!["f"]
        );
    }

    #[test]
    fn field_notation_binds_only_through_a_type() {
        let head = "import Extracted.A\ntheorem t (x : Nat) : True := by\n";
        // `x.val`, `(e).val`, `|>.val`: `helpers` and `other` are only
        // namespaces (Rust module paths), so field notation cannot reach
        // `helpers.val` or `other.val` (#124).
        for use_ in ["x.val", "(e).val", "x |>.val"] {
            assert_eq!(
                bound(&format!("{head}  simp [{use_}]\n")),
                vec!["f"],
                "{use_}"
            );
        }
        // `x.f.g`: a dotted suffix that spells a whole name still binds it.
        assert_eq!(
            bound(&format!("{head}  simp [x.helpers.spec]\n")),
            vec!["f", "helpers.spec"]
        );
        // A type of the translation: `x.val` resolves to `Pt.val`, and only
        // to it (with `Pt`, which it uses); the namespaces' `val`s stay
        // unbound.
        for use_ in ["x.val", "(e).val", "x |>.val"] {
            let mut w = World::new(&format!("{head}  simp [{use_}]\n"));
            w.extracted.insert(
                "C.lean".into(),
                "module\npublic import Aeneas\nnamespace sub_kernel\nstructure Pt where\n  n : U32\ndef Pt.val (p : Pt) : Result U32 := ok p.n\ndef m.sub.val (a : U32) : Result U32 := ok a\nend sub_kernel\n".into(),
            );
            assert_eq!(
                w.lean_keys(&claim("f", &["Proofs.T.t"], &[])),
                vec!["Pt", "Pt.val", "f"],
                "{use_}"
            );
        }
        // A qualified name is no field notation: `sub_kernel.helpers.val`
        // is `helpers.val`, not `Pt.val` though `Pt` is a type.
        let mut w = World::new(&format!("{head}  simp [sub_kernel.helpers.val]\n"));
        w.extracted.insert(
            "C.lean".into(),
            "module\npublic import Aeneas\nnamespace sub_kernel\nstructure Pt where\n  n : U32\ndef Pt.val (p : Pt) : Result U32 := ok p.n\nend sub_kernel\n".into(),
        );
        assert_eq!(
            w.lean_keys(&claim("f", &["Proofs.T.t"], &[])),
            vec!["f", "helpers.val"]
        );
    }

    #[test]
    fn a_file_that_defines_notation_keeps_the_broad_rule() {
        let proof =
            "import Extracted.A\nnotation \"v\" => 1\ntheorem t : True := by\n  simp [val]\n";
        assert_eq!(bound(proof), vec!["f", "helpers.val", "other.val"]);
        // The same file's importer is read broadly too.
        let mut w = World::new(
            "import Proofs.N\nimport Extracted.A\ntheorem t : True := by\n  simp [val]\n",
        );
        w.lean.insert(
            "Proofs/N.lean".into(),
            "macro \"m\" : tactic => `(tactic| rfl)\n".into(),
        );
        assert_eq!(
            w.lean_keys(&claim("f", &["Proofs.T.t"], &[])),
            vec!["f", "helpers.val", "other.val"]
        );
    }

    #[test]
    fn what_a_proof_uses_is_checked_against_what_is_bound() {
        let w = World::new("import Extracted.A\ntheorem t : True := trivial\n");
        let c = claim("f", &["Proofs.T.t"], &[]);
        let index = {
            let gate = BTreeMap::new();
            let packages = BTreeSet::new();
            let sources = Sources {
                extracted: &w.extracted,
                lean: &w.lean,
                mutants: &w.mutants,
                monotone: &w.monotone,
                toolchain: "t",
                gate: &gate,
                changed: &w.changed,
                mutant_roots: &w.roots,
                packages: &packages,
                custom_mutants: None,
            };
            Index::new(&sources)
        };
        let keys: BTreeSet<String> = w.lean_keys(&c).into_iter().collect();
        // The crate's namespace is left out of a declaration's name; a
        // generated constant belongs to its declaration.
        let used = |names: &[&str]| -> Vec<String> {
            index.unbound_uses(
                &names.iter().map(|n| (*n).to_owned()).collect::<Vec<_>>(),
                &keys,
            )
        };
        assert!(used(&["sub_kernel.f", "Nat.add"]).is_empty());
        assert_eq!(used(&["sub_kernel.helpers.val"]), vec!["helpers.val"]);
        assert_eq!(used(&["sub_kernel.helpers.val.eq_1"]), vec!["helpers.val"]);
    }

    /// The translation split in two files, with proofs importing one each.
    fn cone_world() -> World {
        let mut w = World::new("import Extracted.A\ntheorem t : True := trivial\n");
        w.lean.insert(
            "Proofs/U.lean".into(),
            "import Extracted.B\ntheorem u : True := trivial\n".into(),
        );
        w.lean.insert(
            "Proofs/Both.lean".into(),
            "import Proofs.T\nimport Proofs.U\n".into(),
        );
        w.lean.insert(
            "Audit.lean".into(),
            "import Lean\nimport Proofs.Both\ndef audit := 1\n".into(),
        );
        w.lean
            .insert("Proofs.lean".into(), "import Proofs.Both\n".into());
        w.roots = vec!["Proofs.lean".into()];
        w.changed
            .insert("m".into(), vec!["Extracted/A.lean".into()]);
        w
    }

    fn exact(w: &World) -> String {
        w.inputs(&claim("f", &["Proofs.T.t"], &["m"]))["exact:m"].clone()
    }

    #[test]
    fn an_exact_mutant_is_bound_to_the_import_cone_of_what_it_changed() {
        let mut w = cone_world();
        let base = exact(&w);
        // A file the mutant's change does not reach: not in the cone.
        w.lean.insert(
            "Proofs/U.lean".into(),
            "import Extracted.B\ntheorem u : True := by trivial\n".into(),
        );
        assert_eq!(exact(&w), base);
        // The audit file imports everything but is not built by the mutant stage.
        w.lean.insert(
            "Audit.lean".into(),
            "import Lean\nimport Proofs.Both\ndef audit := 2\n".into(),
        );
        assert_eq!(exact(&w), base);
        // A file that imports the changed file is in it.
        w.lean.insert(
            "Proofs/T.lean".into(),
            "import Extracted.A\ntheorem t : True := by trivial\n".into(),
        );
        assert_ne!(exact(&w), base);
        let base = exact(&w);
        // So is what it imports (a translation file) ...
        w.extracted
            .insert("A.lean".into(), format!("{SPLIT_A}-- edit\n"));
        assert_ne!(exact(&w), base);
        let base = exact(&w);
        // ... and a file that newly imports the changed one.
        w.lean.insert(
            "Proofs/U.lean".into(),
            "import Extracted.B\nimport Extracted.A\ntheorem u : True := by trivial\n".into(),
        );
        assert_ne!(exact(&w), base);
    }

    #[test]
    fn without_roots_every_file_is_built_and_the_audit_joins_the_cone() {
        let mut w = cone_world();
        w.roots.clear();
        let base = exact(&w);
        w.lean.insert(
            "Audit.lean".into(),
            "import Lean\nimport Proofs.Both\ndef audit := 2\n".into(),
        );
        assert_ne!(exact(&w), base);
    }

    #[test]
    fn the_cone_falls_back_to_every_file_when_it_cannot_be_shown() {
        let mut w = cone_world();
        let every = {
            let mut e = cone_world();
            e.changed.clear();
            exact(&e)
        };
        // No reported change.
        let mut none = cone_world();
        none.changed.clear();
        assert_eq!(exact(&none), every);
        // A changed file that no longer exists.
        w.changed
            .insert("m".into(), vec!["Extracted/Gone.lean".into()]);
        assert_eq!(exact(&w), every);
        // An import that resolves to neither a project file nor a package.
        let mut w = cone_world();
        w.lean.insert(
            "Proofs/T.lean".into(),
            "import Extracted.A\nimport Nowhere.Else\ntheorem t : True := trivial\n".into(),
        );
        assert_ne!(exact(&w), "");
        assert!(w.inputs(&claim("f", &["Proofs.T.t"], &["m"]))["exact:m"] != exact(&cone_world()));
        let fallback = {
            let mut e = World::new(
                "import Extracted.A\nimport Nowhere.Else\ntheorem t : True := trivial\n",
            );
            e.lean = w.lean.clone();
            e.changed.clear();
            exact(&e)
        };
        assert_eq!(exact(&w), fallback);
    }

    #[test]
    fn a_rebuilt_file_outside_the_cone_is_reported() {
        let w = cone_world();
        let gate = BTreeMap::new();
        let packages: BTreeSet<String> = ["aeneas".to_owned()].into();
        let sources = Sources {
            extracted: &w.extracted,
            lean: &w.lean,
            mutants: &w.mutants,
            monotone: &w.monotone,
            toolchain: "t",
            gate: &gate,
            changed: &w.changed,
            mutant_roots: &w.roots,
            packages: &packages,
            custom_mutants: None,
        };
        let index = Index::new(&sources);
        let changed = vec!["Extracted/A.lean".to_owned()];
        let s = |v: &[&str]| v.iter().map(|x| (*x).to_owned()).collect::<Vec<_>>();
        // The cone, and an import-only file that imports it.
        assert_eq!(
            index.outside_cone(
                &changed,
                &s(&[
                    "Extracted/A.lean",
                    "Proofs/T.lean",
                    "Proofs/Both.lean",
                    "Proofs.lean"
                ])
            ),
            Some(Vec::new())
        );
        assert_eq!(
            index.outside_cone(&changed, &s(&["Proofs/T.lean", "Proofs/U.lean"])),
            Some(s(&["Proofs/U.lean"]))
        );
        assert_eq!(index.outside_cone(&[], &s(&[])), None);
    }

    #[test]
    fn a_mutant_nothing_defines_is_bound_to_the_custom_files() {
        let w = World::new("import Extracted.A\ntheorem t : True := trivial\n");
        let gate = BTreeMap::new();
        let packages = BTreeSet::new();
        let none = BTreeMap::new();
        let roots: Vec<String> = Vec::new();
        let run = |custom: Option<&str>| {
            let sources = Sources {
                extracted: &w.extracted,
                lean: &w.lean,
                mutants: &none,
                monotone: &w.monotone,
                toolchain: "t",
                gate: &gate,
                changed: &w.changed,
                mutant_roots: &roots,
                packages: &packages,
                custom_mutants: custom,
            };
            let index = Index::new(&sources);
            claim_inputs(&claim("f", &["Proofs.T.t"], &["x"]), &sources, &index)
        };
        assert!(run(None).contains_key("unbound:mutant:x"));
        let a = run(Some("one"));
        assert!(a.contains_key("mutant:x") && !a.contains_key("unbound:mutant:x"));
        assert_ne!(a["mutant:x"], run(Some("two"))["mutant:x"]);
    }

    #[test]
    fn a_file_holds_only_imports_when_every_line_is_one() {
        for (text, only) in [
            ("", true),
            ("-- c\n/- d -/\n", true),
            ("import A\nimport B.C\n", true),
            (
                "module\npublic import A\nprivate import B\nmeta import C\nimport all D\n",
                true,
            ),
            ("prelude\nimport A\n", true),
            ("module Foo\nimport A\n", false),
            ("prelude Foo\n", false),
            ("public section\nimport A\n", false),
            ("private def f := 1\n", false),
            ("meta def f := 1\n", false),
            ("import A\ndef x := 1\n", false),
            ("import A\nopen A\n", false),
            ("/- open\n", false),
        ] {
            assert_eq!(only_imports(text), only, "{text:?}");
        }
    }

    #[test]
    fn the_cone_says_how_many_files_it_binds() {
        let w = cone_world();
        let gate = BTreeMap::new();
        let packages: BTreeSet<String> = ["aeneas".to_owned()].into();
        let sources = Sources {
            extracted: &w.extracted,
            lean: &w.lean,
            mutants: &w.mutants,
            monotone: &w.monotone,
            toolchain: "t",
            gate: &gate,
            changed: &w.changed,
            mutant_roots: &w.roots,
            packages: &packages,
            custom_mutants: None,
        };
        let index = Index::new(&sources);
        // A.lean, and the proof file that imports it (`Proofs/T`); `Proofs.lean`
        // and `Proofs/Both.lean` only import.
        assert_eq!(index.cone_size(&["Extracted/A.lean".to_owned()]), Some(2));
        assert_eq!(index.cone_size(&["Extracted/B.lean".to_owned()]), Some(2));
        assert_eq!(index.cone_size(&[]), None);
        assert_eq!(index.cone_size(&["Extracted/Gone.lean".to_owned()]), None);
    }

    #[test]
    fn a_qualified_name_is_not_field_notation_and_a_narrow_import_stays_narrow() {
        let head = "import Extracted.A\ntheorem t : True := by\n";
        assert_eq!(
            bound(&format!("{head}  simp [sub_kernel.helpers.val]\n")),
            vec!["f", "helpers.val"]
        );
        // A proof file that imports one the narrowed rule can read is read narrowly.
        let mut w = World::new(&format!("import Proofs.N\n{head}  simp [val]\n"));
        w.lean.insert(
            "Proofs/N.lean".into(),
            "theorem n : True := trivial\n".into(),
        );
        assert_eq!(w.lean_keys(&claim("f", &["Proofs.T.t"], &[])), vec!["f"]);
    }

    #[test]
    fn namespace_depth_ignores_sections() {
        assert_eq!(namespace_depth("namespace a\nsection\nend\nend a\n"), 1);
        assert_eq!(
            namespace_depth("namespace a\nnamespace b\nend b\nend a\n"),
            2
        );
    }
}
