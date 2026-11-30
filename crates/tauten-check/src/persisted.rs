//! The lock on the shape of persisted types (RFC
//! `2026-11-30-persisted-shape-lock`, #113).
//!
//! A project declares which Rust items are written to a store that outlives
//! one run. This module fingerprints each declared item as written
//! ([`fingerprint_source`]), compares the fingerprints with the committed
//! lock ([`status`]) and plans the two ways the lock may change
//! ([`record`], [`accept`]). It performs no IO: the caller reads the files
//! and writes the lock.
//!
//! No decision is made here that the proved kernel does not make:
//!
//! * the lock is current for an entry: `binding::fresh` over its inputs;
//! * the lock's last recorded shape is the shape it holds:
//!   `binding::same_bytes`;
//! * a finding exists unless the entry is clean, and an entry tauten could
//!   not read is never clean: `rule::clean`;
//! * the lock may be rewritten only when every entry that changed or
//!   disappeared is named by a disposition: `registry::conserves`, with
//!   `registry::kept` refusing a disposition for an entry that did not
//!   change;
//! * the lock's format version: `version::admit`.
//!
//! The scanner that turns an item into a fingerprint is tested, not proved;
//! it is trusted as the named condition `SHAPE.source-determines-bytes`
//! (`proofs/TRUST.md`).

use std::collections::{BTreeMap, BTreeSet};

use serde::{Deserialize, Serialize};
use syn::visit_mut::{self, VisitMut};
use tauten_check_kernel::binding::{self, Binding};
use tauten_check_kernel::registry::{self, Entry};
use tauten_check_kernel::rule::{self, Input};
use tauten_check_kernel::version::{self, Admission};

/// The rule emitted for a shape that is not current.
pub const RULE: &str = "TAU-R005";
/// The lock file, at the workspace root.
pub const LOCK_FILE: &str = "tauten-persisted.lock";
/// The newest (and only) lock format version.
pub const LOCK_VERSION: u32 = 1;

/// One `[[workspace.metadata.tauten.persisted]]` entry.
#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Declared {
    /// Short name, the key of the lock entry.
    pub name: String,
    /// `path/to/file.rs::Item` (or `::module::Item`), or a whole file.
    pub items: Vec<String>,
    /// Packages whose version (from `Cargo.lock`) the bytes depend on.
    #[serde(default)]
    pub codec: Vec<String>,
}

/// What happens to the bytes already written when a shape changes.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Disposition {
    /// The entry was locked for the first time.
    Initial,
    /// The shape text changed and the bytes did not.
    Identical,
    /// Stores are rewritten by the new version before they are read.
    Rewritten,
    /// The new version reads old bytes through a migration.
    Migrated,
    /// The type is no longer persisted (an entry that was removed).
    Retired,
}

impl Disposition {
    /// The word written in the lock and accepted on the command line.
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::Initial => "initial",
            Self::Identical => "identical",
            Self::Rewritten => "rewritten",
            Self::Migrated => "migrated",
            Self::Retired => "retired",
        }
    }

    /// A disposition a person may record (everything but `initial`).
    #[must_use]
    pub fn parse(text: &str) -> Option<Self> {
        match text {
            "identical" => Some(Self::Identical),
            "rewritten" => Some(Self::Rewritten),
            "migrated" => Some(Self::Migrated),
            "retired" => Some(Self::Retired),
            _ => None,
        }
    }
}

/// One recorded step of an entry's history.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Step {
    /// What happened to the stored bytes.
    pub disposition: Disposition,
    /// The digest of the inputs after the step.
    pub to: String,
    /// The inputs that moved.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub moved: Vec<String>,
    /// Why, in the words of whoever recorded it.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub reason: Option<String>,
    /// Optional pointers (files, tests) that support the reason.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub evidence: Vec<String>,
}

/// One locked entry.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LockEntry {
    /// The declared name.
    pub name: String,
    /// Input name to fingerprint (`item:...`) or version (`codec:...`).
    pub inputs: BTreeMap<String, String>,
    /// Every recorded step, oldest first.
    pub history: Vec<Step>,
}

/// An entry that was removed with the disposition `retired`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Retired {
    /// The declared name it had.
    pub name: String,
    /// The digest of its last shape.
    pub last: String,
    /// Why, in the words of whoever recorded it.
    pub reason: String,
    /// Optional pointers that support the reason.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub evidence: Vec<String>,
}

/// The lock file.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Lock {
    /// The format version.
    pub version: u32,
    /// Who writes it.
    pub generated_by: String,
    /// The locked entries.
    pub entries: Vec<LockEntry>,
    /// Entries removed by a `retired` disposition.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub retired: Vec<Retired>,
}

impl Default for Lock {
    fn default() -> Self {
        Self {
            version: LOCK_VERSION,
            generated_by: "cargo tauten persisted".to_owned(),
            entries: Vec::new(),
            retired: Vec::new(),
        }
    }
}

/// Parse a lock file. The format version is admitted by the proved
/// `version::admit`: a newer lock is refused by name, never read as current.
///
/// # Errors
/// The text is not JSON, has no version, or has a version this tauten does
/// not read.
pub fn parse_lock(text: &str) -> Result<Lock, String> {
    let value: serde_json::Value =
        serde_json::from_str(text).map_err(|e| format!("{LOCK_FILE} is not valid JSON: {e}"))?;
    let found = value
        .get("version")
        .and_then(serde_json::Value::as_u64)
        .and_then(|v| u32::try_from(v).ok());
    match version::admit(found, LOCK_VERSION, LOCK_VERSION) {
        Admission::Admitted => {}
        Admission::Newer => {
            return Err(format!(
                "{LOCK_FILE} has format version {}, written by a newer tauten; upgrade cargo-tauten",
                found.unwrap_or(0)
            ));
        }
        Admission::Older => {
            return Err(format!(
                "{LOCK_FILE} has format version {}, older than the oldest this tauten reads",
                found.unwrap_or(0)
            ));
        }
        Admission::Absent => return Err(format!("{LOCK_FILE} has no `version`")),
    }
    serde_json::from_value(value).map_err(|e| format!("{LOCK_FILE} is malformed: {e}"))
}

/// The lock as written: pretty JSON with a trailing newline.
///
/// # Errors
/// Serialization failed (it cannot for this type).
pub fn render_lock(lock: &Lock) -> Result<String, String> {
    let mut text = serde_json::to_string_pretty(lock).map_err(|e| e.to_string())?;
    text.push('\n');
    Ok(text)
}

/// The versions `Cargo.lock` holds, by package name.
///
/// # Errors
/// The text is not a `Cargo.lock`.
pub fn lock_versions(cargo_lock: &str) -> Result<BTreeMap<String, Vec<String>>, String> {
    let table: toml::Table = cargo_lock
        .parse()
        .map_err(|e| format!("Cargo.lock is not valid TOML: {e}"))?;
    let mut out: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for package in table
        .get("package")
        .and_then(toml::Value::as_array)
        .into_iter()
        .flatten()
    {
        let name = package.get("name").and_then(toml::Value::as_str);
        let found = package.get("version").and_then(toml::Value::as_str);
        if let (Some(name), Some(found)) = (name, found) {
            out.entry(name.to_owned())
                .or_default()
                .push(found.to_owned());
        }
    }
    Ok(out)
}

/// FNV-1a 64 over `bytes`, as 16 hex digits. Change detection only.
fn fnv(bytes: &[u8]) -> String {
    const OFFSET: u64 = 0xcbf2_9ce4_8422_2325;
    const PRIME: u64 = 0x0000_0100_0000_01b3;
    let mut hash = OFFSET;
    for byte in bytes {
        hash ^= u64::from(*byte);
        hash = hash.wrapping_mul(PRIME);
    }
    format!("{hash:016x}")
}

/// The digest of an entry's inputs: what a history step's `to` holds.
#[must_use]
pub fn digest(inputs: &BTreeMap<String, String>) -> String {
    let mut text = String::new();
    for (key, value) in inputs {
        text.push_str(key);
        text.push('\0');
        text.push_str(value);
        text.push('\n');
    }
    fnv(text.as_bytes())
}

// ---------------------------------------------------------------- scanner

/// Removes what does not belong to the shape: doc comments and visibility.
struct Strip;

fn strip_docs(attrs: &mut Vec<syn::Attribute>) {
    attrs.retain(|a| !a.path().is_ident("doc"));
}

impl VisitMut for Strip {
    fn visit_visibility_mut(&mut self, vis: &mut syn::Visibility) {
        *vis = syn::Visibility::Inherited;
    }
    fn visit_item_struct_mut(&mut self, i: &mut syn::ItemStruct) {
        strip_docs(&mut i.attrs);
        visit_mut::visit_item_struct_mut(self, i);
    }
    fn visit_item_enum_mut(&mut self, i: &mut syn::ItemEnum) {
        strip_docs(&mut i.attrs);
        visit_mut::visit_item_enum_mut(self, i);
    }
    fn visit_item_union_mut(&mut self, i: &mut syn::ItemUnion) {
        strip_docs(&mut i.attrs);
        visit_mut::visit_item_union_mut(self, i);
    }
    fn visit_item_type_mut(&mut self, i: &mut syn::ItemType) {
        strip_docs(&mut i.attrs);
        visit_mut::visit_item_type_mut(self, i);
    }
    fn visit_item_trait_mut(&mut self, i: &mut syn::ItemTrait) {
        strip_docs(&mut i.attrs);
        visit_mut::visit_item_trait_mut(self, i);
    }
    fn visit_item_fn_mut(&mut self, i: &mut syn::ItemFn) {
        strip_docs(&mut i.attrs);
        visit_mut::visit_item_fn_mut(self, i);
    }
    fn visit_item_impl_mut(&mut self, i: &mut syn::ItemImpl) {
        strip_docs(&mut i.attrs);
        visit_mut::visit_item_impl_mut(self, i);
    }
    fn visit_item_const_mut(&mut self, i: &mut syn::ItemConst) {
        strip_docs(&mut i.attrs);
        visit_mut::visit_item_const_mut(self, i);
    }
    fn visit_item_static_mut(&mut self, i: &mut syn::ItemStatic) {
        strip_docs(&mut i.attrs);
        visit_mut::visit_item_static_mut(self, i);
    }
    fn visit_item_mod_mut(&mut self, i: &mut syn::ItemMod) {
        strip_docs(&mut i.attrs);
        visit_mut::visit_item_mod_mut(self, i);
    }
    fn visit_field_mut(&mut self, i: &mut syn::Field) {
        strip_docs(&mut i.attrs);
        visit_mut::visit_field_mut(self, i);
    }
    fn visit_variant_mut(&mut self, i: &mut syn::Variant) {
        strip_docs(&mut i.attrs);
        visit_mut::visit_variant_mut(self, i);
    }
    fn visit_impl_item_fn_mut(&mut self, i: &mut syn::ImplItemFn) {
        strip_docs(&mut i.attrs);
        visit_mut::visit_impl_item_fn_mut(self, i);
    }
    fn visit_impl_item_const_mut(&mut self, i: &mut syn::ImplItemConst) {
        strip_docs(&mut i.attrs);
        visit_mut::visit_impl_item_const_mut(self, i);
    }
    fn visit_impl_item_type_mut(&mut self, i: &mut syn::ImplItemType) {
        strip_docs(&mut i.attrs);
        visit_mut::visit_impl_item_type_mut(self, i);
    }
    fn visit_trait_item_fn_mut(&mut self, i: &mut syn::TraitItemFn) {
        strip_docs(&mut i.attrs);
        visit_mut::visit_trait_item_fn_mut(self, i);
    }
}

/// The canonical token text of one item: attributes except doc comments,
/// generics, fields and variants in order, no visibility, no formatting.
fn canonical(item: &syn::Item) -> String {
    use quote::ToTokens;
    let mut item = item.clone();
    Strip.visit_item_mut(&mut item);
    item.to_token_stream().to_string()
}

/// The name an item is found by, when it has one.
fn item_name(item: &syn::Item) -> Option<String> {
    #[expect(
        clippy::wildcard_enum_match_arm,
        reason = "syn::Item is non_exhaustive; other items have no name to find them by"
    )]
    let ident = match item {
        syn::Item::Struct(i) => &i.ident,
        syn::Item::Enum(i) => &i.ident,
        syn::Item::Union(i) => &i.ident,
        syn::Item::Type(i) => &i.ident,
        syn::Item::Trait(i) => &i.ident,
        syn::Item::Fn(i) => &i.sig.ident,
        syn::Item::Const(i) => &i.ident,
        syn::Item::Static(i) => &i.ident,
        syn::Item::Mod(i) => &i.ident,
        _ => return None,
    };
    Some(ident.to_string())
}

/// The fingerprint of what `spec` names inside `source`: `None` for a whole
/// file (`file.rs`), `Some("mod_a::Item")` for an item.
///
/// # Errors
/// The file does not parse, or the item is missing or ambiguous: an item
/// the scanner cannot find is a finding, never clean.
pub fn fingerprint_source(source: &str, within: Option<&str>) -> Result<String, String> {
    let file = syn::parse_file(source).map_err(|e| format!("cannot be parsed: {e}"))?;
    let Some(path) = within else {
        let parts: Vec<String> = file.items.iter().map(canonical).collect();
        return Ok(fnv(parts.join("\n").as_bytes()));
    };
    let mut segments: Vec<&str> = path.split("::").collect();
    let Some(last) = segments.pop() else {
        return Err("names no item".to_owned());
    };
    let mut items: &[syn::Item] = &file.items;
    for module in segments {
        let found: Vec<&syn::ItemMod> = items
            .iter()
            .filter_map(|i| {
                if let syn::Item::Mod(m) = i
                    && m.ident == module
                {
                    Some(m)
                } else {
                    None
                }
            })
            .collect();
        let [one] = found.as_slice() else {
            return Err(format!("module `{module}` is not found exactly once"));
        };
        let Some((_, inner)) = &one.content else {
            return Err(format!("module `{module}` is declared in another file"));
        };
        items = inner;
    }
    let found: Vec<&syn::Item> = items
        .iter()
        .filter(|i| item_name(i).as_deref() == Some(last))
        .collect();
    match found.as_slice() {
        [] => Err(format!("`{last}` is not found")),
        [one] => Ok(fnv(canonical(one).as_bytes())),
        [_, _, ..] => Err(format!("`{last}` is ambiguous (found more than once)")),
    }
}

// ----------------------------------------------------------------- status

/// The shape of one declared entry as the source has it now.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Current {
    /// The declared name.
    pub name: String,
    /// The inputs that were read.
    pub inputs: BTreeMap<String, String>,
    /// Why part of the entry could not be read; empty when all of it was.
    pub problems: Vec<String>,
}

/// Compute the current shape of `declared`. `read` returns the text of a
/// file named relative to the workspace root (`None`: not readable);
/// `versions` is [`lock_versions`] of `Cargo.lock`.
#[must_use]
pub fn compute(
    declared: &Declared,
    read: &dyn Fn(&str) -> Option<String>,
    versions: &BTreeMap<String, Vec<String>>,
) -> Current {
    let mut inputs = BTreeMap::new();
    let mut problems = Vec::new();
    for spec in &declared.items {
        let (file, within) = match spec.split_once("::") {
            Some((file, within)) => (file, Some(within)),
            None => (spec.as_str(), None),
        };
        let key = format!("item:{spec}");
        let path = std::path::Path::new(file);
        let outside = path.is_absolute()
            || path
                .components()
                .any(|c| matches!(c, std::path::Component::ParentDir));
        if outside {
            problems.push(format!("`{spec}` is not a path inside the workspace"));
            continue;
        }
        let Some(source) = read(file) else {
            problems.push(format!("`{spec}`: `{file}` cannot be read"));
            continue;
        };
        match fingerprint_source(&source, within) {
            Ok(fp) => {
                inputs.insert(key, fp);
            }
            Err(why) => problems.push(format!("`{spec}` {why}")),
        }
    }
    for package in &declared.codec {
        match versions.get(package).map(Vec::as_slice) {
            Some([one]) => {
                inputs.insert(format!("codec:{package}"), one.clone());
            }
            Some([]) | None => {
                problems.push(format!("codec package `{package}` is not in Cargo.lock"));
            }
            Some([_, _, ..]) => problems.push(format!(
                "codec package `{package}` is in Cargo.lock in more than one version"
            )),
        }
    }
    Current {
        name: declared.name.clone(),
        inputs,
        problems,
    }
}

/// How one declared entry stands against the lock.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum State {
    /// The lock holds this shape and its last step is consistent.
    Current,
    /// Declared, with no lock entry.
    NotLocked,
    /// The shape moved since it was locked; these inputs differ.
    Changed(Vec<String>),
    /// The lock's inputs are not the shape of its last recorded step.
    Inconsistent,
    /// Part of the entry could not be read.
    Unreadable(Vec<String>),
}

/// The standing of every declared and every locked entry.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Status {
    /// One per declared entry, in declaration order.
    pub entries: Vec<(String, State)>,
    /// Locked entries that are no longer declared.
    pub undeclared: Vec<String>,
}

impl Status {
    /// No finding at all.
    #[must_use]
    pub fn is_current(&self) -> bool {
        self.undeclared.is_empty() && self.entries.iter().all(|(_, s)| *s == State::Current)
    }
}

fn bindings(map: &BTreeMap<String, String>, keys: &[&String]) -> Vec<Binding> {
    map.iter()
        .filter_map(|(k, v)| {
            Some(Binding {
                key: keys.iter().position(|x| *x == k)?,
                bytes: v.as_bytes().to_vec(),
            })
        })
        .collect()
}

/// Whether `locked` is the same set of inputs, with the same bytes, as
/// `current`: the proved `binding::fresh`.
fn same_inputs(locked: &BTreeMap<String, String>, current: &BTreeMap<String, String>) -> bool {
    let keys: Vec<&String> = locked
        .keys()
        .chain(current.keys())
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    binding::fresh(&bindings(locked, &keys), &bindings(current, &keys))
}

fn moved(locked: &BTreeMap<String, String>, current: &BTreeMap<String, String>) -> Vec<String> {
    let keys: BTreeSet<&String> = locked.keys().chain(current.keys()).collect();
    keys.into_iter()
        .filter(|k| locked.get(*k) != current.get(*k))
        .cloned()
        .collect()
}

fn state_of(current: &Current, locked: Option<&LockEntry>) -> State {
    if !current.problems.is_empty() {
        return State::Unreadable(current.problems.clone());
    }
    let Some(entry) = locked else {
        return State::NotLocked;
    };
    if !same_inputs(&entry.inputs, &current.inputs) {
        return State::Changed(moved(&entry.inputs, &current.inputs));
    }
    // The lock's last recorded shape is the shape it holds.
    let consistent = entry.history.last().is_some_and(|step| {
        binding::same_bytes(digest(&entry.inputs).as_bytes(), step.to.as_bytes())
    });
    if consistent {
        State::Current
    } else {
        State::Inconsistent
    }
}

/// Compare the current shapes with the lock.
///
/// The set of entries is compared once with the proved `binding::fresh`
/// (one binding per entry: its name and the digest of its inputs); each
/// entry's inputs are compared by [`state_of`]. An entry that could not be
/// read is `rule::clean(Input::Unparsed, _)`: never clean.
#[must_use]
pub fn status(current: &[Current], lock: &Lock) -> Status {
    let entries = current
        .iter()
        .map(|c| {
            let locked = lock.entries.iter().find(|e| e.name == c.name);
            (c.name.clone(), state_of(c, locked))
        })
        .collect();
    let undeclared = lock
        .entries
        .iter()
        .filter(|e| !current.iter().any(|c| c.name == e.name))
        .map(|e| e.name.clone())
        .collect();
    Status {
        entries,
        undeclared,
    }
}

/// Whether the locked entries are exactly the declared ones with the same
/// shapes: `binding::fresh` over one binding per entry. It agrees with
/// [`Status::is_current`] up to an inconsistent history, which only
/// `same_bytes` sees.
#[must_use]
pub fn set_fresh(current: &[Current], lock: &Lock) -> bool {
    let names: Vec<&String> = lock
        .entries
        .iter()
        .map(|e| &e.name)
        .chain(current.iter().map(|c| &c.name))
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    let of = |pairs: Vec<(&String, String)>| -> Vec<Binding> {
        pairs
            .into_iter()
            .filter_map(|(name, d)| {
                Some(Binding {
                    key: names.iter().position(|n| *n == name)?,
                    bytes: d.into_bytes(),
                })
            })
            .collect()
    };
    let locked = of(lock
        .entries
        .iter()
        .map(|e| (&e.name, digest(&e.inputs)))
        .collect());
    let now = of(current
        .iter()
        .map(|c| (&c.name, digest(&c.inputs)))
        .collect());
    binding::fresh(&locked, &now)
}

/// Whether a state is a finding: an entry is clean only when it was read and
/// is current (`rule::clean`).
#[must_use]
pub fn is_finding(state: &State) -> bool {
    let input = match state {
        State::Unreadable(_) => Input::Unparsed,
        State::Current | State::NotLocked | State::Changed(_) | State::Inconsistent => Input::Read,
    };
    !rule::clean(input, *state != State::Current)
}

/// The finding texts for a status, one per entry that is not current, in
/// declaration order and then lock order. Each is the entry name and the
/// message; the first moved input is named for a changed entry.
#[must_use]
pub fn findings(status: &Status) -> Vec<(String, String)> {
    let mut out = Vec::new();
    for (name, state) in &status.entries {
        if !is_finding(state) {
            continue;
        }
        let text = match state {
            State::Current => continue,
            State::NotLocked => {
                format!("persisted shape `{name}` is declared and not locked")
            }
            State::Changed(moved) => format!(
                "persisted shape `{name}` changed since it was locked (first moved input: {})",
                moved.first().map_or("none", String::as_str)
            ),
            State::Inconsistent => {
                format!("lock entry `{name}` does not hold the shape of its last recorded step")
            }
            State::Unreadable(why) => {
                format!(
                    "persisted shape `{name}` cannot be read: {}",
                    why.join("; ")
                )
            }
        };
        out.push((name.clone(), text));
    }
    for name in &status.undeclared {
        out.push((
            name.clone(),
            format!("lock entry `{name}` is no longer declared"),
        ));
    }
    out
}

/// The TAU-R005 diagnostics of a status: an error in every tier, on the
/// lock file, one per entry that is not current.
#[must_use]
pub fn diagnostics(profile: &crate::Profile, status: &Status) -> Vec<crate::Diagnostic> {
    let Some(rule) = profile.rule(RULE) else {
        return Vec::new();
    };
    findings(status)
        .into_iter()
        .map(|(_, message)| {
            crate::Diagnostic::for_rule(rule, crate::Severity::Error, "", None, message).at(
                Some(LOCK_FILE.to_owned()),
                None,
                None,
            )
        })
        .collect()
}

// -------------------------------------------------------- record, accept

type Ids = BTreeMap<(String, String), usize>;

/// The interned identity of an entry: its name and its inputs.
fn id_of(ids: &mut Ids, name: &str, inputs: &BTreeMap<String, String>) -> usize {
    let next = ids.len();
    *ids.entry((name.to_owned(), digest(inputs))).or_insert(next)
}

fn entries_of(ids: &mut Ids, lock: &Lock) -> Vec<Entry> {
    lock.entries
        .iter()
        .map(|e| Entry {
            id: id_of(ids, &e.name, &e.inputs),
            strength: 0,
        })
        .collect()
}

fn unreadable(current: &[Current]) -> Option<String> {
    let bad: Vec<String> = current
        .iter()
        .filter(|c| !c.problems.is_empty())
        .map(|c| format!("`{}`: {}", c.name, c.problems.join("; ")))
        .collect();
    (!bad.is_empty()).then(|| format!("cannot read: {}", bad.join(", ")))
}

fn step(disposition: Disposition, inputs: &BTreeMap<String, String>) -> Step {
    Step {
        disposition,
        to: digest(inputs),
        moved: Vec::new(),
        reason: None,
        evidence: Vec::new(),
    }
}

/// Lock the entries that are declared and not locked yet.
///
/// The new lock must conserve the old one (`registry::conserves` with no
/// amendment): a locked entry that changed or disappeared is refused, and
/// nothing is written. A lock entry whose history disagrees with its inputs
/// is refused too (`binding::same_bytes`).
///
/// # Errors
/// An entry cannot be read, or a locked entry changed, disappeared or is
/// inconsistent; the message names them.
pub fn record(lock: &Lock, current: &[Current]) -> Result<Lock, String> {
    if let Some(why) = unreadable(current) {
        return Err(why);
    }
    let mut new = lock.clone();
    for c in current {
        if !lock.entries.iter().any(|e| e.name == c.name) {
            new.entries.push(LockEntry {
                name: c.name.clone(),
                inputs: c.inputs.clone(),
                history: vec![step(Disposition::Initial, &c.inputs)],
            });
        }
    }
    // What the lock would hold if every locked entry followed the source.
    let mut ids = Ids::new();
    let old_entries = entries_of(&mut ids, lock);
    let mut now = Vec::new();
    for c in current {
        let id = id_of(&mut ids, &c.name, &c.inputs);
        now.push(Entry { id, strength: 0 });
    }
    let mut refused = Vec::new();
    for (locked, old) in lock.entries.iter().zip(&old_entries) {
        if !registry::conserves(core::slice::from_ref(old), &now, &[]) {
            refused.push(format!(
                "`{}` {}",
                locked.name,
                if current.iter().any(|c| c.name == locked.name) {
                    "changed"
                } else {
                    "is no longer declared"
                }
            ));
        }
    }
    if refused.is_empty() {
        let status = status(current, lock);
        for (name, state) in &status.entries {
            if *state == State::Inconsistent {
                refused.push(format!("`{name}` is inconsistent with its history"));
            }
        }
    }
    if refused.is_empty() {
        Ok(new)
    } else {
        Err(format!(
            "refusing to record: {}; decide what happens to the stored bytes and use --accept <name> --disposition <identical|rewritten|migrated|retired> --reason \"...\"",
            refused.join(", ")
        ))
    }
}

/// What `--accept` records.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Acceptance<'a> {
    /// The entry.
    pub name: &'a str,
    /// What happens to the stored bytes.
    pub disposition: Disposition,
    /// Why; not empty.
    pub reason: &'a str,
    /// Optional pointers supporting the reason.
    pub evidence: &'a [String],
}

/// Record a disposition for an entry that changed (or, with `retired`, was
/// removed from the declarations).
///
/// The disposition is the amendment of `registry::conserves(old, new,
/// amended)`; `registry::kept` refuses it for an entry that did not change.
///
/// # Errors
/// The reason is empty, the entry is unchanged, unlocked, unreadable,
/// inconsistent, or the disposition does not fit its situation.
pub fn accept(lock: &Lock, current: &[Current], how: &Acceptance<'_>) -> Result<Lock, String> {
    let name = how.name;
    if how.reason.trim().is_empty() {
        return Err("a disposition needs a non-empty --reason".to_owned());
    }
    if how.disposition == Disposition::Initial {
        return Err("`initial` is written by --record, not accepted".to_owned());
    }
    let Some(position) = lock.entries.iter().position(|e| e.name == name) else {
        return Err(if current.iter().any(|c| c.name == name) {
            format!("`{name}` is declared and not locked; use --record")
        } else {
            format!("`{name}` is neither locked nor declared")
        });
    };
    let Some(old) = lock.entries.get(position) else {
        return Err(format!("`{name}` is not locked"));
    };
    let declared = current.iter().find(|c| c.name == name);
    let mut new = lock.clone();
    let mut ids = Ids::new();
    let old_id = id_of(&mut ids, &old.name, &old.inputs);
    match (how.disposition, declared) {
        (Disposition::Retired, Some(_)) => {
            return Err(format!(
                "`{name}` is still declared; `retired` is for an entry whose declaration was removed"
            ));
        }
        (Disposition::Retired, None) => {
            new.entries.remove(position);
            new.retired.push(Retired {
                name: name.to_owned(),
                last: old
                    .history
                    .last()
                    .map_or_else(|| digest(&old.inputs), |s| s.to.clone()),
                reason: how.reason.to_owned(),
                evidence: how.evidence.to_vec(),
            });
        }
        (_, None) => {
            return Err(format!(
                "`{name}` is no longer declared; its disposition is `retired`"
            ));
        }
        (_, Some(c)) => {
            if !c.problems.is_empty() {
                return Err(format!(
                    "`{name}` cannot be read: {}",
                    c.problems.join("; ")
                ));
            }
            if state_of(c, Some(old)) == State::Inconsistent {
                return Err(format!(
                    "lock entry `{name}` is inconsistent with its history; restore it from version control"
                ));
            }
            let moved = moved(&old.inputs, &c.inputs);
            let new_id = id_of(&mut ids, &c.name, &c.inputs);
            let after = [Entry {
                id: new_id,
                strength: 0,
            }];
            // A disposition names a change that happened.
            if registry::kept(&after, old_id, 0) {
                return Err(format!(
                    "`{name}` did not change; a disposition cannot be recorded in advance"
                ));
            }
            let mut recorded = step(how.disposition, &c.inputs);
            recorded.moved = moved;
            recorded.reason = Some(how.reason.to_owned());
            recorded.evidence = how.evidence.to_vec();
            if let Some(entry) = new.entries.get_mut(position) {
                entry.inputs = c.inputs.clone();
                entry.history.push(recorded);
            }
        }
    }
    // The whole lock must conserve the old one once the entry is amended.
    let old_all = entries_of(&mut ids, lock);
    let new_all = entries_of(&mut ids, &new);
    if registry::conserves(&old_all, &new_all, &[old_id]) {
        Ok(new)
    } else {
        Err(format!("refusing to rewrite the lock for `{name}`"))
    }
}

#[cfg(test)]
mod tests;
