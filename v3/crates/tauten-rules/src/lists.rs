//! The lists, each a table with a head, cut at tabs. A line that is not understood is an error, and so is a second line for one name.
use serde::Deserialize;
use serde::de::DeserializeOwned;
use std::collections::BTreeMap;
use std::fmt;
use tauten_facts::Condition;

use crate::judge::Effect;

/// The texts of the lists.
#[derive(Debug, Clone, Copy)]
pub struct Sources<'a> {
    /// The compiler whose definitions the lists name.
    pub toolchain: &'a str,
    pub functions: &'a str,
    pub constructs: &'a str,
    pub kinds: &'a str,
    pub types: &'a str,
    pub endless: &'a str,
    pub items: &'a str,
}

/// The lists of this version of tauten.
pub const BUILT_IN: Sources<'static> = Sources {
    toolchain: include_str!("../lists/toolchain.txt"),
    functions: include_str!("../lists/functions.tsv"),
    constructs: include_str!("../lists/constructs.tsv"),
    kinds: include_str!("../lists/kinds.tsv"),
    types: include_str!("../lists/types.tsv"),
    endless: include_str!("../lists/endless.tsv"),
    items: include_str!("../lists/items.tsv"),
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ListError {
    pub list: &'static str,
    pub why: String,
}
impl fmt::Display for ListError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { write!(f, "the list of {}: {}", self.list, self.why) }
}
impl std::error::Error for ListError {}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub(crate) enum Status {
    Listed,
    /// Kept off by name, with the reason.
    Refused,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub(crate) enum Allowed {
    Yes,
    /// Under the condition of the line.
    When,
    No,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "kebab-case")]
enum Yes {
    Yes,
    No,
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct FunctionLine {
    definition: String,
    status: Status,
    effects: String,
    endless: Yes,
    printed: String,
    why: String,
}
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct ConstructLine {
    construct: String,
    allowed: Allowed,
    when: String,
    effect: String,
    why: String,
}
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct KindLine {
    kind: String,
    data: Yes,
    body: Yes,
    why: String,
}
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct TypeLine {
    definition: String,
    data: Allowed,
    body: Yes,
    printed: String,
    why: String,
}
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct EndlessLine {
    definition: String,
    printed: String,
}
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct ItemLine {
    item: String,
    decided: Yes,
    why: String,
}

#[derive(Debug, Clone)]
pub(crate) struct FunctionRow {
    pub status: Status,
    pub effects: Vec<Effect>,
    /// Does it run for ever if an iterator it is given has no end?
    pub endless: bool,
    pub why: String,
}
#[derive(Debug, Clone)]
pub(crate) struct ConstructRow {
    pub allowed: Allowed,
    /// There is one exactly when `allowed` is `When`.
    pub when: Option<Condition>,
    pub effect: Option<Effect>,
}
#[derive(Debug, Clone)]
pub(crate) struct KindRow {
    pub data: bool,
    pub body: bool,
}
#[derive(Debug, Clone)]
pub(crate) struct TypeRow {
    /// `When`: if the order of its first argument is known.
    pub data: Allowed,
    pub body: bool,
}

/// The lists, as the rules ask them. A function or a type is asked by its crate and its path of definition, joined by `::`.
#[derive(Debug, Clone)]
pub struct Lists {
    pub(crate) toolchain: String,
    pub(crate) functions: BTreeMap<String, FunctionRow>,
    pub(crate) constructs: BTreeMap<String, ConstructRow>,
    pub(crate) kinds: BTreeMap<String, KindRow>,
    pub(crate) types: BTreeMap<String, TypeRow>,
    pub(crate) endless: BTreeMap<String, String>,
    pub(crate) items: BTreeMap<String, String>,
    names: Vec<(&'static str, String, String)>,
}

fn lines<L: DeserializeOwned>(list: &'static str, text: &str) -> Result<Vec<L>, ListError> {
    let mut table = csv::ReaderBuilder::new().delimiter(b'\t').quoting(false).comment(Some(b'#')).from_reader(text.as_bytes());
    let all: Result<Vec<L>, _> = table.deserialize().collect();
    let all = all.map_err(|e| ListError { list, why: e.to_string() })?;
    if all.is_empty() { Err(ListError { list, why: "it has no line".into() }) } else { Ok(all) }
}

/// One row for each name.
fn table<L, R>(list: &'static str, text: &str, row: impl Fn(L) -> Result<(String, String, R), String>) -> Result<BTreeMap<String, R>, ListError>
where
    L: DeserializeOwned,
{
    let mut all = BTreeMap::new();
    for line in lines::<L>(list, text)? {
        let (name, why, row) = row(line).map_err(|why| ListError { list, why })?;
        if why.trim().is_empty() {
            return Err(ListError { list, why: format!("`{name}` has no reason") });
        }
        if all.insert(name.clone(), row).is_some() {
            return Err(ListError { list, why: format!("`{name}` has two lines") });
        }
    }
    Ok(all)
}

/// `-` is none.
fn word<T: DeserializeOwned>(text: &str) -> Result<Option<T>, String> {
    if text == "-" {
        return Ok(None);
    }
    let value: serde::de::value::StrDeserializer<'_, serde::de::value::Error> = serde::de::IntoDeserializer::into_deserializer(text);
    T::deserialize(value).map(Some).map_err(|e| e.to_string())
}

impl Lists {
    pub fn built_in() -> Result<Lists, ListError> { Lists::parse(BUILT_IN) }

    pub fn parse(s: Sources<'_>) -> Result<Lists, ListError> {
        let mut names = vec![];
        for l in lines::<FunctionLine>("functions", s.functions)? {
            names.push(("fn", l.definition, l.printed));
        }
        for l in lines::<TypeLine>("types", s.types)? {
            names.push(("type", l.definition, l.printed));
        }
        for l in lines::<EndlessLine>("endless iterators", s.endless)? {
            names.push(("type", l.definition, l.printed));
        }
        let toolchain = s.toolchain.trim().to_owned();
        if toolchain.is_empty() {
            return Err(ListError { list: "the toolchain", why: "it names none".into() });
        }
        Ok(Lists {
            toolchain,
            functions: table("functions", s.functions, |l: FunctionLine| {
                let effects = l.effects.split(',').map(word::<Effect>).collect::<Result<Vec<_>, _>>()?;
                let row = FunctionRow {
                    status: l.status,
                    effects: effects.into_iter().flatten().collect(),
                    endless: l.endless == Yes::Yes,
                    why: l.why.clone(),
                };
                Ok((l.definition, l.why, row))
            })?,
            constructs: table("constructs", s.constructs, |l: ConstructLine| {
                let when = word::<Condition>(&l.when)?;
                if when.is_some() != (l.allowed == Allowed::When) {
                    return Err(format!("`{}` has a condition without `when`, or `when` without one", l.construct));
                }
                Ok((l.construct, l.why, ConstructRow { allowed: l.allowed, when, effect: word::<Effect>(&l.effect)? }))
            })?,
            kinds: table("kinds of type", s.kinds, |l: KindLine| Ok((l.kind, l.why, KindRow { data: l.data == Yes::Yes, body: l.body == Yes::Yes })))?,
            types: table("types", s.types, |l: TypeLine| Ok((l.definition, l.why, TypeRow { data: l.data, body: l.body == Yes::Yes })))?,
            endless: table("endless iterators", s.endless, |l: EndlessLine| Ok((l.definition, l.printed.clone(), l.printed)))?,
            // A line that nothing decides yet says so, and the reader has no such item.
            items: table("items", s.items, |l: ItemLine| {
                let why = if l.decided == Yes::Yes { l.why.clone() } else { format!("nothing decides it yet: {}", l.why) };
                Ok((l.item, l.why, why))
            })?,
            names,
        })
    }

    /// The compiler whose definitions the lines name.
    pub fn toolchain(&self) -> &str { &self.toolchain }

    /// Every definition that a line names: its kind (`fn` or `type`), the definition, and the path that is printed for it.
    pub fn definitions(&self) -> &[(&'static str, String, String)] { &self.names }

    /// The names of the constructs and of the kinds of type that have a line.
    pub fn compiled_forms(&self) -> impl Iterator<Item = &str> { self.constructs.keys().chain(self.kinds.keys()).map(String::as_str) }
}
