//! From the source of a crate and its laws to what the verifier reads.
//!
//! The functions of the author stay as they are. What tauten adds stands below the condition of the verifier, so the compiler of the
//! product does not see it, except that some names are made public; and [`crate::same`] asks that compiler whether the copy is still
//! the same program.
//!
//! **A function whose body is its specification** gets a twin: the same body, read by the verifier as a specification. The function
//! has to show that it answers as its twin does. So a twin that says something else, for whatever reason, is a proof that fails.
use crate::names::{hash, hex};
use crate::report::{Message, Report};
use crate::written::{self, Behind, Bytes, Function, Implementation, Place, VERIFIER, Written, as_names};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::ops::RangeInclusive;
use tauten_rules::{About, At, Duties, Law, Need, Spot};

/// Why the verifier is not given the source.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Obstacle {
    pub at: At,
    pub why: String,
}
impl fmt::Display for Obstacle {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { write!(f, "{}: {}", self.at, self.why) }
}

/// One law about one function.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Claim {
    /// The functions of the two statements in the input of the verifier: of the law, and that the function takes every input. Their
    /// names hold the id.
    pub statements: [String; 2],
    /// The function that it is about, as the result prints it: package and name.
    pub subject: String,
    /// The law, by its name and as the compiler prints it.
    pub law: String,
    pub printed: String,
    pub spot: Option<Spot>,
    /// The copy of the law that has to fail.
    pub opposite: String,
    /// The lines of the law.
    pub file: String,
    pub lines: RangeInclusive<u32>,
    /// What the law leads to, as the compiler prints it, and where it stands.
    pub needs: Vec<(String, Option<Spot>)>,
}

/// Something that the source tells the verifier not to look into.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Trusted {
    /// As the compiler prints it, with what it is.
    pub name: String,
    pub at: At,
    /// The verifier lists functions, and no types.
    pub listed: bool,
}

/// What the verifier reads.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Prepared {
    pub files: BTreeMap<String, String>,
    pub claims: Vec<Claim>,
    /// This one and the next ones by where the name of each is written: two functions can have one name, or one line.
    pub trusted: BTreeMap<Spot, Trusted>,
    /// What a law leads to and nothing is said of the answer of, and why.
    pub silent: BTreeMap<Spot, String>,
    /// What the verifier is not shown the body of, since it cannot read it, and why: what a law leads to, or a law.
    pub unread: BTreeMap<Spot, String>,
    /// Those of them that the manifest waives: nothing is known of them, and nobody has to show anything.
    pub waived: BTreeSet<Spot>,
    /// More copies, in which functions have no body. Each function that a law is about is hidden in one of them.
    pub hidden: Vec<Hidden>,
    /// The items of `unread`.
    untold: BTreeSet<Spot>,
    areas: Vec<Area>,
}

/// A copy in which nothing is known of these functions, only that each gives one answer of its type, and leaves one thing behind each
/// `&mut` parameter, for one input. A law that holds here holds of every function in their place, so it says nothing about them.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Hidden {
    /// As [`Claim::subject`]. With a reason if it could not be written down that one input gives one answer: then a law that fails
    /// here may fail for that.
    pub subjects: BTreeMap<String, Option<String>>,
    pub files: BTreeMap<String, String>,
    areas: Vec<Area>,
}

/// Which item a part of the copy belongs to.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Area {
    file: String,
    bytes: Bytes,
    item: Spot,
}

/// How often the verifier could not read an item, and what it said at last. Each time it is given less of it.
pub type Given = BTreeMap<Spot, (usize, String)>;

/// `root`: which of the files the compiler is given. `files`: every file that it read, by the path in the facts.
pub fn prepare(root: &str, files: &BTreeMap<String, String>, duties: &Duties, given: &Given) -> Result<Prepared, Vec<Obstacle>> {
    let (mut p, annotated) = copy(root, files, duties, given, &BTreeSet::new())?;
    for group in together(duties, &annotated) {
        let (c, _) = copy(root, files, duties, given, &group)?;
        let named = duties.laws.iter().flat_map(|l| &l.about).filter(|a| a.spot.as_ref().is_some_and(|s| group.contains(s)));
        let unknown = |a: &About| a.spot.as_ref().and_then(|s| c.silent.get(s)).cloned();
        p.hidden.push(Hidden { subjects: named.map(|a| (format!("{}::{}", duties.package, a.name), unknown(a))).collect(), files: c.files, areas: c.areas });
    }
    Ok(p)
}

impl Prepared {
    /// The item that the verifier speaks of when it names this place in the copy.
    fn item_at(&self, s: &Spot) -> Option<&Spot> { innermost(&self.areas, s) }

    /// Holds what the source tells the verifier to trust against what the verifier says that it trusts, one by one. Gives what does not
    /// fit together. A type it does not list, so a type counts as soon as the source has it.
    pub fn disagree(&self, listed: &[Message]) -> Vec<String> {
        let mut found = vec![];
        let mut times: BTreeMap<&Spot, usize> = BTreeMap::new();
        for m in listed {
            let item = m.spots.first().and_then(|s| self.item_at(s));
            match item {
                Some(i) if self.trusted.get(i).is_some_and(|t| t.listed) => *times.entry(i).or_default() += 1,
                // A function of which it was told nothing, because it cannot read it. No law that leads there counts.
                Some(i) if self.untold.contains(i) => {}
                _ => found.push(format!("the verifier takes something on trust that the source does not declare: {}", m.text)),
            }
        }
        for (spot, t) in self.trusted.iter().filter(|(_, t)| t.listed) {
            match times.get(spot) {
                Some(1) => {}
                n => found.push(format!("{}: {} is declared as trusted once, and the verifier names it {} times", t.at, t.name, n.copied().unwrap_or(0))),
            }
        }
        found
    }
}

fn innermost<'a>(areas: &'a [Area], s: &Spot) -> Option<&'a Spot> {
    areas.iter().filter(|a| a.file == s.file && a.bytes.contains(&(s.byte as usize))).min_by_key(|a| a.bytes.len()).map(|a| &a.item)
}

/// The source with a blank for each character of an annotation, and with one for each character of a module for tests too.
pub fn bare(files: &BTreeMap<String, String>, tests: bool) -> Result<BTreeMap<String, String>, Vec<Obstacle>> {
    files.iter().map(|(path, text)| {
        let w = read(path, text).map_err(|o| vec![o])?;
        let mut text = text.clone();
        for r in w.annotations.iter().chain(w.tests.iter().filter(|_| tests)) {
            // As many bytes, and the same lines: then every place below it is where it was.
            let new: String = text[r.clone()].chars().map(|c| if matches!(c, '\n' | '\r') { c } else { ' ' }).collect();
            let wide = r.len() - new.len();
            text.replace_range(r.clone(), &(new + &" ".repeat(wide)));
        }
        Ok((path.clone(), text))
    }).collect()
}

fn read(path: &str, text: &str) -> Result<Written, Obstacle> {
    let at = |line| At { file: path.to_owned(), line };
    if !path.ends_with(".rs") || text.starts_with('\u{feff}') {
        return Err(Obstacle { at: at(1), why: "only files of Rust without a mark of the byte order are handed to the verifier".into() });
    }
    written::read(text).map_err(|(line, why)| Obstacle { at: at(line), why })
}

/// What the verifier could not read, of an item that can be given to it in another way. Empty: nothing more can be done.
pub fn blamed(p: &Prepared, hidden: Option<usize>, r: &Report) -> Given {
    let areas = hidden.map_or(&p.areas, |n| &p.hidden[n].areas);
    let mut found = Given::new();
    // It may have tried some proofs before it stopped, and one that fails is no reason to give it less.
    for m in r.messages.iter().filter(|m| !m.proof) {
        if let Some(item) = m.spots.iter().find_map(|s| innermost(areas, s)) {
            found.entry(item.clone()).or_insert((1, m.text.clone()));
        }
    }
    found
}

/// The functions that laws are about, in groups that are hidden in one copy. Two are together only if no law about one leads to
/// the other: else the law could fail for the wrong one. What an annotation names is in no fact, so a law that leads to another
/// annotated function has its function hidden alone.
fn together<'a>(duties: &'a Duties, annotated: &BTreeSet<Spot>) -> Vec<BTreeSet<&'a Spot>> {
    let mut groups: Vec<(bool, BTreeSet<&Spot>)> = vec![];
    let all: BTreeSet<&Spot> = duties.laws.iter().flat_map(|l| &l.about).filter_map(|a| a.spot.as_ref()).collect();
    let needs = |f: &Spot| -> BTreeSet<&Spot> {
        let laws = duties.laws.iter().filter(|l| l.about.iter().any(|a| a.spot.as_ref() == Some(f)));
        laws.flat_map(|l| &l.needs).filter_map(|n| n.spot.as_ref()).filter(|n| *n != f).collect()
    };
    for f in all {
        let own = needs(f);
        let alone = own.iter().any(|n| annotated.contains(*n));
        let apart = |g: &BTreeSet<&Spot>| g.iter().all(|o| !own.contains(*o) && !needs(o).contains(f));
        match groups.iter_mut().find(|(closed, g)| !alone && !closed && apart(g)) {
            Some((_, g)) => drop(g.insert(f)),
            None => groups.push((alone, BTreeSet::from([f]))),
        }
    }
    groups.into_iter().map(|(_, g)| g).collect()
}

/// One copy, and which of the functions that the laws lead to have an annotation of their own.
fn copy(root: &str, files: &BTreeMap<String, String>, duties: &Duties, given: &Given, hidden: &BTreeSet<&Spot>) -> Result<(Prepared, BTreeSet<Spot>), Vec<Obstacle>> {
    let mut obstacles = vec![];
    if !files.contains_key(root) {
        obstacles.push(Obstacle { at: At { file: root.to_owned(), line: 1 }, why: "the compiler did not read the root of the crate".into() });
    }
    let mut p = Prepared {
        files: BTreeMap::new(), claims: vec![], trusted: BTreeMap::new(), silent: BTreeMap::new(), unread: BTreeMap::new(), waived: BTreeSet::new(), hidden: vec![], untold: BTreeSet::new(), areas: vec![],
    };
    let needs: BTreeMap<&Spot, &Need> = duties.laws.iter().flat_map(|l| &l.needs).filter_map(|n| Some((n.spot.as_ref()?, n))).collect();
    let laws: BTreeMap<&Spot, &Law> = duties.laws.iter().filter_map(|l| Some((l.spot.as_ref()?, l))).collect();
    let mut totals = BTreeMap::new();
    for a in duties.laws.iter().flat_map(|l| &l.about) {
        if let Some(s) = &a.spot {
            totals.entry(s).or_insert_with(|| format!("tauten_total_{}", id(duties, &a.name, "")));
        }
    }
    let mut annotated = BTreeSet::new();
    for (path, text) in files {
        let w = match read(path, text) {
            Ok(w) => w,
            Err(o) => {
                obstacles.push(o);
                continue;
            }
        };
        let mut f = Copying { path, text, w: &w, duties, given, needs: &needs, laws: &laws, totals: &totals, hidden, edits: vec![], alike: BTreeSet::new(), out: &mut p, annotated: &mut annotated };
        f.all();
        let edits = std::mem::take(&mut f.edits);
        let (new, areas) = edited(path, text, &w, edits);
        p.files.insert(path.clone(), new);
        p.areas.extend(areas);
    }
    for law in &duties.laws {
        if law.spot.is_none() {
            let why = "a macro writes it, and the verifier is given only what the author wrote";
            obstacles.push(Obstacle { at: law.at.clone(), why: format!("the law `{}`: {why}", law.printed) });
        }
    }
    if obstacles.is_empty() { Ok((p, annotated)) } else { Err(obstacles) }
}

fn id(duties: &Duties, subject: &str, law: &str) -> String { hex(&hash(format!("{}\n{subject}\n{law}", duties.package).as_bytes()))[..32].to_owned() }

/// What is added at a place, or put there, and for which item.
struct Edit {
    bytes: Bytes,
    text: String,
    item: Option<Spot>,
    /// Does it go behind what else goes there? A `pub` stands below the attributes.
    last: bool,
}

struct Copying<'a> {
    path: &'a str,
    text: &'a str,
    w: &'a Written,
    duties: &'a Duties,
    given: &'a Given,
    needs: &'a BTreeMap<&'a Spot, &'a Need>,
    laws: &'a BTreeMap<&'a Spot, &'a Law>,
    /// The name of the statement that a function takes every input.
    totals: &'a BTreeMap<&'a Spot, String>,
    hidden: &'a BTreeSet<&'a Spot>,
    edits: Vec<Edit>,
    /// The modules that have [`ALIKE`].
    alike: BTreeSet<String>,
    out: &'a mut Prepared,
    annotated: &'a mut BTreeSet<Spot>,
}

fn attribute(what: &str) -> String { format!("#[cfg_attr({VERIFIER}, {what})] ") }
/// An item for the verifier, in its own language.
fn item(what: &str) -> String { format!(" #[cfg({VERIFIER})] ::vstd::prelude::verus! {{ {what} }} ") }
fn specification(what: &str) -> String { attribute(&format!("::vstd::prelude::verus_spec({what})")) }

/// What the verifier is given of a function that a law leads to. With each refusal the next one.
#[derive(Clone, Copy, PartialEq, Eq)]
enum How {
    /// A twin in the same place, or outside of the implementation: a type of another crate takes no function of ours.
    Twin { outside: bool },
    /// Its own `verus_spec`.
    AsItIs,
    /// Its body is shown to end and not to fail, and nothing is said of its answer.
    Silent,
    /// Nothing is known of it.
    Unread,
}

impl Copying<'_> {
    fn spot(&self, name: &Bytes) -> Spot { Spot { file: self.path.to_owned(), byte: u32::try_from(name.start).unwrap_or(u32::MAX) } }
    fn refused(&self, s: &Spot) -> (usize, String) { self.given.get(s).cloned().unwrap_or_default() }
    fn add(&mut self, at: usize, text: String, item: &Spot) { self.edits.push(Edit { bytes: at..at, text, item: Some(item.clone()), last: false }) }
    fn open(&mut self, opened: &written::Opened, item: &Spot) {
        if let Some((bytes, text)) = opened {
            self.edits.push(Edit { bytes: bytes.clone(), text: text.clone(), item: Some(item.clone()), last: true });
        }
    }
    /// Takes the annotations in these bytes away. The lines stay.
    fn bare(&mut self, within: &Bytes, item: &Spot) {
        for r in self.w.annotations.iter().filter(|r| within.start <= r.start && r.end <= within.end) {
            let lines = "\n".repeat(self.text[r.clone()].matches('\n').count());
            self.edits.push(Edit { bytes: r.clone(), text: lines, item: Some(item.clone()), last: false });
        }
    }

    fn all(&mut self) {
        let w = self.w;
        // The names of the verifier, in each module; on a line that is there.
        for n in &w.starts {
            self.edits.push(Edit { bytes: *n..*n, text: format!("#[cfg({VERIFIER})] use ::vstd::prelude::*; "), item: None, last: false });
        }
        // A specification is read in every module, and so is what it names.
        for (bytes, text) in &w.fields {
            self.edits.push(Edit { bytes: bytes.clone(), text: text.clone(), item: None, last: true });
        }
        let mut needed = BTreeSet::new();
        for f in &w.functions {
            let spot = self.spot(&f.name);
            if let (Place::Implementation(n), true) = (f.place, self.needs.contains_key(&spot) || f.trusted) {
                needed.insert(n);
            }
        }
        needed.extend(w.constants.iter().filter(|c| self.needs.contains_key(&self.spot(&c.name))).filter_map(|c| c.within));
        for (n, i) in w.implementations.iter().enumerate() {
            self.implementation(i, needed.contains(&n));
        }
        for c in &w.constants {
            self.constant(c);
        }
        for t in &w.types {
            let spot = self.spot(&t.name);
            if t.trusted {
                let at = At { file: self.path.to_owned(), line: line(self.text, t.head) };
                self.out.trusted.insert(spot, Trusted { name: format!("the type `{}`", self.printed(&t.name)), at, listed: false });
            } else if self.refused(&spot).0 > 0 {
                self.add(t.head, attribute("verifier::external"), &spot);
            }
        }
        for f in &w.functions {
            self.function(f, &needed);
        }
    }

    /// As the compiler prints it; or by its place, for what it does not name there.
    fn printed(&self, name: &Bytes) -> String {
        let spot = self.spot(name);
        let known = self.duties.names.iter().find(|(s, _)| *s == spot).map(|(_, n)| n.clone());
        known.unwrap_or_else(|| self.text[name.clone()].to_owned())
    }

    /// One that stands in a pattern is in no fact, so each is handed over until the verifier cannot read it.
    fn constant(&mut self, c: &written::Constant) {
        let spot = self.spot(&c.name);
        let read = self.refused(&spot).0 == 0;
        if read || self.needs.contains_key(&spot) {
            self.open(&c.opened, &spot);
        }
        // One of an implementation goes the way of the implementation.
        if c.within.is_none() {
            self.add(c.head, attribute(if read { "::vstd::prelude::verus_verify" } else { "verifier::external" }), &spot);
        }
    }

    fn implementation(&mut self, i: &Implementation, needed: bool) {
        let spot = self.spot(&i.whole);
        let refused = self.refused(&spot).0;
        if !needed {
            // An implementation of a trait goes as a whole; the functions of another one each by itself.
            if i.by.is_some() {
                self.add(i.head, attribute("verifier::external"), &spot);
            }
            return;
        }
        self.add(i.head, attribute("::vstd::prelude::verus_verify"), &spot);
        if let (0, Some(text)) = (refused, no_promise(i)) {
            self.add(i.whole.end, item(&text), &spot);
        }
    }

    fn function(&mut self, f: &Function, needed: &BTreeSet<usize>) {
        let spot = self.spot(&f.name);
        let name = self.text[f.name.clone()].to_owned();
        let (refused, why) = self.refused(&spot);
        if f.trusted {
            let at = At { file: self.path.to_owned(), line: *f.lines.start() };
            self.out.trusted.insert(spot.clone(), Trusted { name: format!("the function `{}`", self.printed(&f.name)), at, listed: true });
        }
        if let Some(law) = self.laws.get(&spot).copied() {
            return self.law(f, law, &spot, refused, &why);
        }
        let need = self.needs.get(&spot).copied();
        let implementation = match f.place {
            Place::Implementation(n) => Some(&self.w.implementations[n]),
            _ => None,
        };
        let of_a_trait = f.place == Place::Trait || implementation.is_some_and(|i| i.by.is_some());
        let Some(need) = need else {
            if f.trusted {
                return;
            }
            let with_the_others = matches!(f.place, Place::Implementation(n) if of_a_trait && !needed.contains(&n));
            self.bare(&f.whole, &spot);
            if !of_a_trait {
                self.add(f.head, attribute("verifier::external"), &spot);
            } else if !with_the_others && refused > 0 {
                self.add(f.head, attribute("verifier::external_body"), &spot);
                self.out.untold.insert(spot.clone());
            }
            return;
        };
        if !of_a_trait {
            self.open(&f.opened, &spot);
        }
        if let Some(total) = self.totals.get(&spot) {
            self.total(f, implementation, total, &spot);
        }
        if self.hidden.contains(&spot) {
            return self.hide(f, implementation, &name, refused, &spot);
        }
        let twin = |outside| How::Twin { outside };
        let ways: &[How] = match () {
            () if f.trusted => &[How::AsItIs],
            () if f.specified.is_some() => &[How::AsItIs, How::Unread],
            () if f.answers.is_none() || f.winding.is_some() || f.place == Place::Trait => &[How::Silent, How::Unread],
            () if of_a_trait => &[twin(false), twin(true), How::Silent, How::Unread],
            () => &[twin(false), How::Silent, How::Unread],
        };
        let how = ways[refused.min(ways.len() - 1)];
        match how {
            How::AsItIs => drop(self.annotated.insert(spot.clone())),
            How::Twin { outside } => self.twin(f, implementation, &name, outside, &spot),
            How::Silent => {
                let why = match (&f.answers, f.winding) {
                    (None, _) => "it is called for what it changes".to_owned(),
                    (_, Some(w)) => format!("it has {w}"),
                    _ => format!("its body cannot be a specification ({why})"),
                };
                self.out.silent.insert(spot.clone(), why);
                // The verifier takes no end of a value that does not promise this, and then it has to show it.
                if implementation.and_then(|i| i.by.as_ref()).is_some_and(|(_, name, _)| name == "Drop") {
                    self.add(f.head, specification("opens_invariants none no_unwind"), &spot);
                }
            }
            How::Unread => {
                self.bare(&f.whole, &spot);
                self.add(f.head, attribute("verifier::external_body"), &spot);
                self.out.unread.insert(spot.clone(), why);
                self.out.untold.insert(spot.clone());
                if need.waived {
                    self.out.waived.insert(spot.clone());
                }
            }
        }
    }

    /// The function of the same body that the verifier reads as a specification, and that the function answers as it does.
    fn twin(&mut self, f: &Function, i: Option<&Implementation>, name: &str, outside: bool, spot: &Spot) {
        let (plain, answers) = (plain(name), f.answers.as_deref().unwrap_or("()"));
        let of = i.map_or("", |i| i.of.as_str());
        // Outside of its implementation `self` is a parameter as the others, and `Self` is written out.
        let (own, whole) = (format!("({of})"), [("self", "tauten_self"), ("Self", of)]);
        let with: &[(&str, &str)] = if outside { &whole } else { &[] };
        let takes: Vec<String> = f.takes.iter().map(|p| match (p.receiver, outside) {
            (true, false) if p.of == "Self" => "self".into(),
            (true, false) => format!("self: {}", p.of),
            (true, true) => format!("tauten_self: {}", word(&p.of, "Self", &own)),
            (false, _) => format!("{}: {}", raw(p.name.as_deref().unwrap_or("_")), if outside { word(&p.of, "Self", &own) } else { p.of.clone() }),
        }).collect();
        let call = f.takes.iter().map(|p| if p.receiver { if outside { "tauten_self".into() } else { "self".into() } } else { raw(p.name.as_deref().unwrap_or("_")) }).collect::<Vec<String>>().join(", ");
        let answers_here = if outside { word(answers, "Self", &own) } else { answers.to_owned() };
        let Some(body) = as_names(&self.text[f.body.clone()], with) else { return };
        let (generics, bounds, takes) = (&f.generics, &f.bounds, takes.join(", "));
        // In a specification a number that is written without a type has none, and the type of the answer does not reach it.
        let new = format!(
            "#[vstd::contrib::auto_spec] pub fn tauten_twin_{plain}{generics}({takes}) -> {answers_here} {bounds} {{ let tauten_answer: {answers_here} = {body}; tauten_answer }}"
        );
        let own = if i.is_some() && !outside { "Self::" } else { "" };
        // A specification that names the function means this.
        let named = i.is_none_or(|i| i.by.is_none());
        let (at, new) = placed(f, i, outside, new);
        self.add(at, item(&new), spot);
        if named {
            let named = format!(" pub open spec fn tauten_spec_{plain}{generics}({takes}) -> {answers_here} {bounds} {{ {own}tauten_twin_{plain}({call}) }}");
            self.add(beside(f, i), item(&named), spot);
            self.add(f.head, attribute(&format!("verifier::when_used_as_spec(tauten_spec_{plain})")), spot);
        }
        let call = f.takes.iter().map(|p| p.name.clone().unwrap_or_default()).collect::<Vec<_>>().join(", ");
        let twin = match i {
            Some(i) if !outside => format!("<{}>::tauten_twin_{plain}", i.of),
            _ => format!("tauten_twin_{plain}"),
        };
        self.add(f.head, specification(&format!("tauten_answer => ensures tauten_answer == {twin}({call})")), spot);
    }

    /// Takes the body and the annotations of a function away. What is left is that for the same input it gives the same answer, and
    /// leaves the same behind each `&mut` parameter. Without that, `f(x) == f(x)` would seem to say something about `f`.
    fn hide(&mut self, f: &Function, i: Option<&Implementation>, name: &str, refused: usize, spot: &Spot) {
        self.bare(&f.whole, spot);
        self.add(f.head, attribute("verifier::external_body"), spot);
        let outside = refused % 2 == 1 && i.is_some_and(|i| i.by.is_some());
        let of = i.map_or(String::new(), |i| format!("({})", i.of));
        let within = |t: &str| if outside { word(t, "Self", &of) } else { t.to_owned() };
        let (mut takes, mut call) = (vec![], vec![]);
        for (n, p) in f.takes.iter().enumerate() {
            // What is known could not name it. So nothing is, and nobody may take a law that fails for one that depends on the answer.
            let Some(name) = &p.name else { return drop(self.out.silent.insert(spot.clone(), "it has a pattern as a parameter".into())) };
            let (of, value) = match &p.behind {
                None => match written::many(&p.of) {
                    Some(t) => (format!("::vstd::prelude::Seq<{}>", within(&t)), format!("{name}@")),
                    None => (within(&p.of), name.clone()),
                },
                Some(Behind::One(t)) => (within(t), format!("*old({name})")),
                Some(Behind::Many(t)) => (format!("::vstd::prelude::Seq<{}>", within(t)), format!("old({name})@")),
            };
            takes.push(format!("tauten_{n}: {of}"));
            call.push(value);
        }
        let (takes, call, plain) = (takes.join(", "), call.join(", "), plain(name));
        let own = match i {
            Some(i) if !outside => format!("<{}>::", i.of),
            _ => String::new(),
        };
        let (generics, bounds) = (&f.generics, &f.bounds);
        let (mut specs, mut facts) = (vec![], vec![]);
        let mut unknown = |what: &str, of: &str, is: String| {
            specs.push(format!("pub uninterp spec fn tauten_any_{plain}{what}{generics}({takes}) -> {of} {bounds};"));
            facts.push(format!("{is} == {own}tauten_any_{plain}{what}({call})"));
        };
        if let Some(answers) = &f.answers {
            unknown("", &within(answers), "tauten_answer".into());
        }
        for (n, p) in f.takes.iter().enumerate() {
            match (&p.name, &p.behind) {
                (Some(name), Some(Behind::One(t))) => unknown(&format!("_{n}"), &within(t), format!("*final({name})")),
                (Some(name), Some(Behind::Many(t))) => unknown(&format!("_{n}"), &format!("::vstd::prelude::Seq<{}>", within(t)), format!("final({name})@")),
                _ => {}
            }
        }
        if facts.is_empty() {
            return;
        }
        // The body of another function may name it as a specification.
        let changes = f.takes.iter().any(|p| p.behind.is_some());
        if let (false, Some(answers), true) = (changes, &f.answers, i.is_none_or(|i| i.by.is_none())) {
            let as_written: Vec<String> = f.takes.iter().enumerate().map(|(n, p)| match p.receiver {
                true if p.of == "Self" => "self".into(),
                true => format!("self: {}", p.of),
                false => format!("tauten_{n}: {}", p.of),
            }).collect();
            let names: Vec<String> = f.takes.iter().enumerate().map(|(n, p)| match (p.receiver, written::many(&p.of)) {
                (true, _) => "self".into(),
                (_, Some(_)) => format!("tauten_{n}@"),
                _ => format!("tauten_{n}"),
            }).collect();
            let named = format!("pub open spec fn tauten_spec_{plain}{generics}({}) -> {answers} {bounds} {{ {own}tauten_any_{plain}({}) }}", as_written.join(", "), names.join(", "));
            self.add(beside(f, i), item(&named), spot);
            self.add(f.head, attribute(&format!("verifier::when_used_as_spec(tauten_spec_{plain})")), spot);
        }
        let (at, new) = placed(f, i, outside, specs.join(" "));
        self.add(at, item(&new), spot);
        let answer = if f.answers.is_some() { "tauten_answer => " } else { "" };
        self.add(f.head, specification(&format!("{answer}ensures {}", facts.join(", "))), spot);
    }

    /// That the function takes every input.
    fn total(&mut self, f: &Function, i: Option<&Implementation>, statement: &str, spot: &Spot) {
        let name = &self.text[f.name.clone()];
        let (path, generics, bounds, at) = match i {
            None if f.place == Place::Trait => return,
            None => (name.to_owned(), "", "", f.whole.end),
            Some(i) => {
                let by = i.by.as_ref().map_or_else(String::new, |(t, ..)| format!(" as {t}"));
                (format!("<{}{by}>::{name}", i.of), i.generics.as_str(), i.bounds.as_str(), i.whole.end)
            }
        };
        self.add(at, item(&format!("proof fn {statement}{generics}() {bounds} ensures forall|a| ::vstd::prelude::call_requires({path}, a) {{}}")), spot);
    }

    /// Claims the law and its opposite.
    fn law(&mut self, f: &Function, law: &Law, spot: &Spot, refused: usize, why: &str) {
        let name = self.text[f.name.clone()].to_owned();
        let bad = match () {
            () if !f.mark => Some(format!("the mark of a law is written `#[cfg_attr({}, tauten::law)]`", written::READER)),
            () if f.place != Place::Module => Some("a law is a function of a module, and no method".into()),
            () if f.specified.is_some() || f.trusted => Some("a law has no annotation: what is claimed of it, tauten writes".into()),
            () if refused > 0 => Some(format!("the verifier cannot read it: {why}")),
            () => None,
        };
        if let Some(why) = bad {
            self.bare(&f.whole, spot);
            self.add(f.head, attribute("verifier::external"), spot);
            self.out.unread.insert(spot.clone(), why);
        } else {
            self.add(f.head, specification("tauten_held => ensures tauten_held"), spot);
            // Without the comments and the ends of lines.
            let rest = self.text[f.rest.clone()].parse::<proc_macro2::TokenStream>().map(|t| t.to_string()).unwrap_or_default();
            let statement = id(self.duties, "", &law.name);
            let says = format!("ensures forall|a| ::vstd::prelude::call_requires({name}, a), forall|a, held: bool| ::vstd::prelude::call_ensures({name}, a, held) ==> held");
            let new = format!(" #[cfg({VERIFIER})] #[::vstd::prelude::verus_spec(tauten_held => ensures !tauten_held)] fn tauten_not_{}{rest}{}", plain(&name), item(&format!("proof fn tauten_holds_{statement}() {says} {{}}")));
            self.add(f.whole.end, new, spot);
        }
        let module = law.printed.rsplit_once("::").map_or(String::new(), |(m, _)| format!("{m}::"));
        if !self.hidden.is_empty() && self.alike.insert(module.clone()) {
            self.add(f.whole.end, format!(" #[cfg({VERIFIER})] mod tauten_alike {{ extern crate std as tauten_std; {} }} {}", item(ALIKE), item(ALIKE_HERE)), spot);
        }
        for about in &law.about {
            let total = about.spot.as_ref().and_then(|s| self.totals.get(s)).cloned().unwrap_or_default();
            self.out.claims.push(Claim {
                statements: [format!("tauten_holds_{}", id(self.duties, "", &law.name)), total],
                subject: format!("{}::{}", self.duties.package, about.name),
                law: format!("{}::{}", self.duties.package, law.name),
                printed: law.printed.clone(),
                spot: law.spot.clone(),
                opposite: format!("{module}tauten_not_{}", plain(&name)),
                file: self.path.to_owned(),
                lines: f.lines.clone(),
                needs: law.needs.iter().map(|n| (n.printed.clone(), n.spot.clone())).collect(),
            });
        }
    }
}

/// In a copy where functions are hidden, two containers with the same content are one value. The verifier does not know that, and
/// then `f(a) == f(b)` would fail for two of them that are made alike, and the law would seem to need the answer of `f`. Whatever is
/// assumed here can only make a law hold that says nothing, and that is red; nothing is shown in such a copy.
const ALIKE: &str = "use ::vstd::prelude::*; \
    pub broadcast axiom fn vec<T>(a: tauten_std::vec::Vec<T>, b: tauten_std::vec::Vec<T>) ensures (#[trigger] a@) =~= (#[trigger] b@) ==> a == b; \
    pub broadcast axiom fn deque<T>(a: tauten_std::collections::VecDeque<T>, b: tauten_std::collections::VecDeque<T>) ensures (#[trigger] a@) =~= (#[trigger] b@) ==> a == b; \
    pub broadcast axiom fn map<K, V>(a: tauten_std::collections::BTreeMap<K, V>, b: tauten_std::collections::BTreeMap<K, V>) ensures (#[trigger] a@) =~= (#[trigger] b@) ==> a == b; \
    pub broadcast axiom fn set<K>(a: tauten_std::collections::BTreeSet<K>, b: tauten_std::collections::BTreeSet<K>) ensures (#[trigger] a@) =~= (#[trigger] b@) ==> a == b; \
    pub broadcast axiom fn string(a: tauten_std::string::String, b: tauten_std::string::String) ensures (#[trigger] a@) =~= (#[trigger] b@) ==> a == b; \
    pub broadcast axiom fn text(a: &str, b: &str) ensures (#[trigger] a@) =~= (#[trigger] b@) ==> a == b; \
    pub broadcast axiom fn slice<T>(a: &[T], b: &[T]) ensures (#[trigger] a@) =~= (#[trigger] b@) ==> a == b; \
    pub broadcast axiom fn array<T, const N: usize>(a: [T; N], b: [T; N]) ensures a@.len() == N, b@.len() == N, (#[trigger] a@) =~= (#[trigger] b@) ==> a == b; \
    pub broadcast axiom fn changed<T, const N: usize>(a: [T; N], i: int, t: T) ensures (#[trigger] ::vstd::array::spec_array_update(a, i, t))@.len() == N;";
/// One statement for a module, which takes no second one.
const ALIKE_HERE: &str = "broadcast use {tauten_alike::vec, tauten_alike::deque, tauten_alike::map, tauten_alike::set, tauten_alike::string, tauten_alike::text, tauten_alike::slice, tauten_alike::array, tauten_alike::changed};";

/// The specification that stands for a function has to be in the same block.
fn beside(f: &Function, i: Option<&Implementation>) -> usize { i.map_or(f.whole.end, |i| i.whole.end - 1) }
/// Where the specifications of a function go, and with what around them.
fn placed(f: &Function, i: Option<&Implementation>, outside: bool, text: String) -> (usize, String) {
    match i {
        Some(i) if outside => (i.whole.end, text),
        // Its own implementation, since the one of a trait takes nothing beside the trait.
        Some(i) => (i.whole.end, format!("impl{} {} {} {{ {text} }}", i.generics, i.of, i.bounds)),
        None => (f.whole.end, text),
    }
}

/// The library of the verifier says of some traits what an implementation does, if it promises that. This one promises nothing: what
/// it does its own functions say.
fn no_promise(i: &Implementation) -> Option<String> {
    let (_, name, with) = i.by.as_ref()?;
    let (generics, bounds, of) = (&i.generics, &i.bounds, &i.of);
    let with = with.as_deref().unwrap_or("Self");
    let any = "{ ::vstd::prelude::arbitrary() }";
    let no = |what: &str| format!("open spec fn obeys_{what}_spec() -> bool {{ false }}");
    let (path, says) = match name.as_str() {
        "From" => (format!("convert::FromSpecImpl<{with}>"), format!("{} open spec fn from_spec(tauten_0: {with}) -> Self {any}", no("from"))),
        "PartialEq" => (format!("cmp::PartialEqSpecImpl<{with}>"), format!("{} open spec fn eq_spec(&self, tauten_0: &{with}) -> bool {any}", no("eq"))),
        "PartialOrd" => (format!("cmp::PartialOrdSpecImpl<{with}>"), format!("{} open spec fn partial_cmp_spec(&self, tauten_0: &{with}) -> ::core::option::Option<::core::cmp::Ordering> {any}", no("partial_cmp"))),
        "Ord" => ("cmp::OrdSpecImpl".into(), format!("{} open spec fn cmp_spec(&self, tauten_0: &Self) -> ::core::cmp::Ordering {any}", no("cmp"))),
        "Not" | "Neg" => {
            let f = name.to_lowercase();
            (format!("ops::{name}SpecImpl"), format!("{} open spec fn {f}_req(self) -> bool {{ true }} open spec fn {f}_spec(self) -> <Self as ::core::ops::{name}>::Output {any}", no(&f)))
        }
        "Add" | "Sub" | "Mul" | "Div" | "Rem" | "BitAnd" | "BitOr" | "BitXor" | "Shl" | "Shr" => {
            let f = name.to_lowercase();
            let one = format!("self, tauten_0: {with}");
            (format!("ops::{name}SpecImpl<{with}>"), format!("{} open spec fn {f}_req({one}) -> bool {{ true }} open spec fn {f}_spec({one}) -> <Self as ::core::ops::{name}<{with}>>::Output {any}", no(&f)))
        }
        _ => return None,
    };
    Some(format!("impl{generics} ::vstd::std_specs::{path} for {of} {bounds} {{ {says} }}"))
}

/// Puts the additions in, and says which part of the new text belongs to which item.
fn edited(path: &str, text: &str, w: &Written, mut edits: Vec<Edit>) -> (String, Vec<Area>) {
    // Of two at one place, the one that was asked for first stands first.
    edits.sort_by_key(|e| (e.bytes.start, e.bytes.end, e.last));
    let (mut out, mut from, mut areas, mut moved) = (String::new(), 0, vec![], vec![(0, 0)]);
    for e in edits {
        // An annotation is taken away once.
        if e.bytes.start < from {
            continue;
        }
        out += &text[from..e.bytes.start];
        let start = out.len();
        out += &e.text;
        areas.extend(e.item.map(|item| Area { file: path.to_owned(), bytes: start..out.len(), item }));
        from = e.bytes.end;
        moved.push((from, out.len()));
    }
    out += &text[from..];
    // Where a byte of the source is now.
    let now = |b: usize| {
        let n = moved.partition_point(|(old, _)| *old <= b) - 1;
        moved[n].1 + (b - moved[n].0)
    };
    let items = w.functions.iter().map(|f| (&f.name, &f.whole)).chain(w.types.iter().map(|t| (&t.name, &t.whole))).chain(w.constants.iter().map(|c| (&c.name, &c.whole))).chain(w.implementations.iter().map(|i| (&i.whole, &i.whole)));
    areas.extend(items.map(|(name, whole)| Area {
        file: path.to_owned(),
        bytes: now(whole.start)..now(whole.end),
        item: Spot { file: path.to_owned(), byte: u32::try_from(name.start).unwrap_or(u32::MAX) },
    }));
    (out, areas)
}

fn line(text: &str, byte: usize) -> u32 { u32::try_from(text[..byte].matches('\n').count() + 1).unwrap_or(u32::MAX) }

/// The text with one word put in the place of another.
fn word(text: &str, old: &str, new: &str) -> String {
    match text.parse::<proc_macro2::TokenStream>() {
        Ok(t) if t.to_string().contains(old) => written::with_words(t, &[(old, new)]).to_string(),
        _ => text.to_owned(),
    }
}
fn raw(name: &str) -> String { as_names(name, &[]).unwrap_or_else(|| name.to_owned()) }
fn plain(word: &str) -> &str { word.strip_prefix("r#").unwrap_or(word) }
