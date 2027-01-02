//! What the functions of a kernel owe, from the facts and the waivers alone (pages 4 and 10).
//!
//! **Who owes.** A function that code of another crate can come to, and whose answer holds a choice.
//!
//! *Can come to* is asked too widely and never too narrowly: what can be reached by a name or through a type, `impl Trait` included;
//! every function of a trait or of an implementation of one; and every function or closure that is handed on as a value, into a
//! constant, a field, an argument or an answer, since nobody follows where it goes. A closure in a function is part of the function.
//!
//! *A choice* is the definition of page 4 of the design: a place of the answer where a `bool` stands, or an enum with more than one
//! variant. The answer is what is returned, and what each `&mut` parameter points to after the call. The search goes through fields,
//! tuples, references, pointers, arrays, slices, every argument of a type of the library and every field that the compiler has of it, private
//! ones too; there is no list of types that are passed over. What it cannot see into counts as a choice. What a derive of the library wrote owes nothing. Whoever owes nothing is named, and why.
//!
//! **What meets it.** A law: a function that is marked, that answers with a `bool`, that no other function of the unit leads to, and
//! that **calls the function it is about**, by what the compiler resolved. The mark alone does nothing for anybody: a marked
//! function that is no law is a fault, and a law counts only for the functions that it calls itself, and not through another one.
//! Or a waiver in the manifest, which is listed and counted.
//!
//! That a law is there says nothing of whether it holds, which an engine has to show, nor of whether it says anything.
use crate::judge::At;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use tauten_facts::{BodyId, DefId, Facts, Function, Parts, Place, TYPES, TypeId, What};

/// An entry of the manifest: this function owes nothing, and why.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Waiver {
    /// As the result prints it: `package::module::function`, `package::module::Type::method`.
    pub function: String,
    pub because: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum State {
    /// The names of the laws that call it.
    Law(Vec<String>),
    /// The reason that the waiver gives.
    Waived(String),
    OwesALaw,
}

/// A function that owes a law.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Owes {
    /// The package and the name.
    pub function: String,
    pub name: String,
    pub at: At,
    pub spot: Option<Spot>,
    /// Where its answer holds a choice, or why nobody can tell.
    pub choice: String,
    pub state: State,
}

/// A function that a law leads to, and that its engine has to have shown as well.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Need {
    /// As the compiler prints it, which is the one name that an engine shares with us.
    pub printed: String,
    /// None for what is not a function of this unit.
    pub at: Option<At>,
    pub constant: bool,
    /// Where its name is written; none for what a macro wrote.
    pub spot: Option<Spot>,
    /// Does the manifest say that it owes no law?
    pub waived: bool,
    /// The functions of the library that it calls itself, as the compiler prints them.
    pub rests: Vec<String>,
}

/// What a law leads to itself: what its engine has to know the answer of, or a law that fails may fail for that.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Led {
    pub printed: String,
    /// None for what is not written in this unit.
    pub spot: Option<Spot>,
    /// As a source of the crate can write it, with its arguments. None where it has no such name.
    pub source: Option<String>,
    /// Of each parameter: is it a unique reference?
    pub unique: Vec<bool>,
}

/// The parameters of a function as the compiler has them, whatever name the source has for a type.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Shape {
    pub spot: Spot,
    pub takes: Vec<Taken>,
}
/// Each type is as a source of the crate can write it.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Taken {
    pub of: String,
    /// Of a unique reference, what it points to.
    pub behind: Option<String>,
    /// Of an array, a slice, a text, or a shared reference to one, what it holds; of a unique reference to one of them too.
    pub many: Option<String>,
}

/// A place in a file, by its bytes.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct Spot {
    pub file: String,
    pub byte: u32,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Law {
    pub name: String,
    pub printed: String,
    pub at: At,
    pub spot: Option<Spot>,
    /// The functions that it calls itself and that owe a law; if it calls none of these, every function of the unit that it calls.
    pub about: Vec<About>,
    /// Every function and constant of the product that it leads to, without itself.
    pub needs: Vec<Need>,
    /// What it leads to itself.
    pub led: Vec<Led>,
    /// The functions of the library that it calls itself, as the compiler prints them.
    pub rests: Vec<String>,
}
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct About {
    pub name: String,
    pub printed: String,
    pub spot: Option<Spot>,
}

/// A statement that is none. Each is red.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Fault {
    /// None for an entry of the manifest.
    pub at: Option<At>,
    pub text: String,
}

/// What one unit owes.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Duties {
    pub package: String,
    pub unit: String,
    pub owes: Vec<Owes>,
    pub laws: Vec<Law>,
    pub faults: Vec<Fault>,
    /// Every other function, each with the reason why it owes nothing. None is left without a name.
    pub nothing: Vec<(String, String)>,
    /// The name of each definition of the unit, as the compiler prints it, by where it is written.
    pub names: Vec<(Spot, String)>,
    /// The parameters of each function that the product wrote.
    pub shapes: Vec<Shape>,
    /// The trait of the library that an implementation is of, by where that one begins. Whatever name the source has for the trait.
    pub implementations: Vec<(Spot, Option<String>)>,
}

impl Duties {
    /// Is a law missing, or is a statement none? What an engine has to show is not in this.
    pub fn refused(&self) -> bool { !self.faults.is_empty() || self.owes.iter().any(|o| o.state == State::OwesALaw) }
}

/// The waivers that name no function that owes a law: they say nothing, or the function has another name by now.
pub fn unused(waivers: &[Waiver], all: &[&Duties]) -> Vec<Fault> {
    let owes: BTreeSet<&str> = all.iter().flat_map(|d| &d.owes).map(|o| o.function.as_str()).collect();
    let mut seen = BTreeSet::new();
    let mut found = vec![];
    for w in waivers {
        let why = match () {
            () if !owes.contains(w.function.as_str()) => "no function with this name owes a law",
            () if !seen.insert(&w.function) => "there are two for this function",
            () if w.because.trim().is_empty() => "it gives no reason",
            () => continue,
        };
        found.push(Fault { at: None, text: format!("the waiver for `{}`: {why}", w.function) });
    }
    found
}

pub fn duties(facts: &Facts, waivers: &[Waiver]) -> Duties {
    let r = Reading { facts };
    let def = |f: &Function| facts.bodies[f.body.index()].def;
    let mut faults = vec![];
    let mut laws: BTreeMap<DefId, &Function> = BTreeMap::new();
    for f in facts.functions.iter().filter(|f| f.marked) {
        match r.shape_of_a_law(f) {
            Ok(()) => drop(laws.insert(def(f), f)),
            Err(why) => faults.push(Fault { at: Some(r.at(f.at)), text: format!("`{}` is marked as a law, and it is none: {why}", r.printed(def(f))) }),
        }
    }
    // What the program runs is a subject, whatever mark it has.
    let mut used: BTreeMap<DefId, DefId> = BTreeMap::new();
    for b in facts.bodies.iter().filter(|b| !laws.contains_key(&b.within)) {
        // A closure of a law may be handed on, and then the library leads to it. Only the law can have made it.
        used.extend(b.next.iter().map(|e| (facts.bodies[e.to.index()].def, b.within)));
    }
    laws.retain(|d, f| {
        let by = used.get(d).map(|by| format!("`{}` is marked as a law, and it is none: `{}` leads to it", r.printed(*d), r.printed(*by)));
        faults.extend(by.map(|text| Fault { at: Some(r.at(f.at)), text }));
        !used.contains_key(d)
    });

    // Two laws that are printed alike are one to an engine, and it would answer for the one that it happens to mean.
    for (d, f) in &laws {
        if laws.keys().any(|o| o != d && r.printed(*o) == r.printed(*d)) {
            faults.push(Fault { at: Some(r.at(f.at)), text: format!("two laws have the name `{}`; each needs one of its own", r.printed(*d)) });
        }
    }

    let handed = r.handed(&laws);
    let all: Vec<(DefId, &Function)> = facts.functions.iter().filter(|f| !laws.contains_key(&def(f))).map(|f| (def(f), f)).collect();
    // Why each owes a law, or why it does not.
    let mut choices: BTreeMap<DefId, (&Function, Result<String, String>)> = BTreeMap::new();
    for (d, f) in all {
        let why = match () {
            () if f.derived => Err("a derive of the library wrote it".to_owned()),
            () if !f.exported && !handed.contains(&d) => Err("no other crate can call it".to_owned()),
            () => r.choice(f).map(|choice| if f.exported { choice } else { format!("it is handed on as a value, and {choice}") }),
        };
        choices.insert(d, (f, why));
    }
    let mut found = vec![];
    let mut about: BTreeMap<DefId, Vec<String>> = BTreeMap::new();
    for (d, f) in &laws {
        let called: BTreeSet<DefId> = r.called(*d).into_iter().filter(|c| choices.get(c).is_some_and(|(f, _)| !f.derived)).collect();
        let owing: BTreeSet<DefId> = called.iter().copied().filter(|c| choices[c].1.is_ok()).collect();
        let these = if owing.is_empty() { called } else { owing };
        if these.is_empty() {
            faults.push(Fault { at: Some(r.at(f.at)), text: format!("the law `{}` calls no function of this crate, so it is about none", r.printed(*d)) });
        }
        for c in &these {
            about.entry(*c).or_default().push(r.name(*d));
        }
        let these = these.iter().map(|c| About { name: r.name(*c), printed: r.printed(*c).to_owned(), spot: r.spot(*c) });
        found.push(Law { name: r.name(*d), printed: r.printed(*d).to_owned(), at: r.at(f.at), spot: r.spot(*d), about: these.collect(), needs: r.needs(f.body, waivers), led: r.led(f.body), rests: r.rests(*d) });
    }

    let (mut owes, mut nothing) = (vec![], vec![]);
    for (d, (f, why)) in &choices {
        let function = r.whole_name(*d);
        let choice = match why {
            Ok(choice) => choice.clone(),
            Err(why) => {
                nothing.push((function, why.clone()));
                continue;
            }
        };
        let waiver = waivers.iter().find(|w| w.function == function);
        let state = match (about.remove(d), waiver) {
            (_, Some(w)) => State::Waived(w.because.clone()),
            (Some(laws), None) => State::Law(laws),
            (None, None) => State::OwesALaw,
        };
        owes.push(Owes { function, name: r.name(*d), at: r.at(f.at), spot: r.spot(*d), choice, state });
    }
    // What is no function of its own, for the list: a closure, and a constant in a body.
    let parts: BTreeSet<(DefId, DefId)> = facts.bodies.iter().filter(|b| b.def != b.within && choices.contains_key(&b.within) && !choices.contains_key(&b.def)).map(|b| (b.def, b.within)).collect();
    nothing.extend(parts.iter().map(|(d, within)| (format!("{}::{}", facts.header.package, r.printed(*d)), format!("it is a part of `{}`", r.printed(*within)))));
    owes.sort_by(|a, b| (&a.at.file, a.at.line, &a.name).cmp(&(&b.at.file, b.at.line, &b.name)));
    Duties { package: facts.header.package.clone(), unit: facts.header.unit.clone(), owes, laws: found, faults, nothing, shapes: r.shapes(), implementations: r.implementations(), names: facts.written.iter().map(|(d, s)| (r.written(*s), r.printed(*d).to_owned())).collect() }
}

struct Reading<'a> {
    facts: &'a Facts,
}

impl<'a> Reading<'a> {
    fn at(&self, p: Place) -> At { At { file: self.facts.files[p.file.index()].clone(), line: p.line } }
    fn printed(&self, d: DefId) -> &'a str { &self.facts.defs[d.index()].printed }
    /// As the compiler prints it, which a person can write in a waiver. Of two that it prints alike, by the definition.
    fn name(&self, d: DefId) -> String {
        let alike = self.facts.functions.iter().map(|f| self.facts.bodies[f.body.index()].def).filter(|o| self.printed(*o) == self.printed(d));
        let one = alike.collect::<BTreeSet<_>>().len() < 2;
        if one { self.printed(d).to_owned() } else { self.facts.defs[d.index()].path.clone() }
    }
    fn whole_name(&self, d: DefId) -> String { format!("{}::{}", self.facts.header.package, self.name(d)) }
    fn spot(&self, d: DefId) -> Option<Spot> { self.facts.written.iter().find(|(o, _)| *o == d).map(|(_, s)| self.written(*s)) }
    fn written(&self, s: tauten_facts::Spot) -> Spot { Spot { file: self.facts.files[s.file.index()].clone(), byte: s.byte } }

    /// Every function that the product hands on as a value, and does not only call.
    fn handed(&self, laws: &BTreeMap<DefId, &Function>) -> BTreeSet<DefId> {
        let own = self.facts.bodies.iter().filter(|b| !self.library(b.def) && !laws.contains_key(&b.within));
        own.flat_map(|b| &b.next).filter(|e| !e.call).map(|e| self.facts.bodies[e.to.index()].def).collect()
    }

    fn library(&self, d: DefId) -> bool { self.facts.crates[self.facts.defs[d.index()].krate.index()].came_with_the_compiler }

    fn shape_of_a_law(&self, f: &Function) -> Result<(), &'static str> {
        let unique = |t: &TypeId| self.facts.types[t.index()].unique;
        match () {
            () if self.facts.types[f.returns.index()].kind != "TyKind::Bool" => Err("it does not answer with a `bool`"),
            () if f.open => Err("it has an open parameter"),
            () if f.takes.iter().any(unique) => Err("it takes a unique reference"),
            () => Ok(()),
        }
    }

    /// What the function calls itself, in a closure of its own too.
    fn called(&self, d: DefId) -> BTreeSet<DefId> {
        let own = self.facts.bodies.iter().filter(|b| b.within == d);
        own.flat_map(|b| &b.next).filter(|e| e.call).map(|e| self.facts.bodies[e.to.index()].def).collect()
    }

    fn needs(&self, root: BodyId, waivers: &[Waiver]) -> Vec<Need> {
        let own = self.facts.bodies[root.index()].within;
        let (mut seen, mut todo, mut found) = (BTreeSet::from([root]), vec![root], BTreeSet::new());
        while let Some(n) = todo.pop() {
            let b = &self.facts.bodies[n.index()];
            if b.within != own && !self.library(b.within) {
                found.insert(b.within);
            }
            todo.extend(b.next.iter().map(|e| e.to).filter(|to| seen.insert(*to)));
        }
        let at = |d: DefId| self.facts.functions.iter().find(|f| self.facts.bodies[f.body.index()].def == d).map(|f| self.at(f.at));
        let need = |d: DefId| Need {
            printed: self.printed(d).to_owned(),
            at: at(d),
            constant: self.facts.bodies.iter().any(|b| b.def == d && b.constant) && at(d).is_none(),
            spot: self.spot(d),
            waived: waivers.iter().any(|w| w.function == self.whole_name(d)),
            rests: self.rests(d),
        };
        found.into_iter().map(need).collect()
    }

    /// The functions of the library that it calls itself or hands on, in a closure of its own too.
    fn rests(&self, d: DefId) -> Vec<String> {
        let own = self.facts.bodies.iter().filter(|b| b.within == d);
        let called = own.flat_map(|b| &b.uses).filter_map(|u| match &u.what {
            What::Calls { def, .. } => Some(self.printed(*def).to_owned()),
            _ => None,
        });
        called.collect::<BTreeSet<_>>().into_iter().collect()
    }

    fn led(&self, law: BodyId) -> Vec<Led> {
        let all = self.facts.direct.iter().filter(|d| d.law == law);
        all.map(|d| {
            let def = self.facts.bodies[d.to.index()].def;
            Led { printed: self.printed(def).to_owned(), spot: self.spot(def), source: d.source.clone(), unique: d.unique.clone() }
        }).collect()
    }

    fn shapes(&self) -> Vec<Shape> {
        let taken = |t: &TypeId| {
            let inside = |t: TypeId| match &self.facts.types[t.index()].parts {
                Some(Parts::Are(all)) => all.first().copied(),
                _ => None,
            };
            let row = &self.facts.types[t.index()];
            let to = if row.kind == "TyKind::Ref" { inside(*t) } else { None };
            let of = to.unwrap_or(*t);
            let many = match self.facts.types[of.index()].kind.as_str() {
                "TyKind::Slice" | "TyKind::Array" => inside(of).map(|t| self.facts.types[t.index()].source.clone()),
                "TyKind::Str" => Some("char".to_owned()),
                _ => None,
            };
            Taken { of: row.source.clone(), behind: to.filter(|_| row.unique).map(|t| self.facts.types[t.index()].source.clone()), many }
        };
        self.facts.functions.iter().filter_map(|f| Some(Shape { spot: self.spot(self.facts.bodies[f.body.index()].def)?, takes: f.takes.iter().map(taken).collect() })).collect()
    }

    fn implementations(&self) -> Vec<(Spot, Option<String>)> {
        let of = |d: DefId| self.facts.defs[d.index()].path.rsplit("::").next().unwrap_or_default().to_owned();
        self.facts.implementations.iter().map(|i| (self.written(i.at), i.of.filter(|d| self.library(*d)).map(of))).collect()
    }

    /// Where the answer holds a choice, or why it holds none.
    fn choice(&self, f: &Function) -> Result<String, String> {
        let after = f.takes.iter().filter(|t| self.facts.types[t.index()].unique);
        for (root, place) in std::iter::once((&f.returns, "the answer")).chain(after.map(|t| (t, "what it leaves behind a parameter"))) {
            let (mut seen, mut todo) = (BTreeSet::from([*root]), vec![*root]);
            while let Some(id) = todo.pop() {
                let t = &self.facts.types[id.index()];
                let whole = &self.facts.types[root.index()].printed;
                let unseen = |why: &str| Ok(format!("{place}, `{whole}`, holds `{}`, and nobody can see into it: {why}", t.printed));
                let choice = if *whole == t.printed { format!("{place} is `{whole}`") } else { format!("{place}, `{whole}`, holds `{}`", t.printed) };
                match t.kind.as_str() {
                    "TyKind::Bool" => return Ok(choice),
                    "TyKind::Int" | "TyKind::Uint" | "TyKind::Float" | "TyKind::Char" | "TyKind::Str" | "TyKind::Never" => continue,
                    "TyKind::Ref" | "TyKind::RawPtr" | "TyKind::Pat" | "TyKind::Tuple" | "TyKind::Array" | "TyKind::Slice" => {}
                    "TyKind::Adt" if t.adt.as_ref().is_some_and(|a| a.variants > 1) => return Ok(choice),
                    "TyKind::Adt" => {}
                    kind => return unseen(kind),
                }
                match &t.parts {
                    Some(Parts::Are(all)) => {
                        let adt = t.adt.as_ref().filter(|a| self.library(a.def));
                        if adt.is_some_and(|a| a.fields.is_none()) {
                            return unseen("nobody looked into its fields");
                        }
                        // Of a type of the library every argument, and every field that the compiler has of it.
                        let inside = adt.iter().flat_map(|a| a.arguments.iter().chain(a.fields.iter().flatten()));
                        todo.extend(all.iter().chain(inside).copied().filter(|p| seen.insert(*p)));
                    }
                    Some(Parts::Unsettled(why)) => return unseen(why),
                    None => return unseen("nobody looked into it"),
                }
                if seen.len() > TYPES {
                    return unseen("it holds more types than the limit");
                }
            }
        }
        Err("no choice stands in its answer".into())
    }
}
