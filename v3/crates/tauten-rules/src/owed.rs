//! What the functions of a kernel owe, from the facts and the waivers alone (pages 4 and 10).
//!
//! **Who owes.** A function that code of another crate can come to, and whose answer holds a choice. It is the definition of page 4
//! of the design: a place of the answer where a `bool` stands, or an enum with more than one variant. The answer is what is
//! returned, and what each `&mut` parameter points to after the call. The search goes through fields, tuples, references and boxes,
//! and stops at a collection. What it cannot see into counts as a choice. What a derive of the library wrote owes nothing.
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
use tauten_facts::{BodyId, DefId, Facts, Function, Parts, Place, TYPES, TypeId};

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
    /// Does nothing else in the facts have its last name? Then nobody takes another for it, wherever it can be seen.
    pub alone: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Law {
    pub name: String,
    pub printed: String,
    pub at: At,
    /// The functions that it calls itself and that another crate can call; if it calls none of these, every function of the unit that
    /// it calls.
    pub about: Vec<About>,
    /// Every function and constant of the product that it leads to, without itself.
    pub needs: Vec<Need>,
}
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct About {
    pub name: String,
    pub printed: String,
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
    /// The functions that another crate can call and that owe nothing, each with the collections where the search stopped (#451).
    pub nothing: Vec<(String, Vec<String>)>,
}

impl Duties {
    /// Is a law missing, or is a statement none? What an engine has to show is not in this.
    pub fn refused(&self) -> bool { !self.faults.is_empty() || self.owes.iter().any(|o| o.state == State::OwesALaw) }
}

/// The waivers that name no function that owes a law: they say nothing, or the function has another name by now.
pub fn unused(waivers: &[Waiver], all: &[Duties]) -> Vec<Fault> {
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

    let subjects: BTreeMap<DefId, &Function> = facts.functions.iter().filter(|f| !f.derived && !laws.contains_key(&def(f))).map(|f| (def(f), f)).collect();
    let mut found = vec![];
    let mut about: BTreeMap<DefId, Vec<String>> = BTreeMap::new();
    for (d, f) in &laws {
        let called: BTreeSet<DefId> = r.called(*d).into_iter().filter(|c| subjects.contains_key(c)).collect();
        let from_outside: BTreeSet<DefId> = called.iter().copied().filter(|c| subjects[c].exported).collect();
        let these = if from_outside.is_empty() { called } else { from_outside };
        if these.is_empty() {
            faults.push(Fault { at: Some(r.at(f.at)), text: format!("the law `{}` calls no function of this crate, so it is about none", r.printed(*d)) });
        }
        for c in &these {
            about.entry(*c).or_default().push(r.name(*d));
        }
        let these = these.iter().map(|c| About { name: r.name(*c), printed: r.printed(*c).to_owned() });
        found.push(Law { name: r.name(*d), printed: r.printed(*d).to_owned(), at: r.at(f.at), about: these.collect(), needs: r.needs(f.body) });
    }

    let (mut owes, mut nothing) = (vec![], vec![]);
    for (d, f) in subjects.iter().filter(|(_, f)| f.exported) {
        let function = format!("{}::{}", facts.header.package, r.name(*d));
        let choice = match r.choice(f) {
            Ok(choice) => choice,
            Err(stopped) => {
                nothing.push((function, stopped));
                continue;
            }
        };
        let waiver = waivers.iter().find(|w| w.function == function);
        let state = match (about.remove(d), waiver) {
            (_, Some(w)) => State::Waived(w.because.clone()),
            (Some(laws), None) => State::Law(laws),
            (None, None) => State::OwesALaw,
        };
        owes.push(Owes { function, name: r.name(*d), at: r.at(f.at), choice, state });
    }
    owes.sort_by(|a, b| (&a.at.file, a.at.line, &a.name).cmp(&(&b.at.file, b.at.line, &b.name)));
    Duties { package: facts.header.package.clone(), unit: facts.header.unit.clone(), owes, laws: found, faults, nothing }
}

/// A pointer to one value: the value is looked at, and not the pointer.
const ONE_POINTER: &[(&str, &str)] = &[("alloc", "boxed::Box"), ("alloc", "rc::Rc"), ("alloc", "sync::Arc")];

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

    fn needs(&self, root: BodyId) -> Vec<Need> {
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
        let name = |path: &str| path.rsplit("::").next().unwrap_or(path).to_owned();
        let need = |d: DefId| {
            let own = name(&self.facts.defs[d.index()].path);
            let alone = self.facts.defs.iter().filter(|o| name(&o.path) == own).count() == 1;
            let constant = self.facts.bodies.iter().any(|b| b.def == d && b.constant) && at(d).is_none();
            Need { printed: self.printed(d).to_owned(), at: at(d), constant, alone }
        };
        found.into_iter().map(need).collect()
    }

    /// Where the answer holds a choice; or that it holds none, and the collections that nobody looked into.
    fn choice(&self, f: &Function) -> Result<String, Vec<String>> {
        let after = f.takes.iter().filter(|t| self.facts.types[t.index()].unique);
        let mut stopped = vec![];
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
                    "TyKind::Array" | "TyKind::Slice" => {
                        stopped.push(t.printed.clone());
                        continue;
                    }
                    "TyKind::Ref" | "TyKind::Tuple" => {}
                    "TyKind::Adt" => {
                        let Some(a) = &t.adt else { return unseen("its definition is missing") };
                        if a.variants > 1 {
                            return Ok(choice);
                        }
                        let (name, path) = (&self.facts.crates[self.facts.defs[a.def.index()].krate.index()].name, &self.facts.defs[a.def.index()].path);
                        if self.library(a.def) && !ONE_POINTER.contains(&(name, path)) {
                            // One without arguments holds nothing of the product: a `String`.
                            stopped.extend((!a.arguments.is_empty()).then(|| t.printed.clone()));
                            continue;
                        }
                    }
                    kind => return unseen(kind),
                }
                match &t.parts {
                    Some(Parts::Are(all)) => todo.extend(all.iter().filter(|p| seen.insert(**p))),
                    Some(Parts::Unsettled(why)) => return unseen(why),
                    None => return unseen("nobody looked into it"),
                }
                if seen.len() > TYPES {
                    return unseen("it holds more types than the limit");
                }
            }
        }
        stopped.sort();
        stopped.dedup();
        Err(stopped)
    }
}
