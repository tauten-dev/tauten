//! Rule B and rule C, for every function of a unit, each with everything that it leads to.
use crate::graph::on_a_cycle;
use crate::lists::{Allowed, Lists, Status};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};
use std::fmt;
use tauten_facts::{
    BODIES, Body, BodyId, Code, Condition, Constant, DefId, Facts, Function, Given, LocalType, Open, Parts, Place, TYPES, TypeId, What, Written,
};

/// What a function does beside computing its result from its arguments (page 2).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Effect {
    Clock,
    Env,
    FsRead,
    FsWrite,
    /// It may not come to an end.
    Loops,
    Net,
    Panic,
    Process,
    Random,
    /// It reads or writes what outlives the call.
    State,
}

impl Effect {
    pub fn name(self) -> &'static str {
        match self {
            Effect::Clock => "clock",
            Effect::Env => "env",
            Effect::FsRead => "fs_read",
            Effect::FsWrite => "fs_write",
            Effect::Loops => "loops",
            Effect::Net => "net",
            Effect::Panic => "panic",
            Effect::Process => "process",
            Effect::Random => "random",
            Effect::State => "state",
        }
    }

    /// Whether a function returns on every input is a claim of its own, and no matter of a budget. A kernel may have no other.
    pub fn allowed_in_a_kernel(self) -> bool { matches!(self, Effect::Panic | Effect::Loops) }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum Rule {
    /// No effect.
    B,
    /// Listed functions, constructs and types only.
    C,
}

/// What refuses.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Cause {
    /// Rule B: the only cause of it.
    Effect,
    /// A function of the library without a line.
    UnlistedFunction,
    /// One that its line refuses.
    RefusedFunction,
    Construct,
    /// The type of a local.
    Type,
    /// A call that no type argument settles.
    OpenCall,
    /// The end of a value, or the table of a trait object, that nothing settles.
    OpenEnd,
    /// A type that nothing settles.
    OpenType,
    /// A method of a trait object, handed on.
    Hidden,
    /// A key that the product says can be borrowed as another type.
    Lookup,
    NoBody,
    Limit,
    /// An overflow check of the library that may be the one of a crate whose options nobody compared.
    SharedCheck,
    Signature,
}

/// What a type of a signature has that is not data.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Flag {
    Cell,
    Closure,
    Dyn,
    Float,
    Fnptr,
    /// A unique reference below the top of a parameter.
    Mutref,
    Other,
    Param,
    Rawptr,
    Union,
    Unknown,
    /// A type of the library without a line, or whose line says no.
    Unlisted,
    /// A tree whose keys have an order that the product wrote.
    Unordered,
}

impl Flag {
    pub fn name(self) -> &'static str {
        match self {
            Flag::Cell => "cell",
            Flag::Closure => "closure",
            Flag::Dyn => "dyn",
            Flag::Float => "float",
            Flag::Fnptr => "fnptr",
            Flag::Mutref => "mutref",
            Flag::Other => "other",
            Flag::Param => "param",
            Flag::Rawptr => "rawptr",
            Flag::Union => "union",
            Flag::Unknown => "unknown",
            Flag::Unlisted => "unlisted",
            Flag::Unordered => "unordered",
        }
    }

    fn of(kind: &str) -> Flag {
        match kind {
            "TyKind::FnPtr" => Flag::Fnptr,
            "TyKind::Dynamic" => Flag::Dyn,
            "TyKind::Closure" => Flag::Closure,
            "TyKind::RawPtr" => Flag::Rawptr,
            "TyKind::Param" => Flag::Param,
            "TyKind::Float" => Flag::Float,
            _ => Flag::Other,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct At {
    pub file: String,
    pub line: u32,
}
impl fmt::Display for At {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { write!(f, "{}:{}", self.file, self.line) }
}

/// Why a function is refused.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Reason {
    pub rule: Rule,
    pub cause: Cause,
    pub text: String,
    /// In the function itself: where it does it, or calls what does it.
    pub at: At,
    /// For what does not stand in the function itself: where it stands, and the functions on the way there.
    pub below: Option<Below>,
}
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Below {
    pub at: At,
    pub through: Vec<String>,
}
impl fmt::Display for Reason {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.text)?;
        match &self.below {
            Some(b) => write!(f, ", at {} through {}", b.at, b.through.join(" > ")),
            None => Ok(()),
        }
    }
}

/// One function of a kernel.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Judged {
    /// As the compiler prints it.
    pub name: String,
    /// What it is known by.
    pub definition: String,
    pub at: At,
    pub derived: bool,
    pub accepted: bool,
    /// Every effect that it can have.
    pub effects: BTreeSet<Effect>,
    /// Does it use something that is on no list, or that the compiler did not settle?
    pub unknown: bool,
    pub shape: BTreeSet<Flag>,
    /// Each reason that stands in the function or in a closure in it.
    pub own: Vec<Reason>,
    /// The first reason of each cause in what it leads to.
    pub below: Vec<Reason>,
    /// Each flag of its signature once.
    pub signature: Vec<Reason>,
}

/// What a unit has that stands in no body. Each is refused.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Loose {
    pub name: String,
    pub text: String,
    /// None for what holds of the whole unit.
    pub at: Option<At>,
}

/// The judgement about a unit that is a kernel.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Unit {
    pub package: String,
    pub unit: String,
    /// A unit without a function is not accepted: nothing was judged.
    pub accepted: bool,
    pub items: Vec<Loose>,
    /// The variables that it was compiled with. They change the program, and no rule refuses them.
    pub environment: Vec<(String, Option<String>)>,
    pub functions: Vec<Judged>,
}

impl Unit {
    /// Is anything refused? A unit can be neither refused nor accepted.
    pub fn refused(&self) -> bool { !self.items.is_empty() || self.functions.iter().any(|f| !f.accepted) }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Outcome {
    /// The product did not mark the package as a kernel, so nothing was judged. That is no acceptance.
    NotAKernel,
    /// The lists name the definitions of another compiler, so nothing can be judged.
    OtherToolchain { facts: String, lists: String },
    Kernel(Unit),
}

pub fn judge(facts: &Facts, lists: &Lists) -> Outcome {
    if !facts.header.kernel {
        return Outcome::NotAKernel;
    }
    if facts.header.toolchain != lists.toolchain {
        return Outcome::OtherToolchain { facts: facts.header.toolchain.clone(), lists: lists.toolchain.clone() };
    }
    let next: Vec<Vec<usize>> = facts.bodies.iter().map(|b| b.next.iter().map(|e| e.to.index()).collect()).collect();
    let rules = Rules { facts, lists, recursive: on_a_cycle(&next) };
    let found: Vec<Vec<Found>> = facts.bodies.iter().enumerate().map(|(n, b)| rules.body(n, b)).collect();
    let functions: Vec<_> = facts.functions.iter().map(|f| rules.function(f, &found)).collect();
    let loose = facts.items.iter().map(|i| Loose {
        name: i.name.clone(),
        text: lists.items.get(&i.name).cloned().unwrap_or_else(|| "it is on no list".into()),
        at: i.at.map(|p| rules.at(p)),
    });
    let constants = facts.constants.iter().flat_map(|c| rules.constant(c, &found));
    let mut unit = Unit {
        package: facts.header.package.clone(),
        unit: facts.header.unit.clone(),
        accepted: false,
        items: loose.chain(constants).collect(),
        environment: facts.header.environment.clone(),
        functions,
    };
    unit.accepted = !unit.refused() && !unit.functions.is_empty();
    Outcome::Kernel(unit)
}

/// What one body does by itself.
struct Found {
    what: Does,
    text: String,
    /// None for what holds of the whole body.
    at: Option<Place>,
}
#[derive(Clone, Copy, PartialEq, Eq)]
enum Does {
    Has(Effect),
    Unknown(Cause),
}

/// From which body each was met first, and where; none for the root.
type From = HashMap<BodyId, Option<(BodyId, Place)>>;

struct Rules<'a> {
    facts: &'a Facts,
    lists: &'a Lists,
    /// Of each body: does it lead back to itself?
    recursive: Vec<bool>,
}

impl<'a> Rules<'a> {
    fn at(&self, p: Place) -> At { At { file: self.facts.files[p.file.index()].clone(), line: p.line } }

    fn printed(&self, d: DefId) -> &'a str { &self.facts.defs[d.index()].printed }

    /// Did the definition come with the compiler? Everything else is code of the product, whatever it is called.
    fn library(&self, d: DefId) -> bool { self.facts.crates[self.facts.defs[d.index()].krate.index()].came_with_the_compiler }

    /// The name of a definition of the library in the lists; none for one of the product.
    fn key(&self, d: DefId) -> Option<String> {
        let def = &self.facts.defs[d.index()];
        self.library(d).then(|| format!("{}::{}", self.facts.crates[def.krate.index()].name, def.path))
    }

    fn body(&self, n: usize, b: &Body) -> Vec<Found> {
        let mut found = vec![];
        let product = !self.library(b.def);
        let name = self.printed(b.def);
        let mut unknown = |cause, text: String| found.push(Found { what: Does::Unknown(cause), text, at: None });
        match b.code {
            Code::Read | Code::Value => {}
            Code::Missing if product => unknown(Cause::NoBody, format!("the compiler has no body of `{name}`")),
            // A function of the library is judged where the product calls it, by its line.
            Code::Missing => {}
            Code::PastTheLimit => unknown(Cause::Limit, format!("the type arguments of `{name}` grow past the limit")),
            Code::Unread => unknown(Cause::Limit, format!("`{name}` lies past the limit of {BODIES} bodies and was not read")),
        }
        if let Some(c) = self.facts.header.beside.first().filter(|_| b.shared_check) {
            let other = &self.facts.crates[c.index()].name;
            unknown(Cause::SharedCheck, format!("an overflow check of `{name}` may be the one of the crate `{other}`, whose options nobody compared"));
        }
        if product && (b.cyclic || self.recursive[n]) {
            let text = if b.cyclic { "a loop".into() } else { format!("a cycle of calls through `{name}`") };
            found.push(Found { what: Does::Has(Effect::Loops), text, at: None });
        }
        for u in &b.uses {
            let before = found.len();
            if product { self.uses(b, &u.what, &mut found) } else { self.open(&u.what, false, &mut found) }
            found[before..].iter_mut().for_each(|f| f.at = Some(u.at));
        }
        // What a constant computes is over before the program runs.
        found.retain(|f| !b.constant || matches!(f.what, Does::Unknown(_)));
        found
    }

    fn open(&self, what: &What, product: bool, found: &mut Vec<Found>) {
        let What::Unsettled { what, why } = what else { return };
        let cause = match what {
            Open::Call => Cause::OpenCall,
            Open::Type => Cause::OpenType,
            Open::EndOrTable if product => Cause::OpenEnd,
            // The library ends and wraps what it was given, and who gave it an open type is judged.
            Open::EndOrTable => return,
        };
        found.push(Found { what: Does::Unknown(cause), text: why.clone(), at: None });
    }

    /// One thing in a body of the product.
    fn uses(&self, b: &Body, what: &What, found: &mut Vec<Found>) {
        let mut add = |what, text| found.push(Found { what, text, at: None });
        match what {
            What::Unsettled { .. } => self.open(what, true, found),
            What::Construct(c) => {
                let c = &self.facts.constructs[c.index()];
                let Some(line) = self.lists.constructs.get(&c.name) else {
                    return add(Does::Unknown(Cause::Construct), format!("{} is on no list", c.name));
                };
                // Only a derive of `Debug` may make a trait object of what it prints.
                let holds = |w: Condition| c.holds.contains(&w) || (w == Condition::ArrayToSlice && b.derived);
                let allowed = match line.allowed {
                    Allowed::Yes => true,
                    Allowed::When => line.when.is_some_and(holds),
                    Allowed::No => false,
                };
                if !allowed {
                    add(Does::Unknown(Cause::Construct), format!("{} is not allowed here", c.name));
                }
                if let Some(e) = line.effect {
                    add(Does::Has(e), c.name.clone());
                }
            }
            What::Local(types) => {
                for t in types.iter().filter(|t| !self.in_a_body(b, t)) {
                    let t = &self.facts.types[t.ty.index()];
                    add(Does::Unknown(Cause::Type), format!("a local with the type `{}`, {}", t.printed, t.kind));
                }
            }
            What::Calls { def, given, lookups } => {
                let name = self.printed(*def);
                for l in lookups {
                    let why = match &l.borrow {
                        Written::Library => continue,
                        Written::Unsettled(why) => why.as_str(),
                        _ => "as the product borrows it",
                    };
                    add(Does::Unknown(Cause::Lookup), format!("a lookup of a `{}` by a `{}`: {why}", l.key, l.by));
                }
                let Some(line) = self.key(*def).and_then(|k| self.lists.functions.get(&k)) else {
                    return add(Does::Unknown(Cause::UnlistedFunction), format!("`{name}` is on no list"));
                };
                if line.status == Status::Refused {
                    return add(Does::Unknown(Cause::RefusedFunction), format!("`{name}` is refused by its line: {}", line.why));
                }
                for e in &line.effects {
                    add(Does::Has(*e), format!("`{name}` has the effect `{}`", e.name()));
                }
                if line.endless && self.facts.given[given.index()].iter().any(|g| self.without_end(g)) {
                    add(Does::Has(Effect::Loops), format!("an iterator without a known end, given to `{name}`"));
                }
            }
            What::Hidden(d) => add(Does::Unknown(Cause::Hidden), format!("`{}` of a trait object is handed on", self.printed(*d))),
            What::Static { def, mutable, frozen } => {
                if *mutable || !frozen {
                    add(Does::Has(Effect::State), format!("the static `{}` has the effect `state`", self.printed(*def)));
                }
            }
        }
    }

    /// May a local of a kernel function be this?
    fn in_a_body(&self, b: &Body, t: &LocalType) -> bool {
        let row = &self.facts.types[t.ty.index()];
        let refused = |d| self.key(d).and_then(|k| self.lists.types.get(&k)).is_some_and(|l| !l.body);
        let listed = self.lists.kinds.get(&row.kind).is_some_and(|k| k.body) && !row.adt.as_ref().is_some_and(|a| refused(a.def));
        listed || t.own_pointer || (b.derived && row.kind == "TyKind::Dynamic")
    }

    fn without_end(&self, g: &Given) -> bool {
        match g {
            Given::Library(d) => self.key(*d).is_some_and(|k| self.lists.endless.contains_key(&k)),
            Given::Open(_) | Given::OwnIterator(_) | Given::Unsettled(_) => true,
        }
    }

    fn function(&self, f: &Function, found: &[Vec<Found>]) -> Judged {
        let root = &self.facts.bodies[f.body.index()];
        // A closure of a constant is a function of its own, and lies in no other.
        let here = |n: BodyId| n == f.body || self.facts.bodies[n.index()].within == root.def;
        // Breadth first, so the way to a reason is a shortest one.
        let mut from: From = HashMap::from([(f.body, None)]);
        let (mut order, mut todo, mut whole) = (vec![], VecDeque::from([f.body]), true);
        while let Some(n) = todo.pop_front() {
            order.push(n);
            for e in &self.facts.bodies[n.index()].next {
                if from.contains_key(&e.to) {
                    continue;
                }
                if from.len() >= BODIES {
                    whole = false;
                    break;
                }
                from.insert(e.to, Some((n, e.at)));
                todo.push_back(e.to);
            }
        }

        let (mut own, mut below, mut effects, mut unknown) = (vec![], BTreeMap::new(), BTreeSet::new(), !whole);
        if !whole {
            let text = format!("it leads to more than {BODIES} bodies");
            own.push(Reason { rule: Rule::C, cause: Cause::Limit, text, at: self.at(f.at), below: None });
        }
        for n in order {
            for x in &found[n.index()] {
                let (rule, cause) = match x.what {
                    Does::Has(e) => {
                        effects.insert(e);
                        if e.allowed_in_a_kernel() {
                            continue;
                        }
                        (Rule::B, Cause::Effect)
                    }
                    Does::Unknown(cause) => {
                        unknown = true;
                        (Rule::C, cause)
                    }
                };
                let reason = |at, below| Reason { rule, cause, text: x.text.clone(), at, below };
                if here(n) {
                    own.push(reason(self.at(x.at.unwrap_or(f.at)), None));
                } else {
                    below.entry((rule, cause)).or_insert_with(|| {
                        let (left, entered, through) = self.way(n, &from, here, f.at);
                        reason(self.at(left), Some(Below { at: self.at(x.at.unwrap_or(entered)), through }))
                    });
                }
            }
        }
        let signature = self.signature(f);
        let below: Vec<_> = below.into_values().collect();
        Judged {
            name: self.printed(root.def).to_owned(),
            definition: self.facts.defs[root.def.index()].path.clone(),
            at: self.at(f.at),
            derived: f.derived,
            accepted: own.is_empty() && below.is_empty() && signature.is_empty(),
            effects,
            unknown,
            shape: signature.keys().copied().collect(),
            own,
            below,
            signature: signature.into_values().collect(),
        }
    }

    /// What a constant or a static holds is data, as what a function gives: a function that it held could be called by whoever can see
    /// it, and nobody judges a call through a pointer. And it is one value: one that depends on an open parameter is refused, as a function
    /// with one. What the constant computes is over before the program runs, and only what the
    /// compiler had no answer for is said of it.
    fn constant(&self, c: &Constant, found: &[Vec<Found>]) -> Vec<Loose> {
        let root = &self.facts.bodies[c.body.index()];
        let mut flags = BTreeMap::new();
        self.data(c.holds, "holds", &mut flags);
        let own = found[c.body.index()].iter().map(|f| (f.text.clone(), f.at.unwrap_or(c.at)));
        let open = c.open.then(|| ("its value depends on a parameter that is open, so it is a decision for each argument, and no law can be about one".to_owned(), c.at));
        let all = flags.into_values().map(|text| (text, c.at)).chain(own).chain(open);
        all.map(|(text, at)| Loose { name: self.printed(root.def).to_owned(), text, at: Some(self.at(at)) }).collect()
    }

    /// The way from a function to a body below it: where it leaves the function, where the last call stands, and the names between.
    fn way(&self, to: BodyId, from: &From, here: impl Fn(BodyId) -> bool, start: Place) -> (Place, Place, Vec<String>) {
        let (mut names, mut left, mut entered, mut n) = (vec![], start, None, to);
        while !here(n) {
            names.push(self.printed(self.facts.bodies[n.index()].def).to_owned());
            let Some(Some((before, at))) = from.get(&n) else { break };
            entered.get_or_insert(*at);
            (left, n) = (*at, *before);
        }
        names.reverse();
        (left, entered.unwrap_or(start), names)
    }

    /// Kernel shape: every type of the signature is data, a unique reference stands only at the top of a parameter, and no
    /// parameter of the function is open.
    fn signature(&self, f: &Function) -> BTreeMap<Flag, Reason> {
        let mut flags: BTreeMap<Flag, String> = BTreeMap::new();
        if f.open {
            flags.insert(Flag::Param, "the function has an open parameter".into());
        }
        self.data(f.returns, "returns", &mut flags);
        for t in &f.takes {
            let row = &self.facts.types[t.index()];
            match (&row.parts, row.kind.as_str()) {
                (Some(Parts::Are(to)), "TyKind::Ref") => to.iter().for_each(|t| self.data(*t, "takes", &mut flags)),
                _ => self.data(*t, "takes", &mut flags),
            }
        }
        let reason = |text| Reason { rule: Rule::C, cause: Cause::Signature, text, at: self.at(f.at), below: None };
        flags.into_iter().map(|(flag, text)| (flag, reason(text))).collect()
    }

    /// The flags of everything in a type that is not data.
    fn data(&self, root: TypeId, does: &str, flags: &mut BTreeMap<Flag, String>) {
        let (mut seen, mut todo) = (BTreeSet::from([root]), vec![root]);
        while let Some(id) = todo.pop() {
            let t = &self.facts.types[id.index()];
            let whole = &self.facts.types[root.index()].printed;
            let mut flag = |flag, why: &str| {
                flags.entry(flag).or_insert_with(|| format!("the {} {does} `{whole}`, and in it `{}` is no data: {why}", if does == "holds" { "constant" } else { "signature" }, t.printed));
            };
            if !self.lists.kinds.get(&t.kind).is_some_and(|k| k.data) {
                flag(Flag::of(&t.kind), &t.kind);
                continue;
            }
            if t.unique {
                flag(Flag::Mutref, "a unique reference below the top of a parameter");
            }
            if let Some(a) = &t.adt {
                let settled = matches!(t.parts, Some(Parts::Are(_)));
                let data = self.key(a.def).map(|k| self.lists.types.get(&k).map_or(Allowed::No, |l| l.data));
                let refused = match data {
                    Some(Allowed::No) if a.cell => Some((Flag::Cell, "it changes behind a shared reference")),
                    Some(Allowed::No) => Some((Flag::Unlisted, "no line says that it is")),
                    Some(Allowed::When) if settled && !a.arguments.first().is_some_and(|k| self.ordered(*k)) => {
                        Some((Flag::Unordered, "the order of its keys is not known"))
                    }
                    None if a.union => Some((Flag::Union, "a union")),
                    _ => None,
                };
                if let Some((which, why)) = refused {
                    flag(which, why);
                    continue;
                }
            }
            match &t.parts {
                Some(Parts::Are(all)) => todo.extend(all.iter().filter(|p| seen.insert(**p))),
                Some(Parts::Unsettled(why)) => return flag(Flag::Unknown, why),
                None => return flag(Flag::Unknown, "nobody looked into it"),
            }
            if seen.len() > TYPES {
                return flag(Flag::Unknown, "the whole holds more types than the limit");
            }
        }
    }

    /// Is the order of this type known: the language's own or the library's, or derived for every part? `Ord` is a promise that
    /// the compiler does not check.
    fn ordered(&self, root: TypeId) -> bool {
        let (mut seen, mut todo) = (BTreeSet::from([root]), vec![root]);
        while let Some(id) = todo.pop() {
            let t = &self.facts.types[id.index()];
            let known = match (&t.adt, t.kind.as_str()) {
                (Some(a), _) => matches!(a.order, Some(Written::Library | Written::Derived)),
                // An open parameter is refused as such.
                (None, "TyKind::Param") => continue,
                (None, kind) => kind != "TyKind::Alias",
            };
            let Some(Parts::Are(all)) = &t.parts else { return false };
            if !known || seen.len() > TYPES {
                return false;
            }
            todo.extend(all.iter().filter(|p| seen.insert(**p)));
        }
        true
    }
}
