//! From what the verifier wrote to what the judge is given: the plan, what is owed, the records as found, and what went wrong.
use crate::names::{Names, hash_of_all};
use crate::report::{COMMIT, Report, VERSION, WORK};
use crate::source::{Claim, Prepared};
use std::collections::{BTreeMap, BTreeSet};
use tauten_rules::{At, Duties, Fault, State};
use tauten_verdict::coverage::{Coverage, Points};
use tauten_verdict::hashes::{Hash256, Hashes, Name};
use tauten_verdict::verdict::{Base, ClaimId, Evidence, Found, Grant, Issuer, Job, Minimum, Obligation, Planned, Purpose, Record, RunError};

/// One unit, as far as the verifier got with it.
pub struct Examined<'a> {
    pub duties: &'a Duties,
    /// Why it was not handed over.
    pub prepared: Result<&'a Prepared, String>,
    /// Or not read. `trusted` of this report is what the verifier listed.
    pub report: Result<&'a Report, String>,
    /// One for each of [`Prepared::hidden`], in its order.
    pub hidden: &'a [Result<Report, String>],
}

/// What is said of one claim, for the reader.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Said {
    pub subject: String,
    pub law: String,
    /// None: shown.
    pub why_not: Option<String>,
}

/// What the judge is given, and what the reader is told beside its answer. Each job has its claim among what is owed.
pub struct Concluded {
    pub jobs: Vec<Planned>,
    pub owed: Vec<Obligation>,
    pub found: Vec<Found>,
    pub errors: Vec<RunError>,
    pub said: Vec<Said>,
    /// Every function that another crate can call, for the list of those that owe nothing.
    pub functions: Vec<Name>,
    /// Each waiver that is used and each item that the verifier takes on trust: what makes less owed. Each counts as one.
    pub relaxations: Vec<String>,
    pub names: Names,
}

/// What the verifier was given, as one hash: a record is about this input and no other.
pub fn key(p: &Prepared) -> Hash256 {
    let files = p.files.iter().chain(p.hidden.iter().flat_map(|h| &h.files)).flat_map(|(path, text)| [path.as_bytes(), text.as_bytes()]);
    hash_of_all([VERSION, COMMIT, WORK].map(str::as_bytes).into_iter().chain(files))
}

/// `run`: the bytes of the id of this run. `more`: what is wrong beside the units.
pub fn conclude(run: [u8; 16], units: &[Examined<'_>], more: &[Fault]) -> Concluded {
    let mut names = Names::default();
    let engine = Issuer::Engine(names.name(&format!("verus {VERSION} {COMMIT}")));
    let configuration = names.name(&format!("at most {WORK} of the solver's count for a function"));
    let (mut jobs, mut owed, mut found, mut errors) = (vec![], vec![], vec![], vec![]);
    let (mut said, mut functions, mut relaxations) = (vec![], vec![], vec![]);
    for u in units {
        let d = u.duties;
        errors.extend(d.faults.iter().map(|f| RunError(names.name(&fault(f)))));
        functions.extend(d.owes.iter().map(|o| &o.function).chain(d.nothing.iter().map(|(f, _)| f)).map(|f| names.name(f)));
        for o in &d.owes {
            let minimum = match &o.state {
                // The laws that are there are owed below.
                State::Law(_) => continue,
                State::Waived(because) => {
                    relaxations.push(format!("waived: `{}`: {because}", o.function));
                    Minimum::Waived
                }
                State::OwesALaw => verified(none()),
            };
            owed.push(Obligation { claim: claim(&mut names, &o.function, "no law"), minimum });
        }
        let declared: BTreeSet<&At> = u.prepared.iter().flat_map(|p| &p.trusted).collect();
        let listed: BTreeSet<&At> = u.report.iter().flat_map(|r| &r.trusted).collect();
        relaxations.extend(declared.union(&listed).map(|at| trust(at)));
        // What the source declares may be assumed, because it is counted. What the verifier lists beside that may not.
        let (admitted, listed) = (set(&mut names, &declared), set(&mut names, &listed));
        for law in &d.laws {
            for about in &law.about {
                let (subject, statement) = (format!("{}::{}", d.package, about.name), format!("{}::{}", d.package, law.name));
                let id = claim(&mut names, &subject, &statement);
                owed.push(Obligation { claim: id.clone(), minimum: verified(admitted.clone()) });
                let job = Job { claim: id, issuer: engine, draw: 0, configuration, purpose: Purpose::Show };
                let key = match &u.prepared {
                    Ok(p) => key(p),
                    Err(why) => names.name(why),
                };
                jobs.push(Planned { job: job.clone(), key, grant: Grant { cover: every_input(), base: Base::Verifier, assumes: admitted.clone() } });
                let shown = match (&u.prepared, &u.report) {
                    (Err(why), _) | (_, Err(why)) => Err(why.clone()),
                    (Ok(p), Ok(r)) => match p.claims.iter().find(|c| (&c.subject, &c.law) == (&subject, &statement)) {
                        Some(c) => shown(c, p, r).and_then(|()| depends(c, p, u.hidden)),
                        None => Err("the verifier was not asked about it".into()),
                    },
                };
                if shown.is_ok() {
                    let evidence = Evidence::Held { cover: every_input(), base: Base::Verifier, assumes: listed.clone() };
                    found.push(Found { record: Record { job, evidence }, key, run });
                }
                said.push(Said { subject, law: statement, why_not: shown.err() });
            }
        }
        // Without a report there is nothing to ask of a claim: one error for all of them.
        if !d.laws.is_empty()
            && let Some(why) = u.prepared.as_ref().err().or(u.report.as_ref().err())
        {
            errors.push(RunError(names.name(&format!("{}: {why}", d.unit))));
        }
    }
    errors.extend(more.iter().map(|f| RunError(names.name(&fault(f)))));
    Concluded { jobs, owed, found, errors, said, functions, relaxations, names }
}

fn fault(f: &Fault) -> String { f.at.as_ref().map_or_else(|| f.text.clone(), |at| format!("{at}: {}", f.text)) }

fn trust(at: &At) -> String { format!("taken on trust by the verifier: the function at {at}") }

fn claim(names: &mut Names, subject: &str, statement: &str) -> ClaimId {
    ClaimId { kind: names.name("law"), subject: names.name(subject), statement: names.name(statement) }
}

/// The default: shown for every input, by the verifier or the proof kernel.
fn verified(assumes: Hashes) -> Minimum {
    Minimum::Need { cover: every_input(), bases: vec![Base::Verifier, Base::Kernel], assumes }
}

fn every_input() -> Coverage { Coverage::checked(Points::All).expect("every input is some input") }

fn none() -> Hashes { Hashes::checked(vec![]).expect("nothing is out of order in an empty list") }

fn set(names: &mut Names, all: &BTreeSet<&At>) -> Hashes {
    let rising: BTreeMap<[u8; 32], Name> = all.iter().map(|at| names.name(&trust(at))).map(|n| (n.0, n)).collect();
    Hashes::checked(rising.into_values().collect()).expect("the keys of a tree rise")
}

/// Does the report say that this claim holds? What it has to name for that, and how.
fn shown(c: &Claim, p: &Prepared, r: &Report) -> Result<(), String> {
    if r.shown.is_empty() {
        return Err(format!("the verifier came to no function: {}", r.messages.first().map_or("it does not say why", String::as_str)));
    }
    if let Some(at) = limit(c, r) {
        return Err(format!("the solver reached its limit at {at}"));
    }
    let named = |name: &str, what: &str| match r.shown.get(name) {
        Some(true) => Ok(()),
        Some(false) => Err(format!("{what} is not shown{}", saying(c, p, r, name))),
        None => Err(format!("the report does not name {what}")),
    };
    named(&c.printed, "the law")?;
    for (name, at) in &c.needs {
        // Of what is taken on trust there is no proof, and it is counted.
        if !at.as_ref().is_some_and(|at| p.trusted.contains(at) && r.trusted.contains(at)) {
            named(name, &format!("`{name}`, which the law leads to,"))?;
        }
    }
    named(&c.statement, "the claim")?;
    match r.shown.get(&c.opposite) {
        Some(false) => Ok(()),
        Some(true) => Err("the opposite of the law is shown too: what the verifier takes on trust contradicts itself".into()),
        None => Err("the report does not name the opposite of the law".into()),
    }
}

/// Does the law fail when nothing is known of the answer of its function? If it holds then too, it says nothing about it.
fn depends(c: &Claim, p: &Prepared, hidden: &[Result<Report, String>]) -> Result<(), String> {
    let mut tried = p.hidden.iter().zip(hidden).filter(|(h, _)| h.subjects.contains(&c.subject)).map(|(_, r)| r);
    let what = format!("whether the law depends on the answer of `{}` is not known", c.subject);
    let r = tried.next().ok_or_else(|| format!("{what}: nobody tried"))?.as_ref().map_err(|why| format!("{what}: {why}"))?;
    if let Some(at) = limit(c, r) {
        return Err(format!("{what}: the solver reached its limit at {at}"));
    }
    match r.shown.get(&c.printed) {
        Some(false) => Ok(()),
        Some(true) => Err(format!("the law does not depend on the answer of `{}`", c.subject)),
        None => Err(format!("{what}: {}", r.messages.first().map_or("the report does not name the law", String::as_str))),
    }
}

fn limit<'a>(c: &Claim, r: &'a Report) -> Option<&'a At> { r.limits.iter().find(|at| at.file == c.file && c.lines.contains(&at.line)) }

/// The first message in the lines of the law, and the functions of which the law knows nothing.
fn saying(c: &Claim, p: &Prepared, r: &Report, name: &str) -> String {
    let here = |m: &&String| c.lines.clone().any(|n| m.starts_with(&format!("{}:{n}: ", c.file)));
    let mut text = match r.messages.iter().find(here) {
        Some(m) if name == c.printed => format!(" ({m})"),
        _ => String::new(),
    };
    let silent: Vec<&str> = c.needs.iter().map(|(n, _)| n.as_str()).filter(|n| p.silent.contains(*n)).collect();
    if !silent.is_empty() {
        text += &format!("; nothing is said of the answer of {}, which has a loop, an early return or a `&mut` parameter, and no `verus_spec`", silent.join(", "));
    }
    text
}
