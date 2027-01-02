//! From what the verifier wrote to what the judge is given: the plan, what is owed, the records as found, and what went wrong.
use crate::names::{Names, hash_of_all};
use crate::report::{COMMIT, Report, VERSION, WORK, joined};
use crate::source::{Claim, Prepared, Trusted, known_as};
use std::collections::{BTreeMap, BTreeSet};
use tauten_rules::{At, Duties, Fault, Law, Spot, State};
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
    /// Of what the laws lead to themselves, by [`tauten_rules::Led::source`]: does the verifier know one answer for one input?
    pub known: &'a BTreeMap<String, Result<(), String>>,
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
    /// The functions of the standard library that a verified law rests on. Of each the library of the verifier says what it does, and
    /// nobody has shown that.
    pub library: BTreeSet<String>,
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
    let (mut said, mut functions, mut relaxations, mut library) = (vec![], vec![], vec![], BTreeSet::new());
    for u in units {
        let d = u.duties;
        errors.extend(d.faults.iter().map(|f| RunError(names.name(&fault(f)))));
        functions.extend(d.owes.iter().map(|o| &o.function).chain(d.nothing.iter().map(|(f, _)| f)).map(|f| names.name(f)));
        // Trust in a function that is waived and that no law leads to says nothing more: the two count once.
        let used = |s: &Spot| d.laws.iter().flat_map(|l| &l.needs).any(|n| n.spot.as_ref() == Some(s));
        let waived = |s: &Spot| d.owes.iter().any(|o| o.spot.as_ref() == Some(s) && matches!(o.state, State::Waived(_)));
        let (idle, trusted): (BTreeMap<&Spot, &Trusted>, BTreeMap<_, _>) = u.prepared.iter().flat_map(|p| &p.trusted).partition(|(s, _)| waived(s) && !used(s));
        for o in &d.owes {
            let minimum = match &o.state {
                // The laws that are there are owed below.
                State::Law(_) => continue,
                State::Waived(because) => {
                    let trusted = if o.spot.as_ref().is_some_and(|s| idle.contains_key(s)) { "; and the verifier is told not to look into it" } else { "" };
                    relaxations.push(format!("waived: `{}`: {because}{trusted}", o.function));
                    Minimum::Waived
                }
                State::OwesALaw => verified(none()),
            };
            owed.push(Obligation { claim: claim(&mut names, &o.function, "no law"), minimum });
        }
        let trusted: Vec<String> = trusted.into_values().map(trust).collect();
        relaxations.extend(trusted.iter().cloned());
        // What the source declares may be assumed, because it is counted, one by one. If the verifier lists anything else, or one of them
        // not, or is told to assume something in a body, then nobody knows what was assumed.
        if let (Ok(p), Ok(r)) = (&u.prepared, &u.report) {
            let assumed: Vec<String> = r.assumed.iter().map(|m| format!("the verifier is told to assume something: {}", m.text)).collect();
            relaxations.extend(assumed.iter().cloned());
            errors.extend(assumed.into_iter().chain(p.disagree(&r.trusted)).map(|why| RunError(names.name(&why))));
        }
        for law in &d.laws {
            let rests = rests(law, u.prepared.as_ref().ok().copied());
            let specified = rests.iter().map(|f| format!("specified by the verifier's library: `{f}`"));
            let admitted = set(&mut names, &trusted.iter().cloned().chain(specified).collect::<Vec<_>>());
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
                        Some(c) => shown(c, p, r).and_then(|()| depends(c, p, u.hidden, u.known)),
                        None => Err("the verifier was not asked about it".into()),
                    },
                };
                if shown.is_ok() {
                    let evidence = Evidence::Held { cover: every_input(), base: Base::Verifier, assumes: admitted.clone() };
                    found.push(Found { record: Record { job, evidence }, key, run });
                    library.extend(rests.iter().cloned());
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
    Concluded { jobs, owed, found, errors, said, functions, relaxations, library, names }
}

/// The functions of the standard library that the law and what it leads to call. What is trusted as a whole is not looked into.
fn rests(law: &Law, p: Option<&Prepared>) -> BTreeSet<String> {
    let trusted = |s: &Option<Spot>| s.as_ref().is_some_and(|s| p.is_some_and(|p| p.trusted.contains_key(s)));
    let needs = law.needs.iter().filter(|n| !trusted(&n.spot)).flat_map(|n| &n.rests);
    law.rests.iter().chain(needs).cloned().collect()
}

fn fault(f: &Fault) -> String { f.at.as_ref().map_or_else(|| f.text.clone(), |at| format!("{at}: {}", f.text)) }

fn trust(t: &Trusted) -> String { format!("taken on trust by the verifier: {}, {}", t.name, t.at) }

fn claim(names: &mut Names, subject: &str, statement: &str) -> ClaimId {
    ClaimId { kind: names.name("law"), subject: names.name(subject), statement: names.name(statement) }
}

/// The default: shown for every input, by the verifier or the proof kernel.
fn verified(assumes: Hashes) -> Minimum {
    Minimum::Need { cover: every_input(), bases: vec![Base::Verifier, Base::Kernel], assumes }
}

fn every_input() -> Coverage { Coverage::checked(Points::All).expect("every input is some input") }

fn none() -> Hashes { Hashes::checked(vec![]).expect("nothing is out of order in an empty list") }

fn set(names: &mut Names, all: &[String]) -> Hashes {
    let rising: BTreeMap<[u8; 32], Name> = all.iter().map(|t| names.name(t)).map(|n| (n.0, n)).collect();
    Hashes::checked(rising.into_values().collect()).expect("the keys of a tree rise")
}

/// Does the report say that this claim holds? What it has to name for that, and how.
fn shown(c: &Claim, p: &Prepared, r: &Report) -> Result<(), String> {
    if let Some(why) = c.spot.as_ref().and_then(|s| p.unread.get(s)) {
        return Err(why.clone());
    }
    if !r.looked() {
        return Err(format!("the verifier came to no function: {}", r.why()));
    }
    if let Some(at) = limit(c, r) {
        return Err(format!("the solver reached its limit at {at}"));
    }
    let named = |name: &str, what: &str| match r.shown.get(&joined(name)) {
        Some(true) => Ok(()),
        Some(false) => Err(format!("{what} is not shown{}", saying(c, p, r, name))),
        None => Err(format!("the report does not name {what}")),
    };
    // Of what is waived and not read there is no proof, and of what is taken on trust none either. Each of them is counted.
    let needs = || c.needs.iter().filter(|(_, s)| !s.as_ref().is_some_and(|s| p.waived.contains(s)));
    for (name, spot) in needs() {
        if let Some(why) = spot.as_ref().and_then(|s| p.unread.get(s)) {
            return Err(format!("the verifier cannot read `{name}`, which the law leads to: {why}. Write it in another way, or `{TRUST}` above it, which counts"));
        }
    }
    named(&c.printed, "the law")?;
    for (name, _) in needs().filter(|(_, s)| !s.as_ref().and_then(|s| p.trusted.get(s)).is_some_and(|t| t.listed)) {
        named(name, &format!("`{name}`, which the law leads to,"))?;
    }
    for (statement, what) in c.statements.iter().zip(["the claim", "that the function takes every input"]) {
        // Whoever else has this name has to be shown too.
        let all: Vec<_> = r.shown.iter().filter(|(name, _)| !statement.is_empty() && name.rsplit("::").next() == Some(statement)).collect();
        if all.is_empty() {
            return Err(format!("the report does not name {what}"));
        }
        if let Some((name, _)) = all.iter().find(|(_, shown)| !**shown) {
            return Err(format!("{what} is not shown{}", saying(c, p, r, name)));
        }
    }
    match r.shown.get(&joined(&c.opposite)) {
        Some(false) => Ok(()),
        Some(true) => Err("the opposite of the law is shown too: what the verifier takes on trust contradicts itself".into()),
        None => Err("the report does not name the opposite of the law".into()),
    }
}
const TRUST: &str = "#[cfg_attr(verus_keep_ghost, verifier::external_body)]";

/// Does the law fail when nothing is known of the answer of its function? If it holds then too, it says nothing about it. And if it fails,
/// that shows something only when the verifier knows the answer of everything else that the law leads to: `f(id(x)) == f(x)` fails as long
/// as nobody has said what `id` answers.
fn depends(c: &Claim, p: &Prepared, hidden: &[Result<Report, String>], known: &BTreeMap<String, Result<(), String>>) -> Result<(), String> {
    let what = format!("whether the law depends on the answer of `{}` is not known", c.subject);
    let mut tried = p.hidden.iter().zip(hidden).filter_map(|(h, r)| Some((h.subjects.get(&c.subject)?, r)));
    let (unknown, r) = tried.next().ok_or_else(|| format!("{what}: a macro writes the function, so there is no copy without its body"))?;
    let r = r.as_ref().map_err(|why| format!("{what}: {why}"))?;
    if let Some(at) = limit(c, r) {
        return Err(format!("{what}: the solver reached its limit at {at}"));
    }
    match (r.shown.get(&joined(&c.printed)), unknown) {
        (Some(true), _) => Err(format!("the law does not depend on the answer of `{}`", c.subject)),
        (Some(false), Some(why)) => Err(format!("{what}: {why}")),
        (Some(false), None) => c.led.iter().filter(|l| l.spot.is_none() || l.spot != c.about).try_for_each(|l| {
            let asked = || l.source.as_ref().and_then(|s| known.get(s)).cloned().unwrap_or_else(|| Err("nobody asked".into()));
            known_as(l, p).unwrap_or_else(|| asked().map_err(|why| format!("the law also leads to `{}`, and it is not shown that its specification leaves one answer: {why}", l.printed))).map_err(|why| format!("{what}: {why}"))
        }),
        (None, _) => Err(format!("{what}: {}", r.why())),
    }
}

fn limit<'a>(c: &Claim, r: &'a Report) -> Option<&'a At> { r.limits.iter().find(|at| at.file == c.file && c.lines.contains(&at.line)) }

/// The first message in the lines of the law, and the functions of which the law knows nothing.
fn saying(c: &Claim, p: &Prepared, r: &Report, name: &str) -> String {
    let here = |m: &str| c.lines.clone().any(|n| m.starts_with(&format!("{}:{n}: ", c.file)));
    let mut text = match r.messages.iter().find(|m| here(&m.text)) {
        Some(m) if name == c.printed => format!(" ({})", m.text),
        _ => String::new(),
    };
    for (name, _) in c.needs.iter().filter(|(_, s)| s.as_ref().is_some_and(|s| p.closes.contains(s))) {
        text += &format!("; `{name}` has a closure, a form that the verifier does not read by itself: of its answer nothing is known. Write it as a function");
    }
    for (name, why) in c.needs.iter().filter_map(|(n, s)| Some((n, p.silent.get(s.as_ref()?)?))) {
        text += &format!("; nothing is said of the answer of `{name}`: {why}. Write what it answers above it, `#[cfg_attr(verus_keep_ghost, verus_spec(answer => ensures ..))]`");
    }
    text
}
