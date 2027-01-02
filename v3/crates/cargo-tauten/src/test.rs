//! `cargo tauten test`: starts the verifier on a copy of each kernel, and hands what it wrote to the judge. What is claimed, and what
//! a report shows, is decided in `tauten-engines`; the colour in `tauten-verdict`, in [`judge`] and nowhere else.
use crate::Test;
use crate::run::{From, Read, Why, read, said_by, sources};
use std::collections::BTreeMap;
use std::fs::File;
use std::io::{Read as _, Write};
use std::os::unix::process::ExitStatusExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;
use std::{env, fs};
use tauten_engines::conclude::{Concluded, Examined, conclude};
use tauten_engines::names::{Names, hash_of_all, hex};
use tauten_engines::report::{self, Ask, Ended, Report, Wrote, arguments};
use tauten_engines::same::{self, Asked, Text, Way, asked, differs, unasked};
use tauten_engines::source::{Given, Hidden, Prepared, bare, blamed, prepare};
use tauten_facts::{Made, told};
use tauten_rules::{Answer, Duties};
use tauten_verdict::run::RunId;
use tauten_verdict::verdict::{Build, Header, Panic, Plan, Reason, Verdict, unchecked, verdict};

fn failed<E: std::fmt::Display>(path: &Path) -> impl Fn(E) -> Why + '_ { move |e| format!("{}: {e}", path.display()) }

pub fn test(options: &Test) -> Result<Answer, Why> {
    let started = Instant::now();
    let read = read(&options.check)?;
    // What has an effect or is on no list, no law can speak of.
    if read.kernels != Answer::Accepted {
        return Ok(read.kernels);
    }
    let id = draw()?;
    let run = read.target.join("run").join(id.iter().map(|b| format!("{b:02x}")).collect::<String>());
    let verifier = Verifier { program: env::var_os("TAUTEN_VERIFIER").unwrap_or_else(|| "verus".into()).into(), seconds: options.stop_after, started: Instant::now() };
    let (mut units, mut compared, mut texts) = (vec![], vec![], vec![]);
    for (duties, from) in read.duties.iter().zip(&read.from) {
        let folder = run.join(&duties.unit);
        let source = source(&read, from, duties);
        if let Ok((files, _)) = &source {
            texts.extend(files.iter().map(|(path, text)| format!("{path}\0{text}")));
        }
        let shown = match source {
            Ok((files, asked)) => {
                let shown = verifier.shown(&files, &asked, duties, from, &folder)?;
                let same = match &shown.0 {
                    Ok(p) => one_program(&read, &asked, &files, p, &folder)?,
                    Err(_) => Ok(()),
                };
                compared.extend(asked.compared(&files));
                match same {
                    Ok(()) => shown,
                    Err(why) => (Err(why), shown.1, vec![]),
                }
            }
            Err(why) => (Err(why.clone()), Err(why), vec![]),
        };
        units.push((duties, shown));
    }
    let seconds = verifier.started.elapsed().as_secs_f64();
    let examined: Vec<Examined<'_>> = units.iter().map(|(duties, (p, r, hidden))| Examined { hidden, duties, prepared: p.as_ref().map_err(Clone::clone), report: r.as_ref().map_err(Clone::clone) }).collect();
    let concluded = conclude(id, &examined, &read.manifest);
    let header = header(&read, &texts, RunId::drawn(id))?;
    let (verdict, outcome) = judge(header, &concluded)?;
    keep(&run, &concluded, &outcome)?;
    compared.sort();
    compared.dedup();
    print(&concluded, &verdict, &outcome, &compared, [seconds, started.elapsed().as_secs_f64()]).map_err(|e| format!("the output: {e}"))?;
    Ok(if matches!(verdict, Verdict::Green(_)) { Answer::Accepted } else { Answer::Refused })
}

/// The only place where the judge is asked.
fn judge(header: Header, c: &Concluded) -> Result<(Verdict, tauten_records::Outcome), Why> {
    let plan = Plan::checked(header, false, c.jobs.clone()).ok_or("the plan has one job twice")?;
    // A record that does not fit the plan is left out there, and its job is then not concluded.
    let verdict = verdict(&plan, &c.owed, &c.found, &c.errors);
    let outcome = tauten_records::Outcome::of(plan.header(), &verdict, &unchecked(&c.functions, &c.owed)).ok_or("the judge spoke of another run")?;
    Ok((verdict, outcome))
}

/// The id of this run, from the system's source of randomness.
fn draw() -> Result<[u8; 16], Why> {
    let source = Path::new("/dev/urandom");
    let mut id = [0; 16];
    File::open(source).and_then(|mut f| f.read_exact(&mut id)).map_err(failed(source))?;
    Ok(id)
}

/// Of the header the result names the run and the tree: here the facts of every kernel, which hold what the compiler resolved, and
/// the text of its sources, which holds the annotations.
fn header(read: &Read, texts: &[String], run: RunId) -> Result<Header, Why> {
    let mut names = Names::default();
    let version = said_by(Command::new(env::var_os("RUSTC").unwrap_or_else(|| "rustc".into())).arg("-vV").current_dir(&read.root))?;
    let host = version.lines().find_map(|l| l.strip_prefix("host: ")).ok_or("the compiler does not name its host")?;
    // `cargo tauten` builds with the profile for development and no feature beside the default ones. Nothing is judged by this.
    let build = Build {
        toolchain: names.name(&version),
        target: names.name(host),
        features: vec![],
        cfg: vec![],
        overflow_checks: true,
        panic: Panic::Unwind,
        profile: names.name("dev"),
        env: vec![],
    };
    Ok(Header { schema: tauten_records::SCHEMA, tree: hash_of_all(read.facts.iter().map(Vec::as_slice).chain(texts.iter().map(String::as_bytes))), build, run })
}

type Files = BTreeMap<String, String>;

/// The files that the compiler says it read, and what it was asked.
fn source(read: &Read, from: &From, duties: &Duties) -> Result<(Files, Asked), Why> {
    if duties.laws.is_empty() {
        return Err("it has no law".into());
    }
    if !from.library {
        return Err("its laws are not in a library, and only a library is handed to the verifier".into());
    }
    let mut files = BTreeMap::new();
    for file in sources(&from.files)? {
        let path = Path::new(&file);
        if path.is_absolute() || path.components().any(|c| c.as_os_str() == "..") {
            return Err(format!("{file} lies outside the workspace, and is not handed to the verifier"));
        }
        let text = fs::read_to_string(read.root.join(path)).map_err(failed(path))?;
        files.insert(file, text);
    }
    if let Some(name) = from.variables.first() {
        return Err(format!("its source reads the variable {name} while it is compiled, and the verifier might see another value"));
    }
    if let Some(why) = same::on_the_target(&files) {
        return Err(why);
    }
    Ok((files, asked(&from.asked)?))
}

/// Asks the compiler of the product what it makes of the source in every way that counts, and of the copies. The second error says
/// where they are not one program.
fn one_program(read: &Read, asked: &Asked, files: &Files, p: &Prepared, folder: &Path) -> Result<Result<(), Why>, Why> {
    let (plain, untested) = match (bare(files, false), bare(files, true)) {
        (Ok(a), Ok(b)) => (a, b),
        (Err(o), _) | (_, Err(o)) => return Ok(Err(said(&o))),
    };
    let at = |t: Text| folder.join(match t {
        Text::Source => "source",
        Text::Bare => "bare",
        Text::Untested => "untested",
        Text::Copy => "copy",
    });
    for (text, files) in [(Text::Source, files), (Text::Bare, &plain), (Text::Untested, &untested), (Text::Copy, &p.files)] {
        write(files, &at(text))?;
    }
    // The first is compiled where it lies, and the others from what was read there: then nothing has changed between the two.
    let base = match made(read, &asked.base(), &read.root, &folder.join("built.made"))? {
        (Some(m), _) => m,
        (None, why) => return Ok(Err(format!("the source did not compile a second time: {why}"))),
    };
    if let Some(why) = unasked(&base) {
        return Ok(Err(why));
    }
    let ways = match asked.ways(files) {
        Ok(ways) => ways,
        Err(why) => return Ok(Err(why)),
    };
    let one = |n: usize| -> Result<Option<Why>, Why> {
        let way = &ways[n];
        let (made, messages) = made(read, way, &at(way.text), &folder.join(format!("{n}.made")))?;
        let strange = if way.text == Text::Bare { same::reported(&messages).into_iter().next() } else { None };
        Ok(strange.or_else(|| match made {
            Some(m) => differs(&base, &m, way),
            None if way.may_fail() => None,
            None => Some(format!("{} does not compile: {}", way.name, messages_of(&messages))),
        }))
    };
    let answers = at_once(ways.len(), 4, one)?;
    Ok(answers.into_iter().flatten().next().map_or(Ok(()), Err))
}

/// What the compiler makes of a source, or nothing if it does not compile; and what it said.
fn made(read: &Read, way: &Way, folder: &Path, file: &Path) -> Result<(Option<Made>, String), Why> {
    let mut reader = Command::new(&read.reader);
    reader.arg("--made").arg(file).args(&way.arguments).current_dir(folder).env(told::SYSROOT, &read.sysroot);
    let done = reader.stdin(Stdio::null()).output().map_err(failed(&read.reader))?;
    let said = String::from_utf8_lossy(&done.stderr).into_owned();
    if !done.status.success() || !file.exists() {
        return Ok((None, said));
    }
    let bytes = fs::read(file).map_err(failed(file))?;
    tauten_facts::read_made(&bytes).map(|m| (Some(m), said)).map_err(failed(file))
}

/// The first error in the messages of the compiler.
fn messages_of(text: &str) -> String {
    let wrote = Wrote { ended: Ended::Status(1), out: vec![], err: text.as_bytes().to_vec() };
    report::messages(&wrote).into_iter().next().unwrap_or_else(|| "it does not say why".into())
}

fn said(all: &[tauten_engines::source::Obstacle]) -> Why { all.iter().map(ToString::to_string).collect::<Vec<_>>().join("; ") }

fn write(files: &BTreeMap<String, String>, folder: &Path) -> Result<(), Why> {
    for (path, text) in files {
        let file = folder.join(path);
        let above = file.parent().unwrap_or(folder);
        fs::create_dir_all(above).map_err(failed(above))?;
        fs::write(&file, text).map_err(failed(&file))?;
    }
    Ok(())
}

/// Does this for each number below `count`, in so many threads, and gives the answers in their order.
fn at_once<T: Send>(count: usize, threads: usize, one: impl Fn(usize) -> Result<T, Why> + Sync) -> Result<Vec<T>, Why> {
    let next = AtomicUsize::new(0);
    let some = || {
        let mut found = vec![];
        loop {
            match next.fetch_add(1, Ordering::Relaxed) {
                n if n < count => found.push((n, one(n)?)),
                _ => return Ok(found),
            }
        }
    };
    let all: Vec<Result<Vec<(usize, T)>, Why>> = std::thread::scope(|s| {
        let all: Vec<_> = (0..threads.min(count)).map(|_| s.spawn(some)).collect();
        all.into_iter().map(|t| t.join().unwrap_or_else(|_| Err("a part of this program stopped".into()))).collect()
    });
    let mut found = vec![];
    for part in all {
        found.extend(part?);
    }
    found.sort_by_key(|(n, _)| *n);
    Ok(found.into_iter().map(|(_, t)| t).collect())
}

type Shown = (Result<Prepared, Why>, Result<Report, Why>, Vec<Result<Report, Why>>);

/// Each of these items is given to the verifier in the next way. No: every one of them has been tried in every way.
fn less(given: &mut Given, blamed: Given) -> bool {
    const WAYS: usize = 4;
    let mut new = false;
    for (item, (_, why)) in blamed {
        let (times, said) = given.entry(item).or_default();
        new |= *times < WAYS;
        *times += 1;
        *said = why;
    }
    new
}

/// Of which function beside the hidden ones less is known in this copy than in the one with every body.
fn others(h: &Hidden, duties: &Duties, before: &Given, after: &Given) -> Option<Why> {
    let about = duties.laws.iter().flat_map(|l| &l.about).filter(|a| h.subjects.contains_key(&format!("{}::{}", duties.package, a.name)));
    let own: Vec<_> = about.filter_map(|a| a.spot.as_ref()).collect();
    let more = after.iter().find(|(spot, (times, _))| !own.contains(spot) && before.get(*spot).is_none_or(|(t, _)| t != times));
    more.map(|(spot, (_, why))| format!("without its body the verifier cannot read what stands in {} either: {why}", spot.file))
}

struct Verifier {
    program: PathBuf,
    /// For all units together, from `started`.
    seconds: u32,
    started: Instant,
}

impl Verifier {
    /// What the verifier says of a kernel, and of its copies without bodies. What it cannot read, it is given less of, item by item, so
    /// that one function does not sink the laws of the others.
    fn shown(&self, files: &Files, asked: &Asked, duties: &Duties, from: &From, folder: &Path) -> Result<Shown, Why> {
        let root = from.source.to_string_lossy();
        let prepare = |given: &Given| prepare(&root, files, duties, given).map_err(|o| said(&o));
        let mut given = Given::new();
        let (p, report) = loop {
            let p = match prepare(&given) {
                Ok(p) => p,
                Err(why) => return Ok((Err(why.clone()), Err(why), vec![])),
            };
            let report = self.report(&p, from, asked, folder)?;
            match &report {
                Ok(r) if !r.looked() && less(&mut given, blamed(&p, None, r)) => {}
                _ => break (p, report),
            }
        };
        if !report.as_ref().is_ok_and(Report::looked) {
            return Ok((Ok(p), report, vec![]));
        }
        let count = p.hidden.len();
        // Each copy by itself: what one of them cannot say of a function, another one may.
        let one = |n: usize| -> Result<Result<Report, Why>, Why> {
            let (mut given, mut again) = (given.clone(), None);
            let before = given.clone();
            loop {
                let p: &Prepared = again.as_ref().unwrap_or(&p);
                let folder = folder.join(format!("hidden-{n}"));
                write(&p.hidden[n].files, &folder)?;
                let report = self.start(Ask::Proofs, from, asked, &folder)?;
                let new = match &report {
                    Ok(r) if !r.looked() && less(&mut given, blamed(p, Some(n), r)) => prepare(&given).ok().filter(|new| new.hidden.len() == count),
                    _ => None,
                };
                match new {
                    Some(new) => again = Some(new),
                    // A law may fail here because less is known of another function. Then it does not show that it needs this one.
                    None => return Ok(report.and_then(|r| others(&p.hidden[n], duties, &before, &given).map_or(Ok(r), Err))),
                }
            }
        };
        let hidden = at_once(count, 3, one)?;
        Ok((Ok(p), report, hidden))
    }

    /// The first error is one of this program; the second says why there is no report.
    fn report(&self, p: &Prepared, from: &From, asked: &Asked, folder: &Path) -> Result<Result<Report, Why>, Why> {
        let folder = folder.join("copy");
        write(&p.files, &folder)?;
        let listed = match self.start(Ask::Trusted, from, asked, &folder)? {
            // Nothing is taken on trust: then this run has shown everything as well.
            Ok(all) if all.trusted.is_empty() && all.assumed.is_empty() => return Ok(Ok(all)),
            Ok(all) => all,
            Err(why) => return Ok(Err(why)),
        };
        Ok(self.start(Ask::Proofs, from, asked, &folder)?.map(|r| Report { trusted: listed.trusted, assumed: listed.assumed, ..r }))
    }

    fn start(&self, ask: Ask, from: &From, asked: &Asked, folder: &Path) -> Result<Result<Report, Why>, Why> {
        let left = u64::from(self.seconds).saturating_sub(self.started.elapsed().as_secs());
        if left == 0 {
            return Ok(report::read(&Wrote { ended: Ended::OutOfTime, out: vec![], err: vec![] }));
        }
        let name = |what| folder.join(format!("{}.{what}", if ask == Ask::Trusted { "trusted" } else { "proofs" }));
        let (out, err) = (name("json"), name("messages"));
        let (to, beside) = (File::create(&out).map_err(failed(&out))?, File::create(&err).map_err(failed(&err))?);
        // `timeout` stops the solver too, which is a program of its own.
        let mut command = Command::new("timeout");
        command.arg("--signal=KILL").arg(left.to_string()).arg(&self.program).args(arguments(ask, &from.source.to_string_lossy(), &from.name, &from.edition, &asked.features));
        let status = command.current_dir(folder).stdin(Stdio::null()).stdout(to).stderr(beside).status();
        let ended = match status {
            Err(e) => Ended::NotStarted(format!("timeout: {e}")),
            Ok(_) if self.started.elapsed().as_secs() >= u64::from(self.seconds) => Ended::OutOfTime,
            Ok(s) => match s.code() {
                // What `timeout` says of a program that it cannot start.
                Some(126 | 127) => Ended::NotStarted(format!("there is no program {}", self.program.display())),
                // What a shell says of a program that a signal ended.
                Some(n) if n > 128 => Ended::Killed,
                Some(n) => Ended::Status(n),
                None => s.signal().map_or(Ended::Status(-1), |_| Ended::Killed),
            },
        };
        let wrote = Wrote { ended, out: fs::read(&out).map_err(failed(&out))?, err: fs::read(&err).map_err(failed(&err))? };
        Ok(report::read(&wrote))
    }
}

/// The records as the verifier's adapter found them, the result, and the text of each name.
fn keep(run: &Path, c: &Concluded, outcome: &tauten_records::Outcome) -> Result<(), Why> {
    let records = run.join("records");
    fs::create_dir_all(&records).map_err(failed(&records))?;
    let put = |path: PathBuf, bytes: &[u8]| fs::write(&path, bytes).map_err(failed(&path));
    for f in &c.found {
        let bytes = tauten_records::write_record(f);
        put(records.join(format!("{}.json", hex(&hash_of_all([bytes.as_slice()])))), &bytes)?;
    }
    put(run.join("verdict.json"), &tauten_records::write_result(outcome))?;
    let names: BTreeMap<String, &str> = c.names.all().collect();
    put(run.join("names.json"), serde_json::to_string_pretty(&names).map_err(|e| e.to_string())?.as_bytes())
}

fn print(c: &Concluded, v: &Verdict, outcome: &tauten_records::Outcome, compared: &[String], [verifier, all]: [f64; 2]) -> std::io::Result<()> {
    let mut out = std::io::BufWriter::new(std::io::stdout().lock());
    writeln!(out, "\nlaws:")?;
    for s in &c.said {
        match &s.why_not {
            None => writeln!(out, "  verified: {} by {}", s.subject, s.law)?,
            Some(why) => writeln!(out, "  NOT CONCLUDED: {} by {}: {why}", s.subject, s.law)?,
        }
    }
    writeln!(out, "counted relaxations: {}", c.relaxations.len())?;
    for r in &c.relaxations {
        writeln!(out, "  {r}")?;
    }
    writeln!(out, "functions that owe nothing: {}", outcome.unchecked.len())?;
    for f in &outcome.unchecked {
        writeln!(out, "  {}", c.names.text(f))?;
    }
    writeln!(out, "time: {all:.1} s, of these {verifier:.1} s with the verifier")?;
    for line in compared {
        writeln!(out, "{line}")?;
    }
    writeln!(out, "not checked: how much of the answer a law fixes, and whether a law needs the answer where the verifier cannot decide that")?;
    match v {
        Verdict::Green(_) => writeln!(out, "verdict: green")?,
        Verdict::Red(reasons) => {
            for r in reasons {
                writeln!(out, "  {}", reason(r, &c.names))?;
            }
            writeln!(out, "verdict: RED")?;
        }
    }
    out.flush()
}

fn reason(r: &Reason, names: &Names) -> String {
    let claim = |c: &tauten_verdict::verdict::ClaimId| format!("`{}` by {}", names.text(&c.subject), names.text(&c.statement));
    match r {
        Reason::Error(e) => format!("error: {}", names.text(&e.0)),
        Reason::NothingAskedFor => "nothing is asked for: no law is owed, or every one is waived".into(),
        Reason::NotOwed(j) => format!("nobody owes what this job is about: {}", claim(&j.claim)),
        Reason::NotConcluded(j) => format!("not concluded: {}", claim(&j.claim)),
        Reason::Conflict(j) => format!("two answers: {}", claim(&j.claim)),
        Reason::Refuted(c) => format!("refuted: {}", claim(c)),
        Reason::NotShown(c) => format!("not shown: {}", claim(c)),
    }
}
