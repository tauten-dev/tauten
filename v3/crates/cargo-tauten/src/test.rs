//! `cargo tauten test`: starts the verifier on a copy of each kernel, and hands what it wrote to the judge. What is claimed, and what
//! a report shows, is decided in `tauten-engines`; the colour in `tauten-verdict`, in [`judge`] and nowhere else.
use crate::Test;
use crate::run::{From, Read, Why, read, said_by};
use std::collections::BTreeMap;
use std::fs::File;
use std::io::{Read as _, Write};
use std::os::unix::process::ExitStatusExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::Instant;
use std::{env, fs};
use tauten_engines::conclude::{Concluded, Examined, conclude};
use tauten_engines::names::{Names, hash_of_all, hex};
use tauten_engines::report::{self, Ask, Ended, Report, Wrote, arguments};
use tauten_engines::source::{Prepared, prepare};
use tauten_rules::{Answer, Duties};
use tauten_verdict::run::RunId;
use tauten_verdict::verdict::{Build, Header, Panic, Plan, Reason, Verdict, unchecked, validate, verdict};

fn failed<E: std::fmt::Display>(path: &Path) -> impl Fn(E) -> Why + '_ { move |e| format!("{}: {e}", path.display()) }

pub fn test(options: &Test) -> Result<Answer, Why> {
    let started = Instant::now();
    let read = read(&options.check)?;
    // What has an effect or is on no list, no law can speak of.
    if read.kernels != Answer::Accepted {
        return Ok(read.kernels);
    }
    let runs = read.target.join("run");
    if runs.exists() {
        fs::remove_dir_all(&runs).map_err(failed(&runs))?;
    }
    let id = draw()?;
    let run = runs.join(id.iter().map(|b| format!("{b:02x}")).collect::<String>());
    let verifier = Verifier { program: env::var_os("TAUTEN_VERIFIER").unwrap_or_else(|| "verus".into()).into(), seconds: options.stop_after, started: Instant::now() };
    let mut units = vec![];
    for (duties, from) in read.duties.iter().zip(&read.from) {
        let prepared = if duties.laws.is_empty() { Err("it has no law".to_owned()) } else { prepared(&read, from, duties) };
        let folder = run.join(&duties.unit);
        let report = match &prepared {
            Ok(p) => verifier.report(p, from, &folder)?,
            Err(why) => Err(why.clone()),
        };
        let hidden = match (&prepared, &report) {
            (Ok(p), Ok(_)) => verifier.hidden(p, from, &folder)?,
            _ => vec![],
        };
        units.push((duties, prepared, report, hidden));
    }
    let seconds = verifier.started.elapsed().as_secs_f64();
    let examined: Vec<Examined<'_>> = units.iter().map(|(duties, p, r, hidden)| Examined { hidden, duties, prepared: p.as_ref().map_err(Clone::clone), report: r.as_ref().map_err(Clone::clone) }).collect();
    let concluded = conclude(id, &examined, &read.manifest);
    let header = header(&read, RunId::drawn(id))?;
    let (verdict, outcome) = judge(header, &concluded)?;
    keep(&run, &concluded, &outcome)?;
    print(&concluded, &verdict, &outcome, seconds, started.elapsed().as_secs_f64()).map_err(|e| format!("the output: {e}"))?;
    Ok(if matches!(verdict, Verdict::Green(_)) { Answer::Accepted } else { Answer::Refused })
}

/// The only place where the judge is asked.
fn judge(header: Header, c: &Concluded) -> Result<(Verdict, tauten_records::Outcome), Why> {
    let plan = Plan { header, cache: false, jobs: c.jobs.clone() };
    let mut valid = vec![];
    for f in &c.found {
        // One that is not admitted is missing, and its job is then not concluded.
        valid.extend(validate(&plan, f.clone()).ok());
    }
    let verdict = verdict(&plan, &c.owed, &valid, &c.errors);
    let outcome = tauten_records::Outcome::of(&plan.header, &verdict, &unchecked(&c.functions, &c.owed)).ok_or("the judge spoke of another run")?;
    Ok((verdict, outcome))
}

/// The id of this run, from the system's source of randomness.
fn draw() -> Result<[u8; 16], Why> {
    let source = Path::new("/dev/urandom");
    let mut id = [0; 16];
    File::open(source).and_then(|mut f| f.read_exact(&mut id)).map_err(failed(source))?;
    Ok(id)
}

/// Of the header the result names the run and the tree: here the facts of every kernel, which hold what the compiler resolved.
fn header(read: &Read, run: RunId) -> Result<Header, Why> {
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
    Ok(Header { schema: tauten_records::SCHEMA, tree: hash_of_all(read.facts.iter().map(Vec::as_slice)), build, run })
}

/// The input of the verifier, from the files that the compiler says it read.
fn prepared(read: &Read, from: &From, duties: &Duties) -> Result<Prepared, Why> {
    if !from.library {
        return Err("its laws are not in a library, and only a library is handed to the verifier".into());
    }
    let list = fs::read_to_string(&from.files).map_err(failed(&from.files))?;
    let mut files = BTreeMap::new();
    for file in sources(&list) {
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
    prepare(&from.source.to_string_lossy(), &files, duties).map_err(|all| all.iter().map(ToString::to_string).collect::<Vec<_>>().join("; "))
}

/// The files in a list of the compiler: each has a line of its own, `name:`, with a backslash before a space in the name.
fn sources(list: &str) -> Vec<String> {
    let names = list.lines().filter(|l| !l.starts_with('#')).filter_map(|l| l.strip_suffix(':'));
    names.map(|n| n.replace("\\ ", " ")).collect()
}

fn write(files: &BTreeMap<String, String>, folder: &Path) -> Result<(), Why> {
    for (path, text) in files {
        let file = folder.join(path);
        let above = file.parent().unwrap_or(folder);
        fs::create_dir_all(above).map_err(failed(above))?;
        fs::write(&file, text).map_err(failed(&file))?;
    }
    Ok(())
}

struct Verifier {
    program: PathBuf,
    /// For all units together, from `started`.
    seconds: u32,
    started: Instant,
}

impl Verifier {
    /// The first error is one of this program; the second says why there is no report.
    fn report(&self, p: &Prepared, from: &From, folder: &Path) -> Result<Result<Report, Why>, Why> {
        write(&p.files, folder)?;
        let trusted = match self.start(Ask::Trusted, from, folder)? {
            // Nothing is taken on trust: then this run has shown everything as well.
            Ok(all) if all.trusted.is_empty() => return Ok(Ok(all)),
            Ok(all) => all.trusted,
            Err(why) => return Ok(Err(why)),
        };
        Ok(self.start(Ask::Proofs, from, folder)?.map(|r| Report { trusted, ..r }))
    }

    /// The laws again, over functions without a body.
    fn hidden(&self, p: &Prepared, from: &From, folder: &Path) -> Result<Vec<Result<Report, Why>>, Why> {
        let mut all = vec![];
        for (n, h) in p.hidden.iter().enumerate() {
            let folder = folder.join(format!("hidden-{n}"));
            write(&h.files, &folder)?;
            all.push(self.start(Ask::Proofs, from, &folder)?);
        }
        Ok(all)
    }

    fn start(&self, ask: Ask, from: &From, folder: &Path) -> Result<Result<Report, Why>, Why> {
        let left = u64::from(self.seconds).saturating_sub(self.started.elapsed().as_secs());
        if left == 0 {
            return Ok(report::read(&Wrote { ended: Ended::OutOfTime, out: vec![], err: vec![] }));
        }
        let name = |what| folder.join(format!("{}.{what}", if ask == Ask::Trusted { "trusted" } else { "proofs" }));
        let (out, err) = (name("json"), name("messages"));
        let (to, beside) = (File::create(&out).map_err(failed(&out))?, File::create(&err).map_err(failed(&err))?);
        // `timeout` stops the solver too, which is a program of its own.
        let mut command = Command::new("timeout");
        command.arg("--signal=KILL").arg(left.to_string()).arg(&self.program).args(arguments(ask, &from.source.to_string_lossy(), &from.name, &from.edition));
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

fn print(c: &Concluded, v: &Verdict, outcome: &tauten_records::Outcome, verifier: f64, all: f64) -> std::io::Result<()> {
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
    writeln!(out, "not checked: how much of the answer a law fixes")?;
    match v {
        Verdict::Green(_) => writeln!(out, "verdict: green")?,
        Verdict::Red(reasons) => {
            for r in reasons {
                writeln!(out, "  {}", said(r, &c.names))?;
            }
            writeln!(out, "verdict: RED")?;
        }
    }
    out.flush()
}

fn said(r: &Reason, names: &Names) -> String {
    let claim = |c: &tauten_verdict::verdict::ClaimId| format!("`{}` by {}", names.text(&c.subject), names.text(&c.statement));
    match r {
        Reason::Error(e) => format!("error: {}", names.text(&e.0)),
        Reason::NothingAskedFor => "nothing is asked for: no law is owed, or every one is waived".into(),
        Reason::NotOfThisRun(j) => format!("a record of another run: {}", claim(&j.claim)),
        Reason::NotConcluded(j) => format!("not concluded: {}", claim(&j.claim)),
        Reason::Conflict(j) => format!("two answers: {}", claim(&j.claim)),
        Reason::Refuted(c) => format!("refuted: {}", claim(c)),
        Reason::NotShown(c) => format!("not shown: {}", claim(c)),
    }
}
