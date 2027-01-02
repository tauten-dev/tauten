//! A world for the skeleton: the files in memory, a reader that parses them, and engines that are programs, compiled and
//! run. Nothing in it is part of the tool.
use crate::kernel::{CargoTauten, ENGINE, READER, Rules, SERVER, Work};
use crate::policy::Tier;
use sketch_proposed::testing::{Memory, Sent};
use std::collections::{BTreeMap, HashMap};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::Mutex;
use tauten::design::{*, explore::{Rest, follow}, opening::Got, verdict::{Build, Panic}};

pub struct Site {
    pub memory: Memory,
    pub clock: Vec<u64>,
    pub run: u8,
    pub build: Build,
    /// What goes wrong in this run: each is a planted fault.
    pub faults: Faults,
    /// The programs of the engines that were started, in order.
    pub engines: Vec<String>,
    /// What was written as not met when each of them began. It is what is left of a run that is killed then.
    pub left: Vec<Vec<u8>>,
}
#[derive(Default)]
pub struct Faults {
    /// The engine with this number, from 0, ends without an answer.
    pub silent: Option<usize>,
    /// The engine with this number, from 0, is not run and ends with this.
    pub says: Option<(usize, Ended)>,
    /// The reader writes no file, or the facts of another schema.
    pub no_facts: bool,
    pub facts_schema: bool,
    /// The engine with this number, from 0, takes this many seconds.
    pub slow: Option<(usize, u32)>,
    /// This file is written while the first engine runs, or the reader where there is none.
    pub edited: Option<(String, String)>,
}
pub type Files = BTreeMap<String, String>;

/// A run from its first argument to its status, with all that it knew at the end.
pub struct Ran { pub status: u8, pub site: Site, pub work: Work }
/// Nothing: what reads a run here reads the state, and not the history.
#[derive(Debug, PartialEq, Eq, Hash, Data)]
struct Nothing;
impl<K: Kernel> History<K> for Nothing {
    fn begin() -> Self { Nothing }
    fn told(self, _: &Input<K::Command, K::Event>, _: &Action<K::Pass>) -> Self { self }
}
pub fn verb(tier: Tier) -> &'static str { ["build", "test", "merge", "qualify"][tier as usize] }
/// The tool in this world, up to its status.
pub fn to_its_end<R: Rules>(tier: Tier, world: &mut impl World) -> (u8, Work) {
    let inv = Invocation { args: vec!["tauten".into(), verb(tier).into()], vars: [(SERVER, "1".into())].into() };
    let mut work = None;
    let status = match follow::<CargoTauten<R>, _, Nothing>(&inv, world, |c, _| work = Some(c.state.work.clone())) {
        Ok(status) => status.number(),
        Err(Rest::Broken) => 70,
        Err(other) => panic!("{other:?}"),
    };
    (status, *work.expect("a run has a state"))
}

/// The files of a directory of the sketch: its package, its policy and its sources.
pub fn files_of(member: &str) -> Files {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("..").join(member);
    let mut files = Files::new();
    for name in ["Cargo.toml", "tauten.toml"] { files.insert(name.into(), std::fs::read_to_string(dir.join(name)).unwrap()); }
    for entry in std::fs::read_dir(dir.join("src")).unwrap() {
        let path = entry.unwrap().path();
        files.insert(format!("src/{}", path.file_name().unwrap().to_str().unwrap()), std::fs::read_to_string(&path).unwrap());
    }
    files
}
pub fn build(toolchain: &str) -> Build {
    Build { toolchain: toolchain.into(), target: "x86_64-unknown-linux-gnu".into(), features: vec![], cfg: vec![], overflow_checks: true, panic: Panic::Unwind, profile: "dev".into(), env: vec![] }
}

/// The files that the reader reads.
pub fn sources(files: &Files) -> Files { files.iter().filter(|(path, _)| path.starts_with("src/")).map(|(p, t)| (p.clone(), t.clone())).collect() }

impl Site {
    /// A checkout of these files. `kept` is what earlier runs left under `target/tauten`. Where it has no ledger, an empty one
    /// is there.
    pub fn of(files: &Files, kept: &BTreeMap<String, Vec<u8>>, run: u8) -> Site {
        let mut memory = Memory { here: vec![".".into()], ..Memory::default() };
        memory.dirs.extend([".", "./src", "./target", "./target/tauten", "./target/tauten/cache"].map(String::from));
        memory.files.extend(files.iter().map(|(p, t)| (format!("./{p}"), t.clone().into_bytes())));
        memory.files.extend(kept.iter().map(|(p, b)| (format!("./target/tauten/{p}"), b.clone())));
        memory.files.entry("./target/tauten/ledger.json".into()).or_insert_with(|| crate::files::write_book(&Default::default()));
        let toolchain = files["tauten.toml"].lines().find_map(|l| l.strip_prefix("toolchain = ")).unwrap().trim_matches('"').to_owned();
        Site { memory, clock: vec![], run, build: build(&toolchain), faults: Faults::default(), engines: vec![], left: vec![] }
    }
    /// What a later run may find: the records, and the manifest under the name of the base.
    pub fn kept(&self) -> BTreeMap<String, Vec<u8>> {
        self.memory.files.iter().filter_map(|(p, b)| Some((p.strip_prefix("./target/tauten/").filter(|p| p.starts_with("cache/"))?.to_owned(), b.clone()))).collect()
    }
    pub fn written(&self, name: &str) -> Option<&Vec<u8>> { self.memory.files.get(&format!("./target/tauten/{name}")) }
    /// The files below `target/tauten/cache` that this run asked for.
    pub fn cache_reads(&self) -> usize {
        self.memory.log.iter().filter(|s| matches!(s, Sent::Asked(Request::Read { path, .. }) if path.get().starts_with("target/tauten/cache/"))).count()
    }
    fn edit(&mut self) { if let Some((path, text)) = self.faults.edited.take() { self.memory.files.insert(format!("./{path}"), text.into_bytes()); } }

    fn read(&mut self, to: &str) -> Ended {
        if self.faults.no_facts { return Ended { code: Some(0), out: vec![] } }
        let files: Files = self.memory.files.iter().filter_map(|(p, b)| Some((p.strip_prefix("./")?.to_owned(), String::from_utf8(b.clone()).ok()?))).collect();
        match sketch_facts::read(&sources(&files), self.build.clone()) {
            Ok(mut facts) => {
                if self.faults.facts_schema { facts.schema += 1; }
                self.memory.files.insert(format!("./{to}"), facts.encode());
                Ended { code: Some(0), out: vec![] }
            }
            Err(why) => Ended { code: Some(1), out: why.into_bytes() },
        }
    }
    fn engine(&mut self, dir: &str) -> Ended {
        let program = String::from_utf8(self.memory.files[&format!("./{dir}/main.rs")].clone()).unwrap();
        let silent = self.faults.silent == Some(self.engines.len());
        let says = self.faults.says.take_if(|(n, _)| *n == self.engines.len());
        self.engines.push(program.clone());
        self.left.push(self.written("failed.json").cloned().unwrap_or_default());
        if let Some((_, ended)) = says { return ended }
        if silent { Ended { code: None, out: vec![] } } else { run(&program) }
    }
}

/// Compiles a program with the pinned compiler and runs it, in a directory of its own. The same text is compiled once.
pub fn run(program: &str) -> Ended {
    static BUILT: Mutex<Option<HashMap<String, PathBuf>>> = Mutex::new(None);
    let mut built = BUILT.lock().unwrap();
    let built = built.get_or_insert_default();
    let name = format!("{}-{}", std::process::id(), built.len());
    let exe = built.entry(program.to_owned()).or_insert_with(|| {
        let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../../target/sketch/engines").join(name);
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join("main.rs"), program).unwrap();
        let out = Command::new("rustc").args(["--edition", "2024", "-C", "debuginfo=0", "-o", "engine", "main.rs"])
            // Cargo's own setting, where this machine has one.
            .args(std::env::var("CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_LINKER").map(|l| format!("-Clinker={l}")).ok()).current_dir(&dir).output().unwrap();
        if !out.status.success() { std::fs::write(dir.join("error"), &out.stderr).unwrap(); }
        dir.join("engine")
    });
    match Command::new(&*exe).env_clear().output() {
        Ok(o) => Ended { code: o.status.code().and_then(|c| u8::try_from(c).ok()), out: o.stdout },
        Err(_) => Ended { code: Some(101), out: std::fs::read(exe.with_file_name("error")).unwrap_or_default() },
    }
}
/// Removes what `run` has built. For the end of a program.
pub fn sweep() {
    let all = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../../target/sketch/engines");
    for entry in std::fs::read_dir(all).into_iter().flatten().flatten() {
        if entry.file_name().to_string_lossy().starts_with(&format!("{}-", std::process::id())) { let _ = std::fs::remove_dir_all(entry.path()); }
    }
}

impl World for Site {
    fn ask(&mut self, request: &Request) -> Answer {
        let answer = self.memory.ask(request);
        match request {
            Request::Random => Answer::Random([self.run; 16]),
            // The first reading is the start, and the next the end.
            Request::Now => Answer::Time(if self.clock.is_empty() { 0 } else { self.clock.remove(0) }),
            Request::Spawn { program, args } => {
                let ended = if *program == READER { self.read(&args[0]) } else { assert_eq!(*program, ENGINE); self.engine(&args[0]) };
                self.edit();
                self.memory.events.push_back(RawEvent::ChildEnded { child: Child(1), ended });
                answer
            }
            _ => answer,
        }
    }
    fn publish(&mut self, step: &publication::Step) -> Result<(), Error> { self.memory.publish(step) }
    fn open(&mut self, step: &opening::Step) -> Got { self.memory.open(step) }
    fn next(&mut self, wait: &Wait) -> Option<RawEvent> {
        // A slow engine is still running when a wait ends that is shorter than it; its end stays in the queue.
        let late = self.faults.slow.is_some_and(|(n, takes)| self.engines.len() == n + 1 && wait.deadline().is_some_and(|d| d.0 < takes));
        if late { self.faults.slow = None; return Some(RawEvent::Deadline) }
        self.memory.next(wait)
    }
}
