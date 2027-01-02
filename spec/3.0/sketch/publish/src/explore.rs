//! The six rules of page 0 and a breadth-first explorer over the required shape "command, crash, any command, crash,
//! any command": at most 3 commands and 2 crashes, a crash between any two transitions, and every command followed to
//! its end. What a claim remembers stands beside the configuration, and no rule reads it.

use crate::kernel::{Action, Input, State, Version, step};
use crate::model::{self, Answer, Change, DST, Dir, Outcome, Request, TMP};
use std::collections::{BTreeSet, HashMap, HashSet};
use std::fmt::Debug;
use std::hash::Hash;
use std::rc::Rc;

pub type Value = Option<Vec<u8>>;

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Pend {
    /// No process, and what the last one said when it ended: success or not. `None` when it was killed, or none ran.
    Off(Option<bool>),
    Idle(Input),
    Busy(Request),
}
impl Pend {
    pub fn off(&self) -> bool { matches!(self, Pend::Off(_)) }
}

/// A value kept beside the configuration.
pub trait Memory: Clone + Eq + Hash + Debug {
    fn first(start: &Dir) -> Self;
    /// Rule (start). Only the old claims look at the world here; a history has no such moment.
    fn started(&mut self, _: &Dir, _: &Value) {}
    /// Rule (kernel): what the kernel was told, and what it did.
    fn told(&mut self, input: &Input, action: &Action);
}

/// What the old claims need.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Ghost {
    /// What a reader saw as `dst`, and what was durable as `dst`, when the last command started; and its new value.
    pub saw: Value, pub held: Value, pub new: Option<Value>,
    /// Every value asked for so far, and the first.
    pub ever: BTreeSet<Value>,
    /// The last acknowledged value and every value asked for since.
    pub allowed: BTreeSet<Value>,
}
impl Memory for Ghost {
    fn first(w: &Dir) -> Ghost {
        let (saw, held) = (w.seen().content(DST), w.durable.content(DST));
        Ghost { ever: [saw.clone(), held.clone()].into(), allowed: [saw.clone(), held.clone()].into(), saw, held, new: None }
    }
    fn started(&mut self, w: &Dir, new: &Value) {
        (self.saw, self.held, self.new) = (w.seen().content(DST), w.durable.content(DST), Some(new.clone()));
        self.ever.insert(new.clone());
        self.allowed.insert(new.clone());
    }
    fn told(&mut self, _: &Input, action: &Action) {
        if *action == Action::Exit(true) { self.allowed = self.new.iter().cloned().collect(); }
    }
}

/// The history of publications, a fold over what the kernel was told and did.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct History {
    /// Every value asked for, and every one that the starting directory could yield.
    pub asked: BTreeSet<Value>,
    /// The last acknowledged value and every value asked for since.
    pub since: BTreeSet<Value>,
    pub now: Value,
}
impl Memory for History {
    fn first(w: &Dir) -> History { History { asked: w.after(DST), since: w.after(DST), now: None } }
    fn told(&mut self, input: &Input, action: &Action) {
        if let Input::Start(value) = input {
            self.now = Some(value.clone());
            self.asked.insert(self.now.clone());
            self.since.insert(self.now.clone());
        }
        if *action == Action::Exit(true) { self.since = [self.now.clone()].into(); }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Config<H> { pub s: State, pub w: Dir, pub p: Pend, pub h: H, pub commands: u8, pub crashes: u8 }

impl<H: Memory> Config<H> {
    pub fn start(w: Dir) -> Self { Config { s: State::default(), h: H::first(&w), w, p: Pend::Off(None), commands: 0, crashes: 0 } }
    pub fn seen(&self) -> Value { self.w.seen().content(DST) }
    pub fn durable(&self) -> Value { self.w.durable.content(DST) }
}

/// A claim reads a configuration and every content that a power loss can leave as `dst` there.
pub type Claim<H> = fn(&Config<H>, &BTreeSet<Value>) -> bool;
fn both(c: &Config<Ghost>, ok: impl Fn(&Value) -> bool) -> bool { ok(&c.seen()) && ok(&c.durable()) }
/// The old claim, with "old" read as what a reader saw when the command started.
pub fn old_or_new_seen(c: &Config<Ghost>, _: &BTreeSet<Value>) -> bool { c.h.new.as_ref().is_none_or(|new| both(c, |v| *v == c.h.saw || v == new)) }
/// The same with "old" read as what was durable then.
pub fn old_or_new_durable(c: &Config<Ghost>, _: &BTreeSet<Value>) -> bool { c.h.new.as_ref().is_none_or(|new| both(c, |v| *v == c.h.held || v == new)) }
/// Never a mixture: some value that was asked for, whole.
pub fn whole(c: &Config<Ghost>, _: &BTreeSet<Value>) -> bool { both(c, |v| c.h.ever.contains(v)) }
/// With history: the last acknowledged value, or one asked for since.
pub fn acknowledged_or_later(c: &Config<Ghost>, _: &BTreeSet<Value>) -> bool { both(c, |v| c.h.allowed.contains(v)) }
pub const OLD_CLAIMS: [(&str, Claim<Ghost>); 4] = [("old (as seen) or new", old_or_new_seen), ("old (as durable) or new", old_or_new_durable),
    ("whole", whole), ("acknowledged or later", acknowledged_or_later)];

/// What a reader sees was asked for, whole.
pub fn p1(c: &Config<History>, _: &BTreeSet<Value>) -> bool { c.h.asked.contains(&c.seen()) }
/// What is durable was asked for, whole.
pub fn p2(c: &Config<History>, _: &BTreeSet<Value>) -> bool { c.h.asked.contains(&c.durable()) }
/// What is durable, or can be after a power loss, is the last acknowledged value or one asked for since.
pub fn p3(c: &Config<History>, after: &BTreeSet<Value>) -> bool { c.h.since.contains(&c.durable()) && after.is_subset(&c.h.since) }
pub const CLAIMS: [(&str, Claim<History>); 3] = [("P1", p1), ("P2", p2), ("P3", p3)];

#[derive(Clone, Copy)]
pub struct Bound {
    pub commands: u8, pub crashes: u8, pub kill: bool, pub power: bool, pub others: bool,
    /// A request may fail; and a move that was made may be reported as failed.
    pub failures: bool, pub late_failures: bool,
}
pub const OLD_SHAPE: Bound = Bound { commands: 3, crashes: 2, kill: true, power: true, failures: true, late_failures: false, others: false };
pub const REQUIRED: Bound = Bound { late_failures: true, ..OLD_SHAPE };
pub const CALM: Bound = Bound { commands: u8::MAX, crashes: 0, kill: false, power: false, failures: false, late_failures: false, others: false };

fn dir(files: &[(&'static str, u8, &[u8])]) -> Dir {
    let mut w = Dir::default();
    for (n, i, b) in files {
        w.durable.entries.insert(n, *i);
        w.durable.data.insert(*i, b.to_vec());
    }
    w
}
/// `dst` holds A, or is absent; `tmp` is absent, or is left over with other content. Everything durable.
pub fn settled_starts() -> Vec<Dir> {
    vec![dir(&[(DST, 0, b"aa")]), dir(&[]), dir(&[(DST, 0, b"aa"), (TMP, 1, b"xxx")]), dir(&[(TMP, 0, b"xxx")])]
}
pub fn start_with_a_pending_rename() -> Dir { Dir { pending: vec![Change::Rename(TMP, DST)], ..settled_starts().remove(2) } }
/// An earlier start of something else renamed `dst` to `tmp`: a power loss can still bring `dst` back.
pub fn start_with_dst_renamed_to_tmp() -> Dir { Dir { pending: vec![Change::Rename(DST, TMP)], ..settled_starts().remove(0) } }
pub fn start_with_one_file_under_both_names() -> Dir { dir(&[(DST, 0, b"aa"), (TMP, 0, b"aa")]) }
pub fn starts() -> Vec<Dir> {
    let more = [start_with_a_pending_rename(), start_with_dst_renamed_to_tmp(), start_with_one_file_under_both_names()];
    settled_starts().into_iter().chain(more).collect()
}

fn kind(r: &Request) -> &'static str {
    match r {
        Request::Write { .. } => "write tmp", Request::WriteNew { .. } => "create tmp", Request::Fill { .. } => "fill tmp",
        Request::SyncData { .. } => "sync data", Request::Rename { .. } => "rename over dst", Request::Remove { .. } => "remove tmp",
        Request::SyncEntries => "sync entries",
    }
}

/// What the kernel and the pending request can do next: the quiet moves.
pub fn quiet<H: Memory>(v: &Version, c: &Config<H>, b: &Bound) -> Vec<(String, Config<H>)> {
    match &c.p {
        Pend::Off(_) => vec![],
        Pend::Idle(input) => {
            let (s, action) = step(v, c.s.clone(), input.clone());
            let mut h = c.h.clone();
            h.told(input, &action);
            let (how, p) = match action {
                Action::Do(r) => ("kernel", Pend::Busy(r)),
                Action::Exit(ok) => (if ok { "exit 0" } else { "exit 1" }, Pend::Off(Some(ok))),
            };
            vec![(how.into(), Config { s, h, p, ..c.clone() })]
        }
        Pend::Busy(request) => {
            let mut all = vec![];
            for (n, (w, outcome)) in model::sem(&c.w, request).into_iter().enumerate() {
                let failed = outcome == Outcome::Answered(Answer::Failed);
                // A failure that is the only outcome is no choice of the world.
                if failed && !b.failures && n > 0 { continue }
                if b.late_failures && !failed && w != c.w {
                    all.push((format!("{} FAILS LATE", kind(request)), Config { w: w.clone(), p: Pend::Idle(Input::Answer(Answer::Failed)), ..c.clone() }));
                }
                let p = match outcome { Outcome::Answered(a) => Pend::Idle(Input::Answer(a)), Outcome::More(r) => Pend::Busy(r) };
                all.push((format!("{}{}", kind(request), if failed { " FAILS" } else { "" }), Config { w, p, ..c.clone() }));
            }
            all
        }
    }
}

pub fn next<H: Memory>(v: &Version, c: &Config<H>, b: &Bound) -> Vec<(String, Config<H>)> { moves(v, c, b, &model::power(&c.w)) }

fn moves<H: Memory>(v: &Version, c: &Config<H>, b: &Bound, left: &[Dir]) -> Vec<(String, Config<H>)> {
    let mut all = quiet(v, c, b);
    if c.p.off() && c.commands < b.commands {
        for value in [b"bb", b"cc"] {
            let mut n = Config { s: State::default(), p: Pend::Idle(Input::Start(value.to_vec())), commands: c.commands + 1, ..c.clone() };
            n.h.started(&c.w, &Some(value.to_vec()));
            all.push((format!("start publish {}", String::from_utf8_lossy(value)), n));
        }
    }
    if b.others {
        all.extend(model::others(&c.w).into_iter().map(|w| ("another program".into(), Config { w, ..c.clone() })));
    }
    if c.crashes < b.crashes {
        let dead = |w: Dir| Config { s: State::default(), w, p: Pend::Off(None), crashes: c.crashes + 1, ..c.clone() };
        if b.kill && !c.p.off() { all.push(("KILL".into(), dead(c.w.clone()))); }
        if b.power { all.extend(left.iter().map(|w| ("POWER LOSS".into(), dead(w.clone())))); }
    }
    all
}

pub type Trace = Vec<(String, Value, Value)>;
pub struct Explored<H> {
    pub nodes: Vec<(Rc<Config<H>>, usize, String)>,
    /// For each claim, the first configuration that breaks it.
    pub broken: Vec<Option<usize>>,
}
impl<H: Memory> Explored<H> {
    pub fn trace(&self, mut at: usize) -> Trace {
        let mut trace = vec![];
        while at != usize::MAX {
            let (c, from, how) = &self.nodes[at];
            trace.push((how.clone(), c.seen(), c.durable()));
            at = *from;
        }
        trace.reverse();
        trace
    }
}

/// Every reachable configuration once, breadth first. `stop` ends the search when every claim is broken.
pub fn explore<H: Memory>(v: &Version, from: Vec<Dir>, claims: &[Claim<H>], b: &Bound, stop: bool) -> Explored<H> {
    let mut all = Explored { nodes: vec![], broken: vec![None; claims.len()] };
    let mut seen: HashSet<Rc<Config<H>>> = HashSet::new();
    for c in from.into_iter().map(|w| Rc::new(Config::start(w))) {
        seen.insert(c.clone());
        all.nodes.push((c, usize::MAX, "begin".into()));
    }
    // What a power loss leaves of a world, and the contents of `dst` in it.
    let mut losses: HashMap<Dir, Rc<(Vec<Dir>, BTreeSet<Value>)>> = HashMap::new();
    let mut at = 0;
    while at < all.nodes.len() {
        let c = all.nodes[at].0.clone();
        let left = losses.entry(c.w.clone()).or_insert_with(|| {
            let left = model::power(&c.w);
            let contents = left.iter().map(|w| w.durable.content(DST)).collect();
            Rc::new((left, contents))
        }).clone();
        for (claim, broken) in claims.iter().zip(&mut all.broken) {
            if broken.is_none() && !claim(&c, &left.1) { *broken = Some(at); }
        }
        if stop && !claims.is_empty() && all.broken.iter().all(Option::is_some) { break }
        for (how, n) in moves(v, &c, b, &left.0) {
            let n = Rc::new(n);
            if seen.insert(n.clone()) { all.nodes.push((n, at, how)); }
        }
        at += 1;
    }
    all
}

/// The old progress claim, from every reachable configuration with no process: how many worlds, the longest quiet run,
/// and whether each ends with the new value both seen and durable.
pub fn old_progress(v: &Version, b: &Bound) -> (usize, usize, bool) {
    let (mut worlds, mut longest, mut all_published) = (HashSet::new(), 0, true);
    for (c, ..) in explore::<Ghost>(v, settled_starts(), &[], b, false).nodes {
        if c.p.off() && worlds.insert(c.w.clone()) {
            for (_, start) in next(v, &Config { commands: 0, ..(*c).clone() }, &CALM) {
                let (mut at, mut steps) = (start, 0);
                while !at.p.off() { at = quiet(v, &at, &CALM).remove(0).1; steps += 1; }
                longest = longest.max(steps);
                all_published &= at.seen() == at.h.new.clone().unwrap() && at.durable() == at.seen();
            }
        }
    }
    (worlds.len(), longest, all_published)
}

/// P4: from every world that is left when no process runs, a command in a quiet world in which a request fails only
/// when it must ends with the status of success, which is what the caller sees, and then a power loss leaves the new
/// value and nothing else.
pub fn p4(v: &Version, reached: &Explored<History>) -> (usize, usize, Option<Dir>) {
    let (mut worlds, mut longest, mut missed) = (HashSet::new(), 0, None);
    for (c, ..) in &reached.nodes {
        if !c.p.off() || !worlds.insert(c.w.clone()) { continue }
        for (_, start) in next(v, &Config { commands: 0, ..(**c).clone() }, &CALM) {
            let (mut at, mut steps) = (start, 0);
            while !at.p.off() { at = quiet(v, &at, &CALM).remove(0).1; steps += 1; }
            longest = longest.max(steps);
            if missed.is_none() && !(at.p == Pend::Off(Some(true)) && at.w.after(DST) == [at.h.now.clone()].into()) { missed = Some(c.w.clone()); }
        }
    }
    (worlds.len(), longest, missed)
}

/// Rest: the longest quiet run from any reachable configuration, in the middle of a command too, with every failure.
/// `None` when some run does not end.
pub fn rest(v: &Version, reached: &Explored<History>, b: &Bound) -> Option<usize> {
    type Key = (State, Dir, Pend);
    fn longest(v: &Version, c: &Config<History>, b: &Bound, known: &mut HashMap<Key, usize>, depth: usize) -> Option<usize> {
        if depth > 1000 { return None }
        let key = (c.s.clone(), c.w.clone(), c.p.clone());
        if let Some(n) = known.get(&key) { return Some(*n) }
        let mut most = 0;
        for (_, n) in quiet(v, c, b) { most = most.max(1 + longest(v, &n, b, known, depth + 1)?); }
        known.insert(key, most);
        Some(most)
    }
    let mut known = HashMap::new();
    reached.nodes.iter().try_fold(0, |most, (c, ..)| Some(most.max(longest(v, c, b, &mut known, 0)?)))
}

/// Was the required shape reached? For the first and the second command, the kinds of point at which a crash cut it, out
/// of all kinds of point there are; whether a third command then ran to its end; and how many runs stop in the middle.
pub struct Shape { pub points: usize, pub cut: [usize; 2], pub third_ended: bool, pub stuck: usize }
pub fn shape(v: &Version, reached: &Explored<History>, b: &Bound) -> Shape {
    let point = |c: &Config<History>| match &c.p {
        Pend::Off(_) => None,
        Pend::Idle(i) => Some((c.s.at, c.s.leftover == Default::default(), format!("{:?}", std::mem::discriminant(i)), "")),
        Pend::Busy(r) => Some((c.s.at, c.s.leftover == Default::default(), String::new(), kind(r))),
    };
    let (mut points, mut cut, mut third_ended, mut stuck) = (HashSet::new(), [HashSet::new(), HashSet::new()], false, 0);
    for (c, from, how) in &reached.nodes {
        if let Some(at) = point(c) { points.insert(at); }
        if !c.p.off() && quiet(v, c, b).is_empty() { stuck += 1; }
        third_ended |= c.commands == 3 && c.crashes == 2 && how.starts_with("exit");
        if *from == usize::MAX { continue }
        // Whatever first reached the configuration, a crash can cut every running one that has a crash left.
        for (n, cut) in cut.iter_mut().enumerate() {
            if usize::from(c.commands) == n + 1 && usize::from(c.crashes) == n && b.crashes as usize > n { cut.extend(point(c)); }
        }
    }
    Shape { points: points.len(), cut: cut.map(|c| c.len()), third_ended, stuck }
}

