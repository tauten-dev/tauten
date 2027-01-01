//! The composition of `docs/wiki/3.0/3.0-00-Model.md:83-92` and a breadth-first explorer over the required shape
//! "command, crash, any command, crash, any command" (w05:115): at most 3 commands and 2 crashes, a crash between any
//! two transitions.
//!
//! `old` is not in the page's configuration `(s, w, p, q)`, so the page's claim cannot be written over `Config`. The
//! explorer carries it beside the configuration, in [`Ghost`].

use crate::kernel::{Publisher, State, name};
use crate::model::{Dir, ModelDir};
use std::collections::{BTreeSet, HashMap, VecDeque};
use std::rc::Rc;
use tauten::cap::{self, fs, publish::Publish};
use tauten::named_only::{Bytes, NonEmpty};
use tauten::{Action, Capability, Input, Kernel, Slot};

pub type Value = Option<Vec<u8>>;

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Pend { Off, Idle(Waiting), Busy(fs::Request) }
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Waiting { Start(Publish), Answer(fs::Answer) }

/// What the claims need and the configuration lacks.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Ghost {
    /// What a reader saw as `dst`, and what was durable as `dst`, when the last command started; and its new value.
    pub saw: Value, pub held: Value, pub new: Option<Value>,
    /// Every value asked for so far, and the first.
    pub ever: BTreeSet<Value>,
    /// The last acknowledged value and every value asked for since.
    pub allowed: BTreeSet<Value>,
}
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Config { pub s: State, pub w: Dir, pub p: Pend, pub g: Ghost, pub commands: u8, pub crashes: u8 }

impl Config {
    pub fn seen(&self) -> Value { self.w.seen().content(&name("dst")) }
    pub fn durable(&self) -> Value { self.w.durable.content(&name("dst")) }
}

pub type Claim = fn(&Config) -> bool;
fn both(c: &Config, ok: impl Fn(&Value) -> bool) -> bool { ok(&c.seen()) && ok(&c.durable()) }
/// w05:206 with "old" read as what a reader saw when the command started.
pub fn old_or_new_seen(c: &Config) -> bool { c.g.new.as_ref().is_none_or(|new| both(c, |v| *v == c.g.saw || v == new)) }
/// The same with "old" read as what was durable then.
pub fn old_or_new_durable(c: &Config) -> bool { c.g.new.as_ref().is_none_or(|new| both(c, |v| *v == c.g.held || v == new)) }
/// Never a mixture: some value that was asked for, whole.
pub fn whole(c: &Config) -> bool { both(c, |v| c.g.ever.contains(v)) }
/// With history: the last acknowledged value, or one asked for since.
pub fn acknowledged_or_later(c: &Config) -> bool { both(c, |v| c.g.allowed.contains(v)) }

pub const CLAIMS: [(&str, Claim); 4] = [("old (as seen) or new", old_or_new_seen), ("old (as durable) or new", old_or_new_durable),
    ("whole", whole), ("acknowledged or later", acknowledged_or_later)];

#[derive(Clone, Copy)]
pub struct Bound { pub commands: u8, pub crashes: u8, pub kill: bool, pub power: bool, pub failures: bool, pub others: bool }
pub const REQUIRED: Bound = Bound { commands: 3, crashes: 2, kill: true, power: true, failures: true, others: false };

/// `dst` holds A, or is absent; `tmp` is absent, or is left over with other content. Everything durable.
pub fn starts() -> Vec<Config> {
    let dir = |files: &[(&str, &[u8])]| {
        let mut w = Dir::default();
        for (i, (n, b)) in files.iter().enumerate() {
            w.durable.entries.insert(name(n), i as u8);
            w.durable.data.insert(i as u8, b.to_vec());
        }
        w
    };
    [dir(&[("dst", b"aa")]), dir(&[]), dir(&[("dst", b"aa"), ("tmp", b"xxx")]), dir(&[("tmp", b"xxx")])].into_iter().map(|w| {
        let v = w.seen().content(&name("dst"));
        let g = Ghost { saw: v.clone(), held: v.clone(), new: None, ever: [v.clone()].into(), allowed: [v].into() };
        Config { s: State::default(), w, p: Pend::Off, g, commands: 0, crashes: 0 }
    }).collect()
}

pub fn next<const V: u8>(c: &Config, b: &Bound) -> Vec<(String, Config)> {
    let mut all = vec![];
    match &c.p {
        Pend::Off if c.commands < b.commands => for value in [b"bb", b"cc"] {
            let publish = Publish { dir: Slot::Store, name: name("dst"), bytes: Bytes(value.to_vec()) };
            let mut n = c.clone();
            let new: Value = Some(value.to_vec());
            n.g = Ghost { saw: c.seen(), held: c.durable(), new: Some(new.clone()), ever: c.g.ever.clone(), allowed: c.g.allowed.clone() };
            n.g.ever.insert(new.clone());
            n.g.allowed.insert(new);
            n.s = Publisher::<V>::init();
            n.p = Pend::Idle(Waiting::Start(publish));
            n.commands += 1;
            all.push((format!("start publish {}", String::from_utf8_lossy(value)), n));
        },
        Pend::Off => {}
        Pend::Idle(waiting) => {
            let input = match waiting { Waiting::Start(p) => Input::Start(p.clone()), Waiting::Answer(a) => Input::Answer(cap::Answer::Fs(a.clone())) };
            let (s, action) = Publisher::<V>::step(&c.s, input);
            let mut n = Config { s, ..c.clone() };
            n.p = match action {
                Action::Do(cap::Request::Fs(r)) => Pend::Busy(r),
                Action::Do(cap::Request::Publish(_)) | Action::Wait => unreachable!("this kernel does neither"),
                Action::Exit(_) => {
                    if n.s.ended == Some(true) { n.g.allowed = [n.g.new.clone().unwrap()].into(); }
                    Pend::Off
                }
            };
            all.push((if n.p == Pend::Off { format!("exit {}", if n.s.ended == Some(true) { "0" } else { "1" }) } else { "kernel".into() }, n));
        }
        Pend::Busy(request) => {
            let NonEmpty(first, rest) = ModelDir::sem(&c.w, request);
            for (w, answer) in std::iter::once(first).chain(rest) {
                let failed = matches!(answer, fs::Answer::Failed(_));
                if failed && !b.failures { continue }
                let what = match request { fs::Request::Write { .. } => "write tmp", fs::Request::SyncData { .. } => "sync data",
                    fs::Request::Rename { .. } => "rename over dst", fs::Request::SyncEntries { .. } => "sync entries", _ => "other" };
                all.push((format!("{what}{}", if failed { " FAILS" } else { "" }), Config { w, p: Pend::Idle(Waiting::Answer(answer)), ..c.clone() }));
            }
        }
    }
    if b.others {
        all.extend(ModelDir::others(&c.w).into_iter().map(|w| ("another program".into(), Config { w, ..c.clone() })));
    }
    if c.crashes < b.crashes {
        let dead = |w: Dir| Config { s: State::default(), w, p: Pend::Off, crashes: c.crashes + 1, ..c.clone() };
        if b.kill && c.p != Pend::Off { all.push(("KILL".into(), dead(c.w.clone()))); }
        if b.power {
            let NonEmpty(first, rest) = ModelDir::power(&c.w);
            all.extend(std::iter::once(first).chain(rest).map(|w| ("POWER LOSS".into(), dead(w))));
        }
    }
    all
}

pub struct Found { pub states: usize, pub broken: Option<Vec<(String, Value, Value)>> }

pub fn explore<const V: u8>(claim: Claim, b: &Bound) -> Found { explore_from::<V>(starts(), claim, b) }

/// w05:38 makes every directory of the right shape a start, so also one in which another program's rename is pending.
pub fn start_with_a_pending_rename() -> Vec<Config> {
    starts().into_iter().skip(2).take(1).map(|mut c| {
        c.w.pending.push(crate::model::Change::Rename(name("tmp"), name("dst")));
        let (saw, held) = (c.seen(), c.durable());
        c.g = Ghost { ever: [saw.clone(), held.clone()].into(), allowed: [saw.clone(), held.clone()].into(), saw, held, new: None };
        c
    }).collect()
}

pub fn explore_from<const V: u8>(from: Vec<Config>, claim: Claim, b: &Bound) -> Found {
    // Each state once; its index, the index it came from, and the move.
    let mut nodes: Vec<(Rc<Config>, usize, String)> = vec![];
    let mut seen: HashMap<Rc<Config>, ()> = HashMap::new();
    let mut queue = VecDeque::new();
    for c in from {
        let c = Rc::new(c);
        seen.insert(c.clone(), ());
        queue.push_back(nodes.len());
        nodes.push((c, usize::MAX, "begin".into()));
    }
    while let Some(i) = queue.pop_front() {
        let c = nodes[i].0.clone();
        if !claim(&c) {
            let (mut trace, mut at) = (vec![], i);
            while at != usize::MAX {
                let (c, from, how) = &nodes[at];
                trace.push((how.clone(), c.seen(), c.durable()));
                at = *from;
            }
            trace.reverse();
            return Found { states: nodes.len(), broken: Some(trace) };
        }
        for (how, n) in next::<V>(&c, b) {
            let n = Rc::new(n);
            if seen.insert(n.clone(), ()).is_none() {
                queue.push_back(nodes.len());
                nodes.push((n, i, how));
            }
        }
    }
    Found { states: nodes.len(), broken: None }
}

/// Quiet progress (w05:129) from every reachable configuration with no process: the longest quiet run, and whether
/// each ends with the new value both seen and durable.
pub fn quiet<const V: u8>(b: &Bound) -> (usize, usize, bool) {
    let calm = Bound { commands: u8::MAX, crashes: 0, kill: false, power: false, failures: false, others: false };
    let (mut seen, mut queue) = (BTreeSet::new(), VecDeque::from(starts()));
    let mut visited: std::collections::HashSet<Config> = queue.iter().cloned().collect();
    let (mut longest, mut all_published) = (0, true);
    while let Some(c) = queue.pop_front() {
        if c.p == Pend::Off && seen.insert(c.w.clone()) {
            for (_, start) in next::<V>(&Config { crashes: 0, ..c.clone() }, &calm) {
                let (mut at, mut steps) = (start, 0);
                while at.p != Pend::Off { at = next::<V>(&at, &calm).remove(0).1; steps += 1; }
                longest = longest.max(steps);
                all_published &= at.seen() == at.g.new.clone().unwrap() && at.durable() == at.seen();
            }
        }
        for (_, n) in next::<V>(&c, b) { if visited.insert(n.clone()) { queue.push_back(n); } }
    }
    (seen.len(), longest, all_published)
}
