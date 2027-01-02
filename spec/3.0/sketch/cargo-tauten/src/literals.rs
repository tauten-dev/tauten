//! Each run again, as values of the Lean definitions: what was owed, the plan, every record, the errors, the two
//! manifests. Lean computes the obligations, the plan, the colour, the end and the count from them, and `#guard` fails
//! where it does not get what the skeleton got. So what turns the data of the program into the arguments of the definitions
//! is a part of what is checked, from the files of the tree to the result. It is a test on these runs, and no proof.
use crate::Ran;
use sketch_cargo_tauten::{files::base, ledger::{self, Failed, Failure}, manifest::*, policy::{Amount, Floor, Kind, Tier, default_min, floor}};
use sketch_facts::hash_of;
use std::collections::BTreeMap;
use std::fmt::Write as _;
use tauten::design::verdict::{ClaimId, Coverage, Evidence, Found, Job, Minimum, Purpose};

#[derive(Default)]
pub struct Literals { names: BTreeMap<String, usize>, manifests: Vec<String>, text: String, runs: usize, guards: usize }

fn list(all: impl IntoIterator<Item = String>) -> String { format!("[{}]", all.into_iter().collect::<Vec<_>>().join(", ")) }
impl Literals {
    /// The number that stands for a value, the same for equal ones. The definitions only compare them.
    fn n(&mut self, of: impl std::fmt::Debug) -> usize { let next = self.names.len() + 1; *self.names.entry(format!("{of:?}")).or_insert(next) }
    fn cover(&mut self, c: &Coverage) -> String {
        match c {
            Coverage::Sampled { n, generator, seed } => format!("(draws {} {n})", self.n(("stream", generator, seed))),
            Coverage::All => ".all".into(),
            other => panic!("no run of the trace has {other:?}"),
        }
    }
    fn names(&mut self, of: &std::collections::BTreeSet<String>) -> String { format!("(.of {})", list(of.iter().map(|a| self.n(("name", a)).to_string()))) }
    fn bases(of: &std::collections::BTreeSet<tauten::design::verdict::Base>) -> String { format!("(.of {})", list(of.iter().map(|b| base(*b).to_string()))) }
    fn witness(&mut self, text: &[u8]) -> usize { self.n(("witness", hash_of(&text))) }
    /// A claim is its name, which is also what its entries in the manifest are about.
    fn claim(&mut self, c: &ClaimId) -> usize { self.n(("subject", &c.name())) }
    fn evidence(&mut self, e: &Evidence) -> String {
        match e {
            Evidence::Refuted { witness } => format!("(.refuted {})", self.witness(witness)),
            Evidence::Held { cover, base: b, assumes } => format!("(.held {} {} {})", self.cover(cover), base(*b), self.names(assumes)),
        }
    }
    fn min(&mut self, m: &Minimum) -> String {
        match m {
            Minimum::Waived => ".waived".into(),
            Minimum::Structural => ".structural".into(),
            Minimum::Need { cover, bases, assumes } => format!("(.need {} {} {})", self.cover(cover), Self::bases(bases), self.names(assumes)),
        }
    }
    fn task(&mut self, j: &Job) -> String {
        let purpose = match j.purpose { Purpose::Show => ".evidence".into(), Purpose::FreshDraw => ".fresh".into(), Purpose::Replay(of) => format!(".replay {}", self.n(("witness", of))) };
        format!("⟨{}, {}, {}, {purpose}⟩", self.n(j.issuer), j.draw, self.n(("config", j.configuration)))
    }
    fn job(&mut self, j: &Job) -> String { format!("⟨{}, {}⟩", self.claim(&j.claim), self.task(j)) }
    fn found(&mut self, f: &Found) -> String { format!("⟨⟨{}, {}⟩, {}, {}⟩", self.job(&f.record.job), self.evidence(&f.record.evidence), self.n(("key", f.key)), f.run[0]) }
    fn kind(&mut self, k: &Kind) -> String {
        match k {
            Kind::Law(c) => format!("(.law {})", self.cover(c)),
            Kind::Decision(c) => format!("(.decision {})", self.cover(c)),
            Kind::Own(c) => format!("(.own {})", self.cover(c)),
            Kind::Case(c) => format!("(.case {})", self.cover(c)),
            Kind::EveryAnswer => ".everyAnswer".into(),
            Kind::Adequate(c) => format!("(.adequate {})", self.cover(c)),
        }
    }
    fn floor(f: &Floor) -> String {
        match f {
            Floor::Waived => ".waived".into(),
            Floor::Structural => ".structural".into(),
            Floor::Need { amount, bases } => format!("(.need {} {})", match amount { Amount::Draws(n) => format!("(.draws {})", n - 1), Amount::Bound(k) => format!("(.bound {k})"), Amount::All => ".all".into() }, Self::bases(bases)),
        }
    }
    fn promise(&mut self, e: &Entry) -> String {
        let Entry::Promise { meaning, domain, generator, min } = e else { panic!("{e:?} is no promise") };
        format!("⟨{}, {}, {}, {}, (0, 0, 0)⟩", self.n(meaning), self.n(domain), self.n(generator), self.min(min))
    }
    fn failed(&mut self, f: &Failed) -> String {
        let (w, Entry::Tasks(tasks)) = (&f.what, &f.what.tasks) else { panic!("no tasks") };
        let failure = match &w.failure {
            Failure::Refuted(x) => format!(".refuted {}", self.witness(x)),
            Failure::Unresolved(x) => format!(".unresolved {}", self.witness(x)),
            Failure::Unanswered(job) => format!(".unanswered {}", self.task(job)),
            Failure::Unmet => ".unmet".into(),
        };
        format!("⟨{}, ⟨{}, {}, {}, some {}, {failure}⟩⟩", f.run[0], self.claim(&w.claim), self.promise(&w.promise), self.names(tasks), self.n(("code", w.code)))
    }
    fn manifest(&mut self, m: &Manifest) -> String {
        let mut entries = vec![];
        for (k, e) in m {
            let kind = match k.about { About::Promise => "promise", About::Floor => "floor", About::Admits => "admits", About::Tasks => "tasks", About::Shown => "shown", About::Seconds => "seconds", About::Pin(_) => "pin", About::Rest => "rest", About::Relaxation => "relaxation" };
            let value = match e {
                Entry::Promise { .. } => format!(".promise {}", self.promise(e)),
                Entry::Floor(f) => format!(".floor {}", Self::floor(f)),
                Entry::Admits(b) => format!(".admits {}", Self::bases(b)),
                Entry::Tasks(t) => format!(".tasks {}", self.names(t)),
                Entry::Shown(all) => { let all: Vec<String> = all.iter().map(|e| self.evidence(e)).collect(); format!(".shown (.of {})", list(all)) }
                Entry::Seconds(n) => format!(".seconds {n}"),
                Entry::Fixed(h) => format!(".fixed {}", self.n(h)),
                Entry::Relaxation(h) => format!(".relaxation {}", self.n(h)),
            };
            entries.push(format!("  (⟨.{kind}, {}⟩, {value})", match k.about { About::Pin(pin) => self.n(("pin", pin)), _ => self.n(("subject", &k.subject)) }));
        }
        let text = format!("[\n{}]", entries.join(",\n"));
        let at = self.manifests.iter().position(|m| *m == text).unwrap_or_else(|| { self.manifests.push(text); self.manifests.len() - 1 });
        format!("man{at}")
    }
    fn guard(&mut self, what: &str) { self.guards += 1; writeln!(self.text, "#guard {what}").unwrap(); }

    /// A run that came to a plan. Its records are those that it judged.
    pub fn run(&mut self, title: &str, ran: &Ran) {
        let w = &ran.work;
        let (Some(plan), t) = (&w.plan, w.tier.letter()) else { return };
        self.runs += 1;
        let at = self.runs;
        writeln!(self.text, "\n/-! {title} -/").unwrap();
        let claims: Vec<String> = w.claims.iter().map(|c| { let (id, kind, allows) = (self.claim(&c.id), self.kind(&c.kind), self.names(&c.allows)); format!("({id}, {kind}, {allows})") }).collect();
        writeln!(self.text, "def claims{at} : List (Claim × Kind × FSet) := [{}]", claims.join(",\n  ")).unwrap();
        let owed: Vec<String> = w.owed().iter().map(|o| format!("({}, {})", self.claim(&o.claim), self.min(&o.minimum))).collect();
        writeln!(self.text, "def owed{at} : List Ob := [{}]", owed.join(",\n  ")).unwrap();
        // The tasks that each tier up to this one adds, by the claim.
        let mut own = vec![];
        for c in w.claims.iter().filter(|c| matches!(c.minimum(w.tier), Minimum::Need { .. })) {
            let jobs: Vec<&Job> = plan.jobs.iter().map(|p| &p.job).filter(|j| j.claim == c.id).collect();
            for ((tier, _, _), job) in c.tasks(w.tier).iter().zip(jobs) { own.push(format!("(.{}, {}, {})", tier.letter(), self.claim(&c.id), self.task(job))); }
        }
        writeln!(self.text, "def own{at} : List (Tier × Claim × Task) := {}", list(own)).unwrap();
        let jobs: Vec<String> = plan.jobs.iter().map(|p| self.job(&p.job)).collect();
        let keys: Vec<String> = plan.jobs.iter().map(|p| format!("({}, {})", self.job(&p.job), self.n(("key", p.key)))).collect();
        let grants: Vec<String> = plan.jobs.iter().map(|p| format!("({}, ⟨{}, {}, {}⟩)", self.job(&p.job), self.cover(&p.grant.cover), base(p.grant.base), self.names(&p.grant.assumes))).collect();
        writeln!(self.text, "def run{at} : Run := runOf {} {} {}\n  [{}]\n  [{}]", plan.header.run.bytes()[0], plan.cache, list(jobs), keys.join(",\n   "), grants.join(",\n   ")).unwrap();
        let again: Vec<&Job> = plan.jobs.iter().map(|p| &p.job).filter(|j| matches!(j.purpose, Purpose::Replay(_))).collect();
        let again_text = list(again.iter().map(|j| self.job(j)));
        writeln!(self.text, "def again{at} : List Job := {again_text}").unwrap();
        let found: Vec<String> = w.found.iter().map(|(f, _)| self.found(f)).collect();
        writeln!(self.text, "def found{at} : List Found := [{}]", found.join(",\n  ")).unwrap();
        let errors = list(w.errors.iter().map(|e| self.n(("error", e)).to_string()));
        self.guard(&format!("claims{at}.map (fun c => (c.1, defaultMin c.2.1 c.2.2 .{t})) = owed{at}"));
        self.guard(&format!("planAt (ownOf own{at}) (fun t c => minOf claims{at} c t) (claims{at}.map (·.1)) again{at} .{t} = run{at}.plan"));
        self.guard(&format!("found{at}.all run{at}.valid"));
        let color = if w.reasons.is_empty() { ".green" } else { ".red" };
        // The verdict of the run's own tier, and with the earlier ones. They differ where a record of a later tier hides a gap.
        let own = if w.reasons.iter().all(|r| r.starts_with("at tier ")) { ".green" } else { ".red" };
        self.guard(&format!("run{at}.judge owed{at} found{at} {errors} = {own}"));
        let whole = format!("judgeAt (ownOf own{at}) (fun t c => minOf claims{at} c t) (claims{at}.map (·.1)) again{at} run{at} found{at} {errors} .{t}");
        self.guard(&format!("{whole} = {color}"));
        // What a caller loses on the way: of a green run each record is needed.
        if color == ".green" { self.guard(&format!("(List.range found{at}.length).all fun n => run{at}.judge owed{at} (found{at}.eraseIdx n) {errors} = .red")); }
        let status = ran.status;
        self.guard(&format!("status (finish {} ({whole})) = {status}", !w.late));
        let (Some(now), Some(compared)) = (&w.manifest, &w.compared) else { return };
        let (now, whole) = (self.manifest(now), w.tier == Tier::D);
        if w.tier.has_a_ledger() { self.ledger(at, ran, &now, &again); }
        let part = |m: String| if whole { m } else { format!("(policy {m})") };
        match (&w.base, compared) {
            (None, Comparison::NoBase(all)) => self.guard(&format!("counted [] {} = {}", part(now), all.len())),
            (Some(Ok(base)), Comparison::Counted(all)) => {
                let base = self.manifest(base);
                if whole { self.guard(&format!("Ledger.count book{at} (fun _ => none) {base} tree{at} = {}", all.len() + w.listed.len())); }
                let pins = |m: &str| format!("⟨{m}.filter (·.1.kind == .pin), 0⟩");
                self.guard(&format!("across {} {} (fun _ => some {now}) (fun _ => some {now}) {base} 0 = some (counted {base} {now})", pins(&base), pins(&now))); self.guard(&format!("counted {} {} = {}", part(base), part(now), all.len()));
            }
            _ => {}
        }
    }
    /// The ledger that the run was given, what it asks for again and lists, and what the run leaves.
    fn ledger(&mut self, at: usize, ran: &Ran, now: &str, again: &[&Job]) {
        let w = &ran.work;
        let facts = w.facts.as_ref().expect("a run with a plan has facts");
        let code: Vec<String> = w.claims.iter().map(|c| &c.id).chain(w.book.entries.iter().map(|r| &r.entry.what.claim)).filter_map(|id| Some((id, ledger::code(facts, id)?))).map(|(id, h)| format!("({}, {})", self.claim(id), self.n(("code", h)))).collect();
        let accepted: Vec<String> = w.book.entries.iter().map(|r| &r.entry).filter(|e| ledger::accepts(facts, &w.claims, &e.what).is_some()).filter_map(|e| match &e.what.failure { Failure::Refuted(x) => Some(format!("({}, {})", self.claim(&e.what.claim), self.witness(x))), _ => None }).collect();
        writeln!(self.text, "def tree{at} : Ledger.Tree := ⟨{now}, fun c => ({}.find? (·.1 == c)).map (·.2), fun c x => {}.contains (c, x)⟩", list(code).replace("[]", "([] : List (Nat × Nat))"), list(accepted).replace("[]", "([] : List (Nat × Nat))")).unwrap();
        let entries: Vec<String> = w.book.entries.iter().map(|r| self.failed(&r.entry)).collect();
        let mut acks = vec![];
        for a in &w.book.acks {
            let code: Vec<String> = a.code.iter().map(|(name, h)| format!("({}, {})", self.n(("subject", name)), self.n(("code", h)))).collect();
            let read: Vec<String> = a.list.iter().map(|e| self.failed(e)).collect();
            acks.push(format!("⟨fun c => ({}.find? (·.1 == c)).map (·.2), {}⟩", list(code).replace("[]", "([] : List (Nat × Nat))"), list(read)));
        }
        writeln!(self.text, "def book{at} : Ledger.Book := ⟨{}, {}⟩", list(entries), list(acks)).unwrap();
        let (runner, limits) = again.first().map_or((0, 0), |j| (self.n(j.issuer), self.n(("config", j.configuration))));
        self.guard(&format!("(book{at}.replays {runner} {limits} tree{at}).eraseDups = again{at}"));
        self.guard(&format!("((book{at}.listed (fun _ => none) tree{at}).map (·.what)).eraseDups.length = {}", w.listed.len()));
        let left: Vec<String> = w.failed.iter().map(|r| format!("(.{}, {}, {})", r.tier.letter(), self.min(&r.asked), self.failed(&r.entry))).collect();
        let lost = list(w.unresolved.iter().map(|(c, x)| format!("({}, {})", self.claim(c), self.witness(x)))).replace("[]", "([] : List (Nat × Nat))");
        self.guard(&format!("leaves (ownOf own{at}) (fun t c => minOf claims{at} c t) (claims{at}.map (·.1)) again{at} run{at} found{at} tree{at} (fun c x => !{lost}.contains (c, x)) .{} = {}", w.tier.letter(), list(left)));
    }
    /// The whole table of tiers, for draws that are numbers of a stream.
    fn table(&mut self) -> String {
        let stream = tauten::design::verdict::Hash256([0; 32]);
        let draws = Coverage::Sampled { n: 2, generator: stream, seed: 0 };
        let mut text = String::new();
        for kind in [Kind::Law(draws.clone()), Kind::Decision(draws.clone()), Kind::Own(draws.clone()), Kind::Case(Coverage::Sampled { n: 1, generator: stream, seed: 0 }), Kind::EveryAnswer, Kind::Adequate(draws)] {
            for tier in Tier::ALL {
                let (k, m) = (self.kind(&kind), self.min(&default_min(&kind, &["a".to_owned()].into(), tier)));
                let allows = self.names(&["a".to_owned()].into());
                self.guards += 2;
                writeln!(text, "#guard defaultMin {k} {allows} .{} = {m}", tier.letter()).unwrap();
                writeln!(text, "#guard floorOf 1 {k} .{} = {}", tier.letter(), Self::floor(&floor(&kind, tier))).unwrap();
            }
        }
        text
    }
    pub fn file(mut self) -> String {
        let table = self.table();
        let mut out = String::from("import Spec3\n/-! Written by `sketch-trace`, from runs of the skeleton. `check.sh` has Lean compute the results again. -/\nset_option maxRecDepth 4000\nopen Spec3 Spec3.Judge Spec3.Judge.Tiers\nopen Spec3.Ratchet (Man counted policy across)\nnamespace Trace\n\n");
        out += "/-- The first `n` draws of the sequence with this number. -/\ndef draws (stream n : Nat) : Judge.Cov := sampled (fun i => 1000 * stream + i) (n - 1)\n";
        out += "def runOf (nonce : Nat) (cache : Bool) (plan : Plan) (keys : List (Job × Nat)) (grants : List (Job × Grant)) : Run :=\n  ⟨nonce, cache, plan, fun j => ((keys.find? (·.1 == j)).map (·.2)).getD 0, fun j => ((grants.find? (·.1 == j)).map (·.2)).getD ⟨.of [0] (by simp), 0, .of []⟩⟩\n";
        out += "def ownOf (all : List (Tier × Claim × Task)) (t : Tier) (c : Claim) : List Task := (all.filter fun x => x.1 == t && x.2.1 == c).map (·.2.2)\n";
        out += "def minOf (all : List (Claim × Kind × FSet)) (c : Claim) (t : Tier) : Min := ((all.find? (·.1 == c)).map fun x => defaultMin x.2.1 x.2.2 t).getD .waived\n";
        out += "/-- What the run leaves for the ledger: at each tier up to its own, the minimum that was asked for and the entry. -/\ndef leaves (own : Tier → Claim → List Task) (m : Tier → Claim → Min) (claims : List Claim) (again : List Job) (run : Run) (found : List Found) (tree : Ledger.Tree) (fails : Ledger.Fails) (t : Tier) : List (Tier × Min × Ledger.Entry) :=\n  t.upTo.flatMap fun s => (Ledger.kept run.nonce tree fails (owedAt m claims s) (planAt own m claims again s) ((runAt own m claims again run s).admit found)).map fun e => (s, m s e.what.claim, e)\n";
        out += "def status : End → Nat\n  | .verdict .green => 0\n  | .verdict .red => 1\n  | .overBudget => 2\n\n";
        for (at, m) in self.manifests.iter().enumerate() { writeln!(out, "def man{at} : Man := {m}\n").unwrap(); }
        out += "/-! The table of tiers -/\n";
        out += &table;
        out += &self.text;
        writeln!(out, "\nend Trace\n#eval IO.println \"{} runs, {} equalities\"", self.runs, self.guards).unwrap();
        out
    }
}
