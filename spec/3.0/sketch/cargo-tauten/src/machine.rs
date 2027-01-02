//! The machine in Lean beside the one in `server.rs`: each field and each event of the two, and who supplies the value. What there is on
//! each side is read from its source. So one that is added, renamed or dropped on one side is red until a line here says what it is.
use std::collections::BTreeSet;
use std::fmt::Write as _;

/// What of the Lean text is compared, and what of `server.rs`. Of the machine these are its fields, and each function that changes it.
const LEAN: [&str; 9] = ["State", "Going", "Read", "Phase", "Event", "Sources", "World", "Reading", "Report"];
const RUST: [&str; 8] = ["State", "Going", "Read", "Phase", "Baseline", "Machine", "Reading", "Report"];

/// In Lean, in the skeleton, who supplies the value, and what is not the same.
type Line = (&'static str, &'static str, &'static str, &'static str);
const OWNER: &str = "the owner, who read the report that the server made";
const BASE: &str = "the tool of the base, from the files of the commit";
const LINES: &[Line] = &[
    ("State.runs", "State.runs", "the server", ""),
    ("State.reads", "State.reads", "the server, for each acknowledgement", ""),
    ("State.merged", "State.merged", "the server, at a merge", "the last one is the first of the list in Lean, and the last here"),
    ("State.tagged", "State.tagged", "the server, at a release", ""),
    ("-", "State.baseline", "the server, at a merge", "Lean computes it from `merged`; the skeleton stores it, for a later version has to read it"),
    ("-", "Baseline.run", "the server, at a merge", "the head of `merged` in Lean"),
    ("-", "Baseline.commit", "the server, at a merge", "the commit of that run in Lean"),
    ("-", "Baseline.manifest", "the tool of the base, in the run that was merged", "`State.man` in Lean"),
    ("Going.commit", "Going.commit", "who asks for the run", ""),
    ("Going.tier", "Going.tier", "who asks for the run", ""),
    ("Going.again", "Going.again", "the server, from its ledger", "the jobs in Lean; here the ledger as it was, and the jobs follow from it"),
    ("Going.found", "Going.found", "the server, from the engines that it heard", ""),
    ("Going.confirmed", "Going.confirmed", "the server, from the engines that it heard", "an old input that the ledger asked for, and that failed again, is on the list here; `Going.agreed` adds it in Lean"),
    ("Going.errors", "Going.errors", "the server, from the engines that it heard", "a commit that its tool cannot read is an error here too"),
    ("Going.phase", "Going.phase", "the server", ""),
    ("-", "Going.read", BASE, "Lean computes it each time; here it is kept with the run"),
    ("World.says", "Going.says", "the tool of the candidate", "of a commit in Lean, and of a run here, so with what was shown. It is compared, and nothing else"),
    ("Phase.running", "Phase.Running", "the server", ""),
    ("Phase.passed", "Phase.Passed", "the server", "here the status of the candidate's run has to be 0 too, which can only turn a run red"),
    ("Phase.failed", "Phase.Failed", "the server", ""),
    ("Phase.stopped", "Phase.Stopped", "the server, from its own clock", ""),
    ("Read.commit", "Read.commit", OWNER, ""),
    ("Read.looser", "Read.looser, Read.base", OWNER, "Lean has the baseline beside each key, and here there is one for the list"),
    ("Read.listed", "Read.listed", OWNER, ""),
    ("Report.looser", "Report.looser", "the server", "without the baseline here, for there is one"),
    ("Report.listed", "Report.listed", "the server, from its ledger", ""),
    ("Event.start", "Machine.start", "who asks for the run", "another reason for none here: a policy that the server cannot read"),
    ("Event.admit", "Machine.admit", "an engine that the server started", ""),
    ("Event.confirm", "Machine.confirm", "an engine that the server started", ""),
    ("Event.complete", "Machine.complete", "the server, when the last engine has ended", ""),
    ("Event.stop", "Machine.stop", "the server, from its own clock", ""),
    ("Event.merge", "Machine.merge", "who accepts the merge", ""),
    ("Event.release", "Machine.release", "who releases", ""),
    ("Event.acknowledge", "Machine.acknowledge", "the owner", "the same list read twice is stored twice here, and changes nothing"),
    ("-", "Machine.go", "the server", "one run as a whole: it starts the tool of the candidate, and gives the events from `admit` to `complete` or `stop`. In Lean other events can come between them"),
    ("-", "Machine.hear", "the server", "a part of `go`"),
    ("-", "Machine.end", "the server", "a part of `complete` and of `stop`"),
    ("-", "Machine.state", "the server", ""),
    ("Sources.tools", "Machine.tools", "the server, from its own list", ""),
    ("Sources.read", "Machine.commits", "the repository", "the files here, and in Lean what the tool of the base reads in them"),
    ("Sources.comparable", "-", "the tool of the base", "not a value here: an entry of the stored manifest that `files::entries_by_name` cannot read"),
    ("Reading.stated", "Reading.claims", BASE, ""),
    ("Reading.rest", "Reading.manifest", BASE, "the whole manifest here, with what was shown"),
    ("Reading.code", "Reading.facts", BASE, ""),
    ("Reading.accepts", "Reading.facts", BASE, "the types of the product say it"),
    ("Reading.early", "-", BASE, "a function of the policy here, `policy::floor`"),
    ("Reading.asks", "-", BASE, "a part of the plan here"),
    ("Reading.key", "-", BASE, "a part of the plan here"),
    ("Reading.grant", "-", BASE, "a part of the plan here"),
    ("Reading.runner", "-", BASE, "a part of what an engine is asked here, `Engines::ask`"),
    ("Reading.limits", "-", BASE, "a part of what an engine is asked here, `Engines::ask`"),
    ("Reading.fails", "-", "an engine that the server started", "not a value here: the input is run again, and `confirm` has the answer"),
    ("Reading.old", "-", "the server, with the tool of the base", "**not in the skeleton**: it does not run an old input under the statement of its entry, so it lists the entry"),
    ("-", "Reading.rows", "the server, from the records", "`Going.rows` in Lean"),
    ("-", "Reading.green", "the server, from the records", "`Going.outcome` in Lean"),
];

fn fields(of: &syn::Fields, name: &str) -> Vec<String> { of.iter().filter_map(|f| f.ident.as_ref()).map(|i| format!("{name}.{i}")).collect() }
/// The fields, variants and changing functions of `server.rs`.
fn rust(text: &str) -> BTreeSet<String> {
    let listed = |name: &syn::Ident| RUST.contains(&name.to_string().as_str());
    syn::parse_file(text).expect("the server is Rust").items.iter().flat_map(|item| match item {
        syn::Item::Struct(s) if listed(&s.ident) => fields(&s.fields, &s.ident.to_string()),
        syn::Item::Enum(e) if listed(&e.ident) => e.variants.iter().map(|v| format!("{}.{}", e.ident, v.ident)).collect(),
        syn::Item::Impl(i) if i.trait_.is_none() && matches!(&*i.self_ty, syn::Type::Path(p) if p.path.is_ident("Machine")) => i.items.iter().filter_map(|f| match f {
            syn::ImplItem::Fn(f) if f.sig.receiver().is_some_and(|r| r.mutability.is_some()) => Some(format!("Machine.{}", f.sig.ident)),
            _ => None,
        }).collect(),
        _ => vec![],
    }).collect()
}
/// The fields and the constructors in the recorded text of a definition: one on a line of its own, or all after a `where`.
fn lean(name: &str, text: &str) -> Vec<String> {
    let word = |s: &str| s.chars().take_while(|c| c.is_alphanumeric() || *c == '_').collect::<String>();
    let of = |s: String| format!("{name}.{s}");
    let Some((_, body)) = text.split_once("where") else { return vec![] };
    if text.contains("inductive ") { return body.split('|').skip(1).map(|c| of(word(c.trim_start()))).collect(); }
    body.lines().filter(|l| l.starts_with("  ") && !l.starts_with("   ")).map(str::trim).filter(|l| !l.starts_with("/--") && l.strip_prefix(&word(l)).is_some_and(|after| !word(l).is_empty() && after.starts_with(" :"))).map(|l| of(word(l))).collect()
}
/// What the two sources have and no line says, what a line says and no source has, and what of Lean is said twice.
fn apart(lines: &[Line], lean: &BTreeSet<String>, rust: &BTreeSet<String>) -> Vec<String> {
    let cells = |of: fn(&Line) -> &'static str| lines.iter().flat_map(move |l| of(l).split(", ")).filter(|c| *c != "-").map(str::to_owned).collect::<Vec<_>>();
    let (left, right) = (cells(|l| l.0), cells(|l| l.1));
    let twice = left.iter().filter(|c| left.iter().filter(|d| d == c).count() > 1).cloned();
    let (left, right): (BTreeSet<String>, BTreeSet<String>) = (left.iter().cloned().collect(), right.into_iter().collect());
    left.symmetric_difference(lean).map(|c| format!("{c} in Lean")).chain(right.symmetric_difference(rust).map(|c| format!("{c} in the skeleton"))).chain(twice.map(|c| format!("{c} twice"))).collect()
}

/// The table, the lines for the controls, and whether all is as it has to be.
pub fn table() -> (String, String, bool) {
    let spec = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).ancestors().nth(2).unwrap();
    let server = std::fs::read_to_string(spec.join("sketch/cargo-tauten/src/server.rs")).unwrap();
    let stated: Vec<serde_json::Value> = std::fs::read_to_string(spec.join("lean/statements/P07Server.jsonl")).unwrap().lines().map(|l| serde_json::from_str(l).unwrap()).collect();
    let in_lean = |change: &dyn Fn(&str, &str) -> String| LEAN.iter().flat_map(|name| {
        let text = stated.iter().find(|d| d["name"] == format!("Server.{name}")).unwrap_or_else(|| panic!("Lean states no Server.{name}"))["text"].as_str().unwrap();
        lean(name, &change(name, text))
    }).collect::<BTreeSet<String>>();
    let (left, right) = (in_lean(&|_, text| text.to_owned()), rust(&server));
    let open = apart(LINES, &left, &right);
    // One more on each side, and each is seen.
    let after = |on: &'static str, from: &'static str, to: &'static str| in_lean(&move |name, text| { if name == on { assert!(text.contains(from)); text.replacen(from, to, 1) } else { text.to_owned() } });
    let edited = |from: &str, to: &str| { assert!(server.contains(from), "{from}"); rust(&server.replacen(from, to, 1)) };
    let planted = [
        ("a field of the state in Lean", apart(LINES, &after("State", "  reads :", "  lines : List Nat := []\n  reads :"), &right)),
        ("an event in Lean", apart(LINES, &after("Event", "  | stop ", "  | retire (run : Nat)\n  | stop "), &right)),
        ("a field of the state in the skeleton", apart(LINES, &left, &edited("pub struct State {", "pub struct State {\n    pub lines: Vec<usize>,"))),
        ("an act of the skeleton", apart(LINES, &left, &edited("    fn stop(&mut self", "    fn retire(&mut self) {}\n    fn stop(&mut self"))),
    ];
    let none = |all: &[String]| if all.is_empty() { "nothing".to_owned() } else { all.join(", ") };
    let mut text = format!("\nthe machine in Lean and the one of the skeleton, in {} lines:\n  on one side and in no line, or the other way: {}\n", LINES.len(), none(&open));
    for (what, seen) in &planted { writeln!(text, "  {what} is added: {}", none(seen)).unwrap(); }
    let mut table = String::from("# The machine of Lean beside that of the skeleton: each field and event. Written by `sketch-trace`; `check.sh` compares it, and is red when one side has more.\n# in Lean\tin the skeleton\twhere\tthe value comes from\twhat is not the same\n");
    for (lean, rust, from, note) in LINES {
        let side = match (*lean, *rust) { ("-", _) => "the skeleton", (_, "-") => "Lean", _ => "both" };
        writeln!(table, "{lean}\t{rust}\t{side}\t{from}\t{}", if note.is_empty() { "-" } else { note }).unwrap();
    }
    (table, text, open.is_empty() && planted.iter().all(|(_, seen)| seen.len() == 1))
}
