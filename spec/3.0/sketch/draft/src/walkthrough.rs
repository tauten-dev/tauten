//! One change to this product, step by step. Every line is the result of a run, or names the stop that is there.
use sketch_draft::{kernel::*, policy::*};
use sketch_proposed::testing::{Memory, Sent, run};
use std::{fs, path::Path, process::Command};
use tauten::design::*;

const OLD: &str = "the old page\n";
const NEW: &str = "approved\n\nthe new page\n";
fn yes(b: bool) -> &'static str { if b { "yes" } else { "no" } }

fn decision() {
    println!("1. the decision, tried by hand on all four drafts");
    println!("   approved blocked  first attempt  accepted by the law   now    accepted   answers the law allows");
    for (approved, blocked) in [(false, false), (true, false), (false, true), (true, true)] {
        let d = Draft { approved, blocked };
        let law = |out: bool| goes_out_when_approved_and_not_blocked(&d, &out);
        let allowed: Vec<&str> = [true, false].into_iter().filter(|o| law(*o)).map(yes).collect();
        println!("   {:<8} {:<8} {:<14} {:<21} {:<6} {:<10} {}", yes(approved), yes(blocked), yes(first_attempt(&d)), yes(law(first_attempt(&d))), yes(may_publish(&d)), yes(law(may_publish(&d))), allowed.join(" "));
    }
    let cases = [approved(), waiting(), blocked_later()].map(|d| yes(may_publish(&d)));
    println!("   the three cases give: {}", cases.join(", "));
    println!("   a function that lets nothing out: the law {}, the weak law {}", if goes_out_when_approved_and_not_blocked(&approved(), &false) { "accepts it" } else { "refuses it" },
        if nothing_goes_out_unapproved(&approved(), &false) { "accepts it" } else { "refuses it" });
}

fn files(dir: &Path) -> String {
    let Ok(all) = fs::read_dir(dir.join("public")) else { return "no directory".into() };
    let mut all: Vec<String> = all.map(|e| { let e = e.unwrap(); format!("{} {:?}", e.file_name().display(), fs::read_to_string(e.path()).unwrap()) }).collect();
    all.sort();
    all.join(", ")
}
/// The built program, in a directory of its own.
fn program() {
    println!("2. the program, built and started");
    let built = std::env::current_exe().unwrap().parent().unwrap().to_path_buf();
    let site = built.join("sketch-draft-site");
    let _ = fs::remove_dir_all(&site);
    fs::create_dir_all(site.join("drafts")).unwrap();
    let go = |what: &str, file: &str, args: &[&str]| {
        fs::write(site.join("drafts/note"), file).unwrap();
        let o = Command::new(built.join("sketch-draft")).args(args).current_dir(&site).output().unwrap();
        let first = |b: &[u8]| String::from_utf8_lossy(b).lines().next().unwrap_or("-").to_owned();
        println!("   {what:<15} status {}  out: {:<38} err: {:<36} public: {}", o.status.code().unwrap(), first(&o.stdout), first(&o.stderr), files(&site));
    };
    go("help", NEW, &["--help"]);
    go("a bad argument", NEW, &["publish"]);
    go("first run", "approved\n\none\n", &["publish", "note"]);
    go("second run", "approved\n\ntwo\n", &["publish", "note"]);
    go("not approved", "\nthree\n", &["publish", "note"]);
    go("blocked", "approved\nblocked\n\nfour\n", &["publish", "note"]);
}

fn site() -> Memory { Memory::with(&[".", "./drafts", "./public"], &[("./drafts/note", NEW), ("./public/note", OLD)]) }
fn page(w: &Memory) -> &'static str {
    match w.files["./public/note"].as_slice() { b if b == OLD.as_bytes() => "old", b"the new page\n" => "new", _ => "BROKEN" }
}
fn name(s: &Sent) -> String {
    let text = match s { Sent::Asked(r) => format!("{r:?}"), Sent::Opened(r) => format!("{r:?}"), Sent::Published(r) => format!("publication {r:?}") };
    text.split([' ', '(', '{']).take(if text.starts_with("publication") { 2 } else { 1 }).collect::<Vec<_>>().join(" ")
}
fn crashes() {
    println!("3. the same kernel in memory, over an old page: killed, or refused, at each request");
    let mut whole = site();
    run::<Publisher>(&["publish", "note"], &mut whole);
    println!("   {:<28} {:<20} {:<22} {:<20}", "request", "killed: reader sees", "next run", "it fails: status, reader sees");
    for (n, sent) in whole.log.iter().enumerate() {
        let mut killed = Memory { killed_at: Some(n), ..site() };
        assert_eq!(run::<Publisher>(&["publish", "note"], &mut killed), None);
        let mut next = killed.again();
        let status = run::<Publisher>(&["publish", "note"], &mut next).unwrap();
        let mut fails = Memory { fails: Some((n, Error::Other)), ..site() };
        let failed = run::<Publisher>(&["publish", "note"], &mut fails).unwrap();
        println!("   {:<28} {:<20} {:<22} {:<20}", name(sent), page(&killed), format!("status {status}, {}", page(&next)), format!("{failed}, {}", page(&fails)));
    }
}

fn main() {
    decision();
    program();
    crashes();
    println!("4. the steps that nothing runs yet, by the stop that says what is missing");
    for (step, stop) in [("`cargo check` names a decision without a law", "D-01"), ("`find` proposes cases", "D-02"), ("`test` runs the law on the function", "D-03"),
        ("a power loss between any two requests", "D-04"), ("the runs of the model replayed on the built program", "D-05"),
        ("`merge` and `qualify`, the result and the manifest", "D-06"), ("the file that a killed run leaves is removed", "D-07")] {
        println!("   {step:<54} {stop}");
    }
}
