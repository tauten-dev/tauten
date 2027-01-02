//! The built program on a real directory, and the same kernel in memory. Each path asserts what a user can observe.
use sketch_draft::{kernel::*, policy::*};
use sketch_proposed::testing::{Memory, run};
use std::{fs, path::{Path, PathBuf}, process::Command};
use tauten::design::{publication::Step, *};

fn site(name: &str, draft: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(dir.join("drafts")).unwrap();
    fs::write(dir.join("drafts/note"), draft).unwrap();
    dir
}
fn draft(dir: &Path, args: &[&str]) -> (i32, String, String) {
    let o = Command::new(env!("CARGO_BIN_EXE_sketch-draft")).args(args).current_dir(dir).output().unwrap();
    (o.status.code().unwrap(), String::from_utf8(o.stdout).unwrap(), String::from_utf8(o.stderr).unwrap())
}
/// Every file below, with its content.
fn all(dir: &Path) -> Vec<(String, String)> {
    let mut found = vec![];
    for e in fs::read_dir(dir).unwrap() {
        let p = e.unwrap().path();
        if p.is_dir() { found.extend(all(&p)) } else { found.push((p.file_name().unwrap().to_str().unwrap().into(), fs::read_to_string(&p).unwrap())) }
    }
    found.sort();
    found
}

#[test]
fn help_says_how_and_changes_nothing() {
    let dir = site("help", "approved\n\nx");
    let before = all(&dir);
    assert_eq!(draft(&dir, &["--help"]), (0, HELP.into(), String::new()));
    assert_eq!(all(&dir), before);
}
#[test]
fn a_bad_argument_is_told_with_the_usage() {
    let dir = site("usage", "approved\n\nx");
    let before = all(&dir);
    for args in [&[][..], &["publish"], &["print", "note"], &["publish", "../note"], &["publish", "a/b"], &["--in", "publish", "note"], &["publish", "note", "--help"]] {
        let (status, out, err) = draft(&dir, args);
        assert_eq!((status, out.as_str(), err.ends_with(HELP)), (2, "", true), "{args:?}");
    }
    assert_eq!(all(&dir), before);
    assert!(!dir.join("public").exists());
}
#[test]
fn a_first_run_and_a_second() {
    let dir = site("twice", "approved\n\none\n");
    for page in ["one\n", "two\n"] {
        fs::write(dir.join("drafts/note"), format!("approved\n\n{page}")).unwrap();
        assert_eq!(draft(&dir, &["publish", "note"]), (0, "published\n".into(), String::new()));
        // The page, and no file beside it.
        assert_eq!(all(&dir.join("public")), [("note".into(), page.into())]);
    }
    // The same from elsewhere.
    let here = dir.join("drafts");
    assert_eq!(draft(&here, &["--in", "..", "publish", "note"]).0, 0);
}
#[test]
fn a_refused_draft_leaves_the_page_that_is_there() {
    let dir = site("refused", "approved\n\none\n");
    draft(&dir, &["publish", "note"]);
    let page = || fs::metadata(dir.join("public/note")).map(|m| (m.len(), m.modified().unwrap())).unwrap();
    let before = page();
    for (file, why) in [("approved\nblocked\n\ntwo\n", "the draft is blocked"), ("\ntwo\n", "the draft is not approved"), ("blocked\n\ntwo\n", "the draft is blocked")] {
        fs::write(dir.join("drafts/note"), file).unwrap();
        assert_eq!(draft(&dir, &["publish", "note"]), (1, String::new(), format!("not published: {why}\n")));
        assert_eq!((page(), all(&dir.join("public")).len()), (before, 1));
    }
    // Before there is any page, a refusal does not even make the directory.
    let dir = site("refused-first", "\none\n");
    assert_eq!((draft(&dir, &["publish", "note"]).0, dir.join("public").exists()), (1, false));
}
#[test]
fn a_draft_that_is_not_there_or_says_nothing() {
    let dir = site("none", "aproved\n\none\n");
    assert_eq!(draft(&dir, &["publish", "note"]), (2, String::new(), "the draft cannot be understood\n".into()));
    assert_eq!(draft(&dir, &["publish", "other"]), (2, String::new(), "there is no such draft\n".into()));
    assert_eq!(draft(&dir, &["--in", "nowhere", "publish", "note"]), (2, String::new(), "the directory cannot be opened\n".into()));
}

fn memory(file: &str) -> Memory { Memory::with(&[".", "./drafts"], &[("./drafts/note", file)]) }

#[test]
fn a_publication_is_four_requests_in_order() {
    let mut w = memory("approved\n\none\n");
    assert_eq!(run::<Publisher>(&["publish", "note"], &mut w), Some(0));
    let of = |p: &str| (SITE, RelPath::try_new(p).unwrap());
    let ((dir, page), (_, new), (_, public), (_, root)) = (of("public/note"), of("public/note.tauten-0"), of("public"), of("."));
    assert_eq!(w.published(), [
        &Step::MakeDir { dir, path: public.clone() }, &Step::SyncEntries { dir, path: root },
        &Step::WriteNew { dir, path: new.clone(), bytes: b"one\n".to_vec() }, &Step::SyncData { dir, path: new.clone() },
        &Step::Rename { dir, from: new, to: page }, &Step::SyncEntries { dir, path: public },
    ]);
}
/// Killed at any request, or any request failing: a reader sees the old page or the new one; success is said only of the
/// new one; and the next run gets through, past the file that the killed one left.
#[test]
fn killed_or_failing_at_any_request() {
    let site = || { let mut w = memory("approved\n\nnew\n"); w.dirs.insert("./public".into()); w.files.insert("./public/note".into(), b"old\n".to_vec()); w };
    let args = ["publish", "note"];
    let page = |w: &Memory| w.files["./public/note"].clone();
    let mut whole = site();
    run::<Publisher>(&args, &mut whole);
    assert_eq!(whole.log.len(), 10);
    for n in 0..whole.log.len() {
        let mut w = Memory { killed_at: Some(n), ..site() };
        assert_eq!(run::<Publisher>(&args, &mut w), None);
        assert!([&b"old\n"[..], b"new\n"].contains(&&page(&w)[..]), "killed at {n}");
        let mut next = w.again();
        assert_eq!((run::<Publisher>(&args, &mut next), page(&next)), (Some(0), b"new\n".to_vec()), "after a kill at {n}");

        let mut w = Memory { fails: Some((n, Error::Other)), ..site() };
        let status = run::<Publisher>(&args, &mut w).unwrap();
        assert!([&b"old\n"[..], b"new\n"].contains(&&page(&w)[..]), "failing at {n}");
        // Only the last request, which says so, can fail after the page is durable.
        assert_eq!(status == 0, n == 9, "failing at {n}");
    }
}
/// The claim at every configuration of every such run, and the control that it can fail.
#[test]
fn only_what_may_go_out_is_asked_for() {
    let inv = Invocation { args: vec!["publish".into(), "note".into()], ..Invocation::default() };
    for (approved, blocked) in [(false, false), (false, true), (true, false), (true, true)] {
        let file = format!("{}{}\npage\n", if approved { "approved\n" } else { "" }, if blocked { "blocked\n" } else { "" });
        for fails in (0..10).map(Some).chain([None]) {
            let mut w = Memory { fails: fails.map(|n| (n, Error::Other)), ..memory(&file) };
            let (mut passed, mut pages) = (0, 0);
            explore::follow::<Publisher, _, Asked>(&inv, &mut w, |c, h| {
                assert!(only_what_may_go_out(&c, h), "{file} {fails:?}");
                (passed, pages) = (passed + 1, h.pages.len());
            }).unwrap();
            if fails.is_none() { assert_eq!(pages, usize::from(may_publish(&Draft { approved, blocked }))); assert!(passed > 4); }
        }
    }
    let wrong = Asked { changes: 1, read: Some((waiting(), vec![])), pages: vec![] };
    let c = Config { state: &State::Off, world: &(), pending: explore::Pending::Off, queue: &[] };
    assert!(!only_what_may_go_out(&c, &wrong));
}

/// The decision against its law, over all four drafts, and the two controls.
#[test]
fn the_law_finds_the_first_attempt_and_fixes_the_answer() {
    let all: Vec<Draft> = [(false, false), (false, true), (true, false), (true, true)].map(|(approved, blocked)| Draft { approved, blocked }).into();
    let wrong = |f: fn(&Draft) -> bool| all.iter().copied().filter(|d| !goes_out_when_approved_and_not_blocked(d, &f(d))).collect::<Vec<_>>();
    assert_eq!(wrong(first_attempt), [blocked_later()]);
    assert_eq!(wrong(may_publish), []);
    assert_eq!([approved(), waiting(), blocked_later()].map(|d| may_publish(&d)), [true, false, false]);
    for d in &all {
        assert_eq!([true, false].map(|out| goes_out_when_approved_and_not_blocked(d, &out)).iter().filter(|a| **a).count(), 1);
        assert!(nothing_goes_out_unapproved(d, &false), "the weak law lets a function refuse everything");
    }
}
#[test]
fn what_a_file_says() {
    assert_eq!(parse(b"blocked\napproved\n\n\nx"), Some((blocked_later(), &b"\nx"[..])));
    for bad in [&b""[..], b"approved", b"approved\napproved\n\nx", b"Approved\n\nx"] { assert_eq!(parse(bad), None); }
}
