//! Each fault is planted in a copy of a tree that is green, and must be found. Green first, so that the red is the fault's.
use std::fs;
use std::path::{Path, PathBuf};

fn copy(from: &Path, to: &Path) {
    fs::create_dir_all(to).unwrap();
    for e in fs::read_dir(from).unwrap() {
        let e = e.unwrap();
        // Builds are large and no check reads them.
        if ["target", ".lake"].iter().any(|n| e.file_name() == *n) {
            continue;
        }
        let to = to.join(e.file_name());
        if e.file_type().unwrap().is_dir() {
            copy(&e.path(), &to);
        } else {
            fs::copy(e.path(), to).unwrap();
        }
    }
}

struct Tree(PathBuf);

impl Tree {
    /// A copy of the small tree, for one test.
    fn fixture(name: &str) -> Tree {
        let tree = Tree(Path::new(env!("CARGO_TARGET_TMPDIR")).join(name));
        let _ = fs::remove_dir_all(&tree.0);
        copy(&Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixture"), &tree.0);
        assert_eq!(tree.errors(), [""; 0], "the fixture is green before the fault");
        tree
    }

    /// A copy of the real tables and pages, filled, for one test.
    fn real(name: &str) -> Tree {
        let tree = Tree(Path::new(env!("CARGO_TARGET_TMPDIR")).join(name));
        let _ = fs::remove_dir_all(&tree.0);
        let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../..");
        for dir in ["docs/wiki/3.0", "docs/architecture", "spec/3.0"] {
            copy(&repo.join(dir), &tree.0.join(dir));
        }
        assert_eq!(tree.errors(), [""; 0], "the repository is green before the fault");
        tree
    }

    fn edit(&self, file: &str, from: &str, to: &str) {
        let path = self.0.join(file);
        let text = fs::read_to_string(&path).unwrap();
        assert!(text.contains(from), "{file} has `{from}`");
        fs::write(path, text.replacen(from, to, 1)).unwrap();
    }

    fn append(&self, text: &str) {
        let path = self.0.join(PAGE);
        fs::write(&path, fs::read_to_string(&path).unwrap() + text).unwrap();
    }

    fn errors(&self) -> Vec<String> { spec_pages::run(&self.0, false).errors }

    /// Red, for this reason.
    fn red(&self, reason: &str) {
        let errors = self.errors();
        assert!(errors.iter().any(|e| e.contains(reason)), "no `{reason}` in {errors:#?}");
    }

    /// The same after the author ran the generator: writing does not hide the fault.
    fn red_after_write(&self, reason: &str) {
        spec_pages::run(&self.0, true);
        self.red(reason);
    }
}

const PAGE: &str = "docs/wiki/3.0/3.0-01-Lamp.md";
const STATUS: &str = "spec/3.0/status/P01.tsv";
const REGRESS: &str = "spec/3.0/regress/P01.tsv";
const WITNESS: &str = "spec/3.0/witness/P01.tsv";
const LEAN: &str = "spec/3.0/lean/statements/P01Lamp.jsonl";
const ATTACKS: &str = "spec/3.0/attacks/attacks.d/e4.tsv";

#[test]
fn the_true_fixture_is_green_and_complete() {
    let t = Tree::fixture("green");
    let report = spec_pages::run(&t.0, false);
    assert!(report.owed.is_empty(), "{:?}", report.owed);
    assert!(report.no_case.is_empty(), "{:?}", report.no_case);
    assert_eq!(report.not_converted, ["docs/wiki/3.0/3.0-09-Trust.md"], "listed, and not passed in silence");
}

#[test]
fn theorem_of_a_row_that_is_not_proved() {
    for (n, words) in [
        "\nTheorem L2 says so.\n",
        "\n## Lemma L4\n",
        "\nL4 is proved.\n",
        "\n- It follows from `L2`, a **theorem**.\n",
        "\n| a | b |\n|---|---|\n| L4 | theorem |\n",
        "\nTheorems L1 to L4 hold.\n",
        "\nL4 is argued.\n",
    ].iter().enumerate() {
        let t = Tree::fixture(&format!("theorem{n}"));
        t.append(words);
        t.red("and its row says");
    }
}

#[test]
fn a_sentence_that_says_every_and_names_no_row() {
    for (n, words) in [
        "\nEvery lamp is on.\n",
        "\n- A lamp never fails.\n",
        "\n## No lamp fails\n",
        "\n| a | b |\n|---|---|\n| lamp | always on |\n",
        "\nA lamp is on. Only a lamp is<!-- on L1 -->. All lamps are.\n",
    ].iter().enumerate() {
        let t = Tree::fixture(&format!("every{n}"));
        t.append(words);
        t.red_after_write("no tag says what it rests on");
    }
}

#[test]
fn a_sentence_that_says_more_than_its_row() {
    for (n, (words, reason)) in [
        ("\nEvery lamp lasts<!-- on L4 -->.\n", "rests on L4, its row says open"),
        ("\nEvery lamp lasts<!-- on L1, L4 -->.\n", "rests on L4, its row says open"),
        ("\nEvery \"open\" lamp lasts<!-- on L4 -->.\n", "rests on L4, its row says open"),
        ("\nEvery lamp has current<!-- on T1 -->.\n", "rests on T1, its row says assumed"),
        ("\nEvery lamp is on<!-- on L3 -->.\n", "rests on L3, and its row says refuted"),
        ("\nEvery lamp is on<!-- on L9 -->.\n", "rests on L9, which has no row"),
        ("\nEvery lamp is on<!-- owed later -->.\n", "`owed` names an issue"),
        ("\nEvery lamp is on<!-- aside --><!-- on L1 -->.\n", "two tags"),
    ].iter().enumerate() {
        let t = Tree::fixture(&format!("rests{n}"));
        t.append(words);
        t.red_after_write(reason);
    }
}

#[test]
fn a_row_that_is_opened_again_takes_its_sentence_with_it() {
    let t = Tree::fixture("opened-again");
    t.edit(PAGE, "Theorem L1 says when it is on. ", "");
    t.edit(STATUS, "L1\tproved", "L1\topen");
    t.red_after_write("rests on L1, its row says open");
}

#[test]
fn a_theorem_without_a_label() {
    let t = Tree::fixture("nameless");
    t.append("\nA theorem says so.\n");
    t.red("names no statement");
}

#[test]
fn a_label_with_no_row() {
    let t = Tree::fixture("label");
    t.append("\n<!-- stmt L9 -->\n<!-- end -->\n");
    t.red_after_write("`L9` has no row");
    let t = Tree::fixture("label-in-words");
    t.append("\nTheorem L9 says so.\n");
    t.red("L9, which has no row");
}

#[test]
fn a_formula_outside_a_block() {
    for (n, words) in [
        "\nSo $x = y$.\n",
        "\n$$x = y$$\n",
        "\n```math\nx = y\n```\n",
        "\n```rust\nfn f() {}\n```\n",
        "\n    x = y\n",
        "\nSo x \u{2264} y.\n",
        "\nSo `x <= y`.\n",
        "\nx<sub>1</sub>\n",
    ].iter().enumerate() {
        let t = Tree::fixture(&format!("formula{n}"));
        t.append(words);
        let errors = t.errors();
        assert!(errors.iter().any(|e| e.contains("outside a block") || e.contains("HTML")), "{words}: {errors:?}");
    }
}

#[test]
fn a_block_edited_by_hand() {
    let t = Tree::fixture("by-hand");
    t.edit(PAGE, "5 < l.level", "0 < l.level");
    t.red("stale");
}

#[test]
fn a_lean_theorem_renamed() {
    let t = Tree::fixture("renamed");
    t.edit(LEAN, "\"name\": \"Lamp.bright\"", "\"name\": \"Lamp.brighter\"");
    t.red_after_write("no Lean declaration `Lamp.bright`");
}

#[test]
fn a_lean_theorem_that_keeps_its_name_and_states_true() {
    let t = Tree::fixture("emptied");
    t.edit(LEAN, "theorem Lamp.bright (l : Lamp) (h : 5 < l.level) : On l", "theorem Lamp.bright : True");
    t.edit(LEAN, "00000000000000b2", "00000000000000b3");
    t.red_after_write("not the one this row was written for");
    // Accepting it does not help either.
    spec_pages::formats::pin(&t.0, &["P01"]).unwrap();
    t.red_after_write("states `True`");
}

#[test]
fn a_definition_below_a_theorem_changed() {
    // Lean changes the hash and not the words of the statement.
    let t = Tree::fixture("below");
    t.edit(LEAN, "00000000000000b2", "00000000000000b4");
    t.red_after_write("not the one this row was written for");
    // Once read and accepted it is green again.
    spec_pages::formats::pin(&t.0, &["P01"]).unwrap();
    spec_pages::run(&t.0, true);
    assert_eq!(t.errors(), [""; 0]);
}

#[test]
fn a_proof_on_another_axiom() {
    let t = Tree::fixture("axiom");
    t.edit(LEAN, "\"axioms\": [], \"doc\": null, \"hash\": \"00000000000000b2\"", "\"axioms\": [\"sorryAx\"], \"doc\": null, \"hash\": \"00000000000000b2\"");
    t.red("rests on the axiom sorryAx");
}

#[test]
fn a_status_flipped() {
    let t = Tree::fixture("flipped");
    t.edit(STATUS, "L4\topen", "L4\tassumed");
    t.red("stale");
    t.red_after_write("assumed needs a row of the trusted base");
    let t = Tree::fixture("raised");
    t.edit(STATUS, "L2\targued", "L2\tproved");
    t.red_after_write("proved needs theorems");
    let t = Tree::fixture("lowered");
    t.edit(STATUS, "L1\tproved", "L1\topen");
    t.red_after_write("\"theorem\" of L1, and its row says open");
    let t = Tree::fixture("refuted");
    t.edit(STATUS, "L1\tproved", "L1\trefuted");
    t.red_after_write("is refuted: remove the statement");
}

#[test]
fn an_attack_that_breaks_and_no_row_says_so() {
    let t = Tree::fixture("breaks");
    t.edit(ATTACKS, "BREAKS\tcaught\tnew\t1\teffect:f\t{}\t{state}", "BREAKS\tBREAKS\tnew\t1\teffect:f\t{}\t{}");
    t.red("argued, and `e4-one` breaks it");
    t.red("no row of status/ that names it is refuted or open");
    let t = Tree::fixture("only-the-word");
    t.edit(ATTACKS, "{}\t{state}", "{}\t{}");
    t.red("another outcome, and the rules answer the same");
    let t = Tree::fixture("unlisted");
    fs::create_dir_all(t.0.join("spec/3.0/attacks/corpus/e4-three")).unwrap();
    t.red("no row for the program `e4-three`");
    let t = Tree::fixture("count");
    t.edit(STATUS, "attack:e4=2", "attack:e4=3");
    t.red("has 2 programs and not 3");
}

#[test]
fn a_control_lost_or_changed() {
    let t = Tree::fixture("lost");
    t.edit(REGRESS, "R01-02\tattack\te4-one\tBREAKS\tcaught\t-\n", "");
    t.red("no row for the attack `e4-one`");
    let t = Tree::fixture("output");
    t.edit("spec/3.0/sketch/expected/lamp.txt", "level 0    off", "level 0    on");
    t.red("now says `on` and not `off`");
    let t = Tree::fixture("old");
    t.edit(REGRESS, "e4-one\tBREAKS", "e4-one\tcaught");
    t.red("recorded caught under the old rules");
}

/// A line that says a stop is open does not settle the stop.
#[test]
fn an_open_stop_is_owed() {
    let t = Tree::fixture("open-stop");
    t.edit("spec/3.0/sketch/stops/decisions.tsv", "B-01\tthe lamp", "B-01\topen: settled when the lamp");
    let report = spec_pages::run(&t.0, false);
    assert!(report.owed.iter().any(|o| o.contains("B-01")), "{:?}", report.owed);
}

/// What is open has an issue, a row and a stop alike, or strict mode says so.
#[test]
fn an_open_row_names_its_issue() {
    let t = Tree::fixture("issue");
    t.edit("spec/3.0/sketch/stops/decisions.tsv", "B-01\tthe lamp", "B-01\topen: settled when the lamp");
    assert_eq!(spec_pages::run(&t.0, false).no_issue, ["status/P01.tsv: L4", "sketch/stops/decisions.tsv: B-01"]);
    t.edit(STATUS, "a lamp lasts.", "a lamp lasts. Settled by a clock: #7.");
    t.edit("spec/3.0/sketch/stops/decisions.tsv", "open: settled", "open: #8: settled");
    assert!(spec_pages::run(&t.0, true).no_issue.is_empty());
    assert_eq!(spec_pages::run(&t.0, false).open, ["status/P01.tsv: L4 #7", "sketch/stops/decisions.tsv: B-01 #8"]);
    assert!(fs::read_to_string(t.0.join("spec/3.0/STATUS.md")).unwrap().contains("[#7](https://"));
}

/// A witness that is named exists, and is one for the statement of its row.
#[test]
fn a_witness_is_one_for_its_row() {
    for (n, (from, to, reason)) in [
        ("case:Lamp.bright.case", "case:Lamp.nowhere", "L1: case:Lamp.nowhere: no Lean declaration `Lamp.nowhere`"),
        ("case:Lamp.bright.case", "case:Lamp.other.case", "its hypotheses are those of `Lamp.other`, and the row states `Lamp.bright`"),
        ("case:Lamp.bright.case", "case:Lamp.off_exists", "it is no case"),
        ("case:Lamp.bright.case", "no-goal", "the row defines no predicate"),
        ("Lamp.offLamp=", "Lamp.nothing=", "no Lean declaration `Lamp.nothing`"),
        ("=Lamp.off_lamp_rejected", "=Lamp.nowhere", "no Lean declaration `Lamp.nowhere`"),
        ("L1\t", "L2\t", "the row has no proved statement with hypotheses"),
        ("L1\t", "L9\t", "L9: no such row in status/P01.tsv"),
    ]
    .into_iter()
    .enumerate()
    {
        let t = Tree::fixture(&format!("witness-{n}"));
        t.edit(WITNESS, from, to);
        t.red_after_write(reason);
    }
}

/// A row without one is no error, and strict mode lists it.
#[test]
fn a_row_without_a_witness_is_owed() {
    let t = Tree::fixture("unwitnessed");
    fs::remove_file(t.0.join(WITNESS)).unwrap();
    let report = spec_pages::run(&t.0, true);
    assert_eq!(report.errors, [""; 0]);
    assert_eq!(report.no_case, [
        "status/P01.tsv: On: `Lamp.On`: no wrong implementation that it rejects, and no word that it is no goal",
        "status/P01.tsv: L1: no case in which the hypotheses hold together of `Lamp.bright`",
    ]);
}

/// A witness that shows less than it should leaves its row without one: a case that lacks something, a second place without
/// a case, a rejection of another thing, and a theorem that is not the denial of the goal.
#[test]
fn a_witness_that_shows_too_little_is_owed() {
    let shapes = "spec/3.0/lean/shapes/P01Lamp.jsonl";
    for (n, (file, from, to, reason)) in [
        (shapes, r#""of":"Lamp.bright","#, r#""lacks":"is empty","of":"Lamp.bright","#, "L1: no case in which the hypotheses hold together of `Lamp.bright`: `Lamp.bright.case` is empty"),
        (shapes, r#""places":1"#, r#""places":2"#, "L1: no case in which the hypotheses hold together of `Lamp.bright` at 2 of 2"),
        (shapes, r#""name":"Lamp.bright","places":1"#, r#""name":"nobody","places":1"#, "L1: `Lamp.bright`: its shape was not read"),
        (shapes, r#""places":1"#, r#""places":1,"shut":["Or"]"#, "L1: `Lamp.bright`: nobody can say whether there is an \"if\" in `Or`"),
        (WITNESS, "Lamp.offLamp=", "Lamp.On=", "On: `Lamp.off_lamp_rejected` does not deny it of `Lamp.On`"),
        (WITNESS, "=Lamp.off_lamp_rejected", "=Lamp.off_exists", "On: `Lamp.off_exists` is the denial of none of `Lamp.On`, or has a hypothesis"),
    ]
    .into_iter()
    .enumerate()
    {
        let t = Tree::fixture(&format!("too-little-{n}"));
        t.edit(file, from, to);
        assert_eq!(spec_pages::run(&t.0, true).no_case, [format!("status/P01.tsv: {reason}")]);
    }
}

/// The faults again, on the pages of this repository: on whichever row is proved there, so that the test does not hold
/// on to one label.
#[test]
fn the_real_pages() {
    let t = Tree::real("real-status");
    let sources = spec_pages::sources::Sources::load(&t.0).unwrap();
    let row = sources.status.iter().find(|r| r.status == "proved").expect("a proved statement");
    let (table, label) = (format!("spec/3.0/status/{}.tsv", row.page), &row.label);
    t.edit(&table, &format!("\n{label}\tproved"), &format!("\n{label}\topen"));
    t.red("docs/wiki/3.0/3.0-13-The-design-under-its-own-rules.md: stale");
    t.red("docs/architecture/3.0.md: stale");
    t.red("spec/3.0/STATUS.md: stale");

    let t = Tree::real("real-name");
    let name = spec_pages::sources::lean_names(&row.source)[0];
    for file in spec_pages::sources::files(&t.0.join("spec/3.0/lean/statements"), "jsonl") {
        let text = fs::read_to_string(&file).unwrap();
        fs::write(&file, text.replace(&format!("\"name\":\"{name}\""), "\"name\":\"renamed\"")).unwrap();
    }
    t.red_after_write(&format!("no Lean declaration `{name}`"));

    let t = Tree::real("real-words");
    let open = sources.status.iter().find(|r| r.status != "proved").expect("a statement that is not proved");
    let index = t.0.join("docs/wiki/3.0/3.0.md");
    fs::write(&index, fs::read_to_string(&index).unwrap() + &format!("\nTheorem {} says so.\n", open.label)).unwrap();
    t.red(&format!("\"theorem\" of {}, and its row says {}", open.label, open.status));
}
